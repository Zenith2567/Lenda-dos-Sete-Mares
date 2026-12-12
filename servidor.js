#!/usr/bin/env node
/* Servidor multiplayer — Lenda dos Sete Mares
 * Sem dependências: só precisa do Node.js 16+.
 *   node servidor.js            (porta 3000)
 *   PORT=8080 node servidor.js
 * Serve o jogo em http://SEU-IP:PORTA/ e aceita WebSocket na mesma porta.
 */
const http=require("http"),crypto=require("crypto"),fs=require("fs"),path=require("path"),os=require("os");
const PORT=Number(process.env.PORT)||3000;
const HTML=process.env.GAME||path.join(__dirname,"lenda_dos_sete_mares.html");
const SITE=path.join(__dirname,"site.html"),WIKI=path.join(__dirname,"wiki.html");
const NEWBIE_LV=5;
const MAX_PLAYERS=Number(process.env.MAX)||16;

/* ---------- WebSocket mínimo (RFC 6455) ---------- */
const GUID="258EAFA5-E914-47DA-95CA-C5AB0DC85B11";
function frame(str){
 const p=Buffer.from(str,"utf8"),n=p.length;let h;
 if(n<126)h=Buffer.from([0x81,n]);
 else if(n<65536){h=Buffer.alloc(4);h[0]=0x81;h[1]=126;h.writeUInt16BE(n,2)}
 else{h=Buffer.alloc(10);h[0]=0x81;h[1]=127;h.writeBigUInt64BE(BigInt(n),2)}
 return Buffer.concat([h,p]);
}
class Conn{
 constructor(sock){this.sock=sock;this.buf=Buffer.alloc(0);this.frag=null;this.alive=true;this.onmsg=()=>{};this.onclose=()=>{};
  sock.on("data",d=>this.data(d));sock.on("close",()=>this.close());sock.on("error",()=>this.close());sock.setNoDelay(true)}
 send(o){if(!this.alive)return;try{this.sock.write(frame(JSON.stringify(o)))}catch(e){}}
 close(){if(!this.alive)return;this.alive=false;try{this.sock.destroy()}catch(e){}this.onclose()}
 data(d){
  this.buf=Buffer.concat([this.buf,d]);
  if(this.buf.length>1<<20){this.close();return}
  for(;;){
   const b=this.buf;if(b.length<2)return;
   const fin=!!(b[0]&0x80),op=b[0]&15,masked=!!(b[1]&0x80);let len=b[1]&127,off=2;
   if(len===126){if(b.length<4)return;len=b.readUInt16BE(2);off=4}
   else if(len===127){if(b.length<10)return;len=Number(b.readBigUInt64BE(2));off=10}
   if(len>65536){this.close();return}
   if(!masked){this.close();return}
   if(b.length<off+4+len)return;
   const mask=b.slice(off,off+4);let pl=Buffer.from(b.slice(off+4,off+4+len));
   for(let i=0;i<pl.length;i++)pl[i]^=mask[i&3];
   this.buf=b.slice(off+4+len);
   if(op===8){this.close();return}
   if(op===9){try{this.sock.write(Buffer.concat([Buffer.from([0x8A,pl.length]),pl]))}catch(e){}continue}
   if(op===1||op===0){
    this.frag=op===1?pl:Buffer.concat([this.frag||Buffer.alloc(0),pl]);
    if(fin){const s=this.frag.toString("utf8");this.frag=null;let o=null;try{o=JSON.parse(s)}catch(e){}if(o&&typeof o==="object")this.onmsg(o)}
   }
  }
 }
}

/* ---------- salas, jogadores, trocas ---------- */
const players=new Map(); // id -> {id,c,room,name,race,tool,level,region,x,y,face,hp,mhp,trade}
let nextId=1;
const trades=new Map();  // tid -> sessão
const clean=(s,n)=>String(s==null?"":s).replace(/[<>&"'`]/g,"").slice(0,n);
const num=(v,a,b,d)=>{v=Number(v);return Number.isFinite(v)?Math.min(b,Math.max(a,v)):d};
function pub(p){return {ttl:p.ttl||"",rk:p.rkt||0,cos:p.cos||"",id:p.id,name:p.name,race:p.race,tool:p.tool,level:p.level,region:p.region,x:p.x,y:p.y,face:p.face,hp:p.hp,mhp:p.mhp,pvp:p.pvp?1:0,ctag:ctag(p)}}
function inRoom(p,f){players.forEach(o=>{if(o!==p&&o.room===p.room)f(o)})}
const crews=new Map();let nextCrew=1;
const MAX_CREW=8,SAFE_REGIONS=["village"];
function ctag(p){const c=p.crew&&crews.get(p.crew);return c?c.tag:""}
function crewView(c){return {ship:shipView(c),id:c.id,name:c.name,tag:c.tag,leader:c.leader,members:[...c.members].map(i=>{const q=players.get(i);return {id:i,name:q?q.name:"?"}})}}
function crewPush(c){c.members.forEach(i=>sendTo(i,{t:"crew",crew:crewView(c)}))}
function crewTagAll(p){inRoom(p,o=>o.c.send({t:"ctag",id:p.id,tag:ctag(p)}));p.c.send({t:"ctag",id:p.id,tag:ctag(p)})}
function crewLeave(p,why){
 const c=p.crew&&crews.get(p.crew);p.crew=0;
 if(!c)return;
 c.members.delete(p.id);
 if(!c.members.size){crews.delete(c.id)}
 else{
  if(c.leader===p.id)c.leader=[...c.members][0];
  c.members.forEach(i=>sendTo(i,{t:"cmsg",msg:(why||p.name+" saiu da tripulação.")}));crewPush(c);
 }
 sendTo(p.id,{t:"crew",crew:null});crewTagAll(p);
}

/* ---------- navio da tripulação (cofre + melhorias, persistente) ---------- */
const SHIP_UP={hull:{n:"Casco reforçado",base:20000,d:"+4% de vida máxima por nível"},sails:{n:"Velas de seda",base:15000,d:"+3% de velocidade por nível"},cannons:{n:"Canhões",base:25000,d:"+3% de dano por nível"},hold:{n:"Porão de saque",base:18000,d:"+4% de moedas por nível"}};
const SHIP_MAX=5;
function shipKey(c){return c.skey||("tmp"+c.id)}
function shipOf(c){
 mem.ships=mem.ships||{};const k=shipKey(c);
 if(!mem.ships[k])mem.ships[k]={gold:0,up:{hull:0,sails:0,cannons:0,hold:0},dep:{}};
 return mem.ships[k];
}
function shipView(c){
 const s=shipOf(c),lv=Object.values(s.up).reduce((a,b)=>a+b,0);
 const top=Object.entries(s.dep).sort((a,b)=>b[1]-a[1]).slice(0,3).map(([n,g])=>({name:n,gold:g}));
 return {gold:s.gold,up:s.up,lv,name:lv<3?"Bote":lv<7?"Veleiro":lv<13?"Galeão":"Nau Real",top,costs:Object.fromEntries(Object.keys(SHIP_UP).map(k=>[k,s.up[k]>=SHIP_MAX?0:SHIP_UP[k].base*(s.up[k]+1)*(s.up[k]+1)]))};
}
let shipSaveT=0;
async function shipPersist(c){
 const k=shipKey(c),s=mem.ships[k];
 if(pool){try{await pool.query("INSERT INTO crew_ships(name,data) VALUES($1,$2) ON CONFLICT (name) DO UPDATE SET data=$2",[k,JSON.stringify(s)])}catch(e){console.log("navio:",e.message)}}
 else persistFile();
}
function shipMsg(p,m){
 const c=p.crew&&crews.get(p.crew);if(!c)return;
 if(!p.user||!c.skey){p.c.send({t:"cmsg",msg:"🔐 O navio só funciona com login: entre numa conta e crie a tripulação logado."});return}
 const s=shipOf(c);
 if(m.t==="sdep"){
  let g=Math.floor(num(m.gold,0,1e9,0));if(g<1)return;
  {const now=Date.now();if(!p.dep||now-p.dep.t>600000)p.dep={t:now,v:0};if(p.dep.v+g>3000000){p.c.send({t:"cmsg",msg:"Limite de depósito: 3.000.000 moedas a cada 10 minutos."});return}p.dep.v+=g}
  s.gold+=g;s.dep[p.name]=(s.dep[p.name]||0)+g;
  p.c.send({t:"sack",op:"dep",gold:g});
 }else if(m.t==="swd"){
  if(c.leader!==p.id){p.c.send({t:"cmsg",msg:"Só o capitão pode sacar do cofre."});return}
  const g=Math.min(s.gold,Math.floor(num(m.gold,0,1e9,0)));if(g<1)return;
  s.gold-=g;p.c.send({t:"sack",op:"wd",gold:g});
 }else if(m.t==="sup"){
  const k=String(m.k||"");if(!SHIP_UP[k])return;
  const lv=s.up[k]||0;if(lv>=SHIP_MAX)return;
  const cost=SHIP_UP[k].base*(lv+1)*(lv+1);
  if(s.gold<cost){p.c.send({t:"cmsg",msg:"O cofre não tem moedas suficientes ("+cost+")."});return}
  s.gold-=cost;s.up[k]=lv+1;
  c.members.forEach(i=>sendTo(i,{t:"cmsg",msg:"⚓ "+p.name+" melhorou "+SHIP_UP[k].n+" para o nível "+(lv+1)+"!"}));
 }
 shipPersist(c);crewPush(c);
}
function sameCrew(a,b){return a.crew&&a.crew===b.crew}
function sendTo(id,o){const p=players.get(id);if(p)p.c.send(o)}

function endTrade(tid,why){
 const t=trades.get(tid);if(!t)return;trades.delete(tid);
 [t.a,t.b].forEach(id=>{const p=players.get(id);if(p){p.trade=null;p.c.send({t:"tend",why:why||"Troca cancelada."})}});
}
function validOffer(o){
 if(!o||typeof o!=="object")return null;
 const items=(Array.isArray(o.items)?o.items:[]).slice(0,6).filter(it=>it&&typeof it==="object"&&JSON.stringify(it).length<3000);
 return {items,gold:Math.floor(num(o.gold,0,1e9,0))};
}

/* ---------- monstros compartilhados + chefe mundial (v13) ---------- */
const shared=new Map();          // sala|chave -> {f,dmg,last,deadAt}
const KEYRE=/^[a-z0-9_]{2,24}:(m\d{1,4}|boss)$/;
const MIN_CONTRIB=0.015;         // 1,5% da vida do monstro já conta como ajuda
const monRespawn=k=>/:boss$/.test(k)?300000:90000;
function sendRegion(p,o){players.forEach(q=>{if(q.room===p.room&&q.region===p.region&&(q.inst||"")===(p.inst||""))q.c.send(o)})}
function bucket(p,per,cap){const now=Date.now();p.mb=Math.min(cap,(p.mb===undefined?cap:p.mb)+((now-(p.mbT||now))/1000)*per);p.mbT=now;if(p.mb<1)return false;p.mb-=1;return true}
function dmgBudget(p,k,f){
 // anti-trapaça: cada jogador só pode causar uma fração de vida por segundo em cada monstro
 const heavy=/:(boss|world)$/.test(k);
 const rate=heavy?0.22:4,burst=heavy?0.7:8;
 p.db=p.db||new Map();const now=Date.now();let b=p.db.get(k);
 if(!b){b={v:0,t:now};p.db.set(k,b);if(p.db.size>200){const a=[...p.db.keys()];for(let i=0;i<100;i++)p.db.delete(a[i])}}
 b.v=Math.max(0,b.v-(now-b.t)/1000*rate);b.t=now;
 const room=burst-b.v;if(room<=0.001)return 0;
 const a=Math.min(f,room);b.v+=a;return a;
}
function bucket2(p,n,per,cap){p.b2=p.b2||{};const o=p.b2[n]||(p.b2[n]={v:cap,t:Date.now()}),now=Date.now();o.v=Math.min(cap,o.v+(now-o.t)/1000*per);o.t=now;if(o.v<1)return false;o.v-=1;return true}
function mdmg(p,m){
 let f=num(m.f,0,1,0);const k=String(m.k||"").slice(0,40);
 if(!(f>0)||!bucket(p,12,30))return;
 const fa=dmgBudget(p,k,f);if(!fa)return;f=fa;
 if(/:world$/.test(k))return wbHit(p,f);
 if(!KEYRE.test(k)||k.split(":")[0]!==p.region||SAFE_REGIONS.includes(p.region))return;
 const now=Date.now(),key=p.room+"|"+(p.inst||"")+"|"+k;let s=shared.get(key);
 if(s&&s.deadAt){if(now<s.deadAt+monRespawn(k)-3000)return;shared.delete(key);s=null}
 if(!s){s={f:1,dmg:new Map(),last:now,deadAt:0};shared.set(key,s)}
 s.last=now;const real=Math.min(f,s.f);s.f=Math.max(0,s.f-f);
 s.dmg.set(p.id,(s.dmg.get(p.id)||0)+real);
 sendRegion(p,{t:"mhp",k,f:s.f,by:p.id,d:real});
 if(s.f<=0){
  s.deadAt=now;
  const helpers=[...s.dmg.entries()].filter(([id,d])=>d>=MIN_CONTRIB&&players.get(id)&&players.get(id).room===p.room&&players.get(id).region===p.region&&(players.get(id).inst||"")===(p.inst||"")).map(e=>e[0]);
  const n=helpers.length;
  players.forEach(q=>{
   if(q.room!==p.room||q.region!==p.region||(q.inst||"")!==(p.inst||""))return;
   if(helpers.includes(q.id))q.c.send({t:"mkill",k,n});
   else q.c.send({t:"mdead",k,by:p.name});
  });
 }
}

/* ---------- raids em grupo (lobby) ---------- */
const lobbies=new Map();let nextLobby=1;
function lobbyView(l){return {id:l.id,host:l.host,hn:l.hn,fruit:l.fruit,title:l.title,n:l.members.size,max:4,started:l.started?1:0,members:[...l.members].map(i=>{const q=players.get(i);return {id:i,name:q?q.name:"?"}})}}
function lobbyPush(room){
 const list=[...lobbies.values()].filter(l=>l.room===room&&!l.started).map(lobbyView);
 players.forEach(q=>{if(q.room!==room)return;const mine=q.lobby&&lobbies.get(q.lobby);q.c.send({t:"lobbies",list,mine:mine?lobbyView(mine):null})});
}
function lobbyLeave(p){
 const l=p.lobby&&lobbies.get(p.lobby);p.lobby=0;
 if(!l)return;
 l.members.delete(p.id);
 if(!l.started&&(l.host===p.id||!l.members.size)){l.members.forEach(i=>{const q=players.get(i);if(q){q.lobby=0;q.c.send({t:"lclosed"})}});lobbies.delete(l.id)}
 else if(l.started&&!l.members.size)lobbies.delete(l.id);
 lobbyPush(p.room);
}
function lobbyMsg(p,m){
 switch(m.t){
 case "lnew":{
  if(p.inst)return;lobbyLeave(p);
  const l={id:nextLobby++,room:p.room,host:p.id,hn:p.name,fruit:clean(m.fruit,24),title:clean(m.title,40),members:new Set([p.id]),started:false,inst:""};
  lobbies.set(l.id,l);p.lobby=l.id;lobbyPush(p.room);break}
 case "ljoin":{
  const l=lobbies.get(Number(m.id));
  if(!l||l.started||l.room!==p.room||l.members.size>=4||p.lobby||p.inst)return;
  l.members.add(p.id);p.lobby=l.id;lobbyPush(p.room);break}
 case "lleave":lobbyLeave(p);break;
 case "lstart":{
  const l=p.lobby&&lobbies.get(p.lobby);
  if(!l||l.host!==p.id||l.started)return;
  l.started=true;l.inst="g"+l.id+"_"+Date.now().toString(36);
  const names=[...l.members].map(i=>{const q=players.get(i);return q?q.name:"?"});
  l.members.forEach(i=>{const q=players.get(i);if(q){q.inst=l.inst;q.c.send({t:"lgo",inst:l.inst,fruit:l.fruit,title:l.title,n:l.members.size,host:l.host,names})}});
  lobbyPush(p.room);break}
 case "lend":{
  p.inst="";const l=p.lobby&&lobbies.get(p.lobby);p.lobby=0;
  if(l){l.members.delete(p.id);if(!l.members.size)lobbies.delete(l.id)}
  break}
 }
}
const WB_REGIONS=["forest","mountain","volcano","ruins","abyss","celestial","tempest_island","leviathan_island","dragon_island","echo_island","obsidian_island","throne_island"];
const WB_NAMES=["Colosso das Marés","Titã Esquecido","Hidra Ancestral","Fênix Sombria","Golem do Fim dos Tempos"];
const WB_PERIOD=Math.max(2,Number(process.env.WB_PERIOD_MIN)||60)*60000,WB_DUR=Math.min(15*60000,WB_PERIOD/2);
const WB={on:false,region:"",name:"",maxHp:0,f:1,dmg:new Map(),ends:0,cycle:-1,sent:0};
function wbInfo(){return {t:"wb",on:WB.on?1:0,region:WB.region,name:WB.name,maxHp:WB.maxHp,f:WB.f,ends:WB.ends,top:wbTop()}}
function wbTop(){return [...WB.dmg.entries()].sort((a,b)=>b[1].d-a[1].d).slice(0,5).map(([id,o])=>({name:o.name,pct:Math.round(o.d*1000)/10}))}
function wbStart(cycle){
 WB.on=true;WB.cycle=cycle;WB.region=WB_REGIONS[Math.floor(cycle/WB_PERIOD)%WB_REGIONS.length];WB.name=WB_NAMES[Math.floor(cycle/WB_PERIOD)%WB_NAMES.length];
 WB.maxHp=40000+40000*Math.min(16,Math.max(1,players.size));WB.f=1;WB.dmg=new Map();WB.ends=Date.now()+WB_DUR;
 players.forEach(q=>q.c.send(wbInfo()));console.log("🌩️ Chefe mundial:",WB.name,"em",WB.region);
}
function wbHit(p,f){
 if(!WB.on||p.region!==WB.region)return;
 const real=Math.min(f,WB.f);WB.f=Math.max(0,WB.f-f);
 const o=WB.dmg.get(p.id)||{name:p.name,d:0};o.d+=real;o.name=p.name;WB.dmg.set(p.id,o);
 players.forEach(q=>{if(q.region===WB.region)q.c.send({t:"mhp",k:WB.region+":world",f:WB.f,by:p.id,d:real})});
 if(WB.f<=0)wbEnd(true);
}
function wbEnd(win){
 if(!WB.on)return;WB.on=false;
 const top=wbTop();
 players.forEach(q=>{
  const o=WB.dmg.get(q.id);
  q.c.send({t:"wbend",win:win?1:0,top,name:WB.name});
  if(o&&o.d>=0.005){
   const rank=[...WB.dmg.entries()].sort((a,b)=>b[1].d-a[1].d).findIndex(e=>e[0]===q.id)+1;
   q.c.send({t:"wbr",win:win?1:0,rank,share:Math.round(o.d*1000)/1000});
  }
 });
 console.log("🌩️ Chefe mundial terminou:",win?"derrotado":"escapou");
 WB.dmg=new Map();
}
setInterval(()=>{
 const now=Date.now(),cyc=Math.floor(now/WB_PERIOD)*WB_PERIOD;
 if(WB.on){
  if(now>=WB.ends)wbEnd(false);
  else if(now-WB.sent>2500){WB.sent=now;players.forEach(q=>q.c.send({t:"wbhp",f:WB.f,top:wbTop()}))}
 }else if(players.size>0&&WB.cycle!==cyc&&now-cyc<WB_DUR)wbStart(cyc);
 shared.forEach((s,key)=>{
  if(s.deadAt){if(now>s.deadAt+monRespawn(key.split("|").slice(2).join("|"))+5000)shared.delete(key)}
  else if(now-s.last>20000){
   shared.delete(key);const pp=key.split("|"),room=pp[0],inst=pp[1],k=pp.slice(2).join("|");
   players.forEach(q=>{if(q.room===room&&(q.inst||"")===inst&&q.region===k.split(":")[0])q.c.send({t:"mhp",k,f:1,by:0,d:0})});
  }
 });
},1000);

/* ---------- ranking ---------- */
const weekId=()=>Math.floor((Date.now()/864e5+3)/7);
let rkCache={t:0,d:null};
async function rankingBase(){
 if(rkCache.d&&Date.now()-rkCache.t<60000)return rkCache.d;
 let rows=[];
 if(pool){
  const r=await pool.query("SELECT name,level,data->'P'->>'type' AS race,data->'P'->'wk' AS wk,data->'P'->'x4'->'ach' AS ach FROM game_saves WHERE updated_at>now()-interval '45 days' ORDER BY level DESC LIMIT 500");
  rows=r.rows;
 }else rows=Object.values(mem.saves).map(x=>({name:x.name,level:x.level,race:x.data&&x.data.P&&x.data.P.type,wk:x.data&&x.data.P&&x.data.P.wk,ach:x.data&&x.data.P&&x.data.P.x4&&x.data.P.x4.ach}));
 const wid=weekId(),n0=v=>Math.max(0,Math.floor(Number(v)||0));
 const level=rows.slice().sort((a,b)=>b.level-a.level).slice(0,20).map(r=>({name:clean(r.name,20),race:clean(r.race,12),level:r.level}));
 const week=rows.filter(r=>r.wk&&r.wk.w===wid).map(r=>{const k=n0(r.wk.kills),b=n0(r.wk.boss),c=n0(r.wk.coop),w=n0(r.wk.wb);return {name:clean(r.name,20),race:clean(r.race,12),score:k+25*b+4*c+100*w,kills:k,boss:b,coop:c,wb:w}}).sort((a,b)=>b.score-a.score).slice(0,20);
 const ach=rows.map(r=>({name:clean(r.name,20),race:clean(r.race,12),level:r.level,n:(r.ach&&typeof r.ach==="object")?Object.keys(r.ach).filter(k=>r.ach[k]).length:0})).filter(x=>x.n>0).sort((a,b)=>b.n-a.n||b.level-a.level).slice(0,20);
 return rkCache={t:Date.now(),d:{wid,level,week,ach}},rkCache.d;
}
function towerPub(){
 const t=towerObj(),all=Object.keys(t.all).map(u=>({name:clean((t.all[u]&&t.all[u].name)||u,20),floor:(t.all[u]&&t.all[u].floor)||0})).sort((a,b)=>b.floor-a.floor).slice(0,10);
 return {week:t.week.id,left:((t.week.id+1)*7-3)*864e5-Date.now(),top:topOf(t.week.best,20).map(x=>({name:clean(x.name,20),floor:x.floor})),all};
}
function arenaPub(){
 const r=rankRoll();
 return {season:rkSeasonNo(r.season),left:rkSeasonEnd(r.season)-Date.now(),tiers:RK_TIERS.map(x=>[x[0],x[1],x[2]]),top:rkTop(r,20).map(x=>({name:clean(x.name,20),elo:x.elo,tier:rkTierOf(x.elo),w:x.w,l:x.l}))};
}
async function ranking(){
 const b=await rankingBase();
 return Object.assign({},b,{tower:towerPub(),arena:arenaPub()});
}
function handle(p,m){
 switch(m.t){
 case "st":
  p.region=clean(m.region,24);p.x=num(m.x,-10,500,0);p.y=num(m.y,-10,500,0);p.face=num(m.face,-10,10,0);
  p.hp=num(m.hp,0,1e7,1);p.mhp=num(m.mhp,1,1e7,1);p.tool=clean(m.tool,10);p.level=num(m.level,1,999,1);if(m.cos!==undefined)p.cos=clean(m.cos,64);if(m.ttl!==undefined)p.ttl=clean(m.ttl,16).replace(/[^a-z0-9_]/g,"");
  inRoom(p,o=>o.c.send({t:"st",id:p.id,region:p.region,x:p.x,y:p.y,face:p.face,hp:p.hp,mhp:p.mhp,tool:p.tool,level:p.level,cos:p.cos||"",ttl:p.ttl||"",rk:p.rkt||0,mv:m.mv?1:0,sw:m.sw?1:0}));
  break;
 case "mdmg":mdmg(p,m);break;
 case "lnew":case "ljoin":case "lleave":case "lstart":case "lend":lobbyMsg(p,m);break;
 case "sdep":case "swd":case "sup":shipMsg(p,m);break;
 case "gpos":{
  const l=p.lobby&&lobbies.get(p.lobby);if(!l||!l.started||l.host!==p.id||!Array.isArray(m.l))break;
  if(!bucket2(p,"gp",14,20))break;
  const out=m.l.slice(0,40).map(a=>Array.isArray(a)?[String(a[0]).slice(0,5),Math.round(num(a[1],-50,500,0)*10)/10,Math.round(num(a[2],-50,500,0)*10)/10,Math.round(num(a[3],-10,10,0)*100)/100,a[4]?1:0]:null).filter(Boolean);
  l.members.forEach(i=>{if(i!==p.id)sendTo(i,{t:"gpos",l:out})});break}
 case "pvp":{
  if(p.rk)break;
  if(m.on&&(p.level<=NEWBIE_LV||SAFE_REGIONS.includes(p.region))){p.pvp=false;p.c.send({t:"pv",id:p.id,on:0});p.c.send({t:"cmsg",msg:"Proteção de novato / zona segura: o PvP não pode ser ligado agora."});break}
  p.pvp=!!m.on;
  const o={t:"pv",id:p.id,on:p.pvp?1:0};p.c.send(o);inRoom(p,q=>q.c.send(o));break;
 }
 case "hit":{
  const q=players.get(Number(m.to)),now=Date.now();
  if(!q||q===p||q.room!==p.room)return;
  p.tok=Math.min(20,(p.tok===undefined?20:p.tok)+((now-(p.tokT||now))/1000)*14);p.tokT=now;
  if(p.tok<1)return;p.tok-=1;
  if(p.rk||q.rk){const mt=p.rk;if(!mt||mt!==q.rk||mt.over||now<mt.start)return;if(p.region!=="awaken_arena"||q.region!==p.region)return}
  else{
  if(!p.pvp||!q.pvp||p.region!==q.region||SAFE_REGIONS.includes(p.region))return;
  if(p.level<=NEWBIE_LV||q.level<=NEWBIE_LV)return;
  if(sameCrew(p,q)||(q.prot||0)>now||(p.prot||0)>now)return;
  }
  if(Math.hypot(p.x-q.x,p.y-q.y)>14)return;
  const dmg=Math.floor(num(m.dmg,1,1e7,1));
  const cap=Math.max(1,Math.floor(q.mhp*.5));
  q.lastHit={id:p.id,t:now};
  q.c.send({t:"phit",from:p.id,name:p.name,dmg:Math.min(dmg,cap)});
  break;
 }
 case "pdie":{
  if(p.rk)return;
  const lh=p.lastHit,now=Date.now();
  if((p.prot||0)>now)return;
  p.prot=now+4000;
  const k=lh&&now-lh.t<10000?players.get(lh.id):null;p.lastHit=null;p.streak=0;
  if(!k||k.room!==p.room)return;
  k.streak=(k.streak||0)+1;k.kills=(k.kills||0)+1;
  const gold=Math.min(100000,Math.floor(num(m.lost,0,1e9,0)/2))+k.streak*20;
  const o={t:"pk",killer:k.id,kname:k.name,victim:p.id,vname:p.name,streak:k.streak};
  p.c.send(o);players.forEach(q=>{if(q.room===p.room&&q!==p)q.c.send(o)});
  k.c.send({t:"bounty",gold,streak:k.streak});
  break;
 }
 case "cnew":{
  if(p.crew)return p.c.send({t:"cmsg",msg:"Você já está em uma tripulação."});
  const name=clean(m.name,16).trim();if(name.length<2)return p.c.send({t:"cmsg",msg:"Nome muito curto."});
  const tag=clean(m.tag||name,4).replace(/\s/g,"").toUpperCase()||name.slice(0,3).toUpperCase();
  const c={id:nextCrew++,name,tag,leader:p.id,members:new Set([p.id]),skey:p.user?("u:"+p.user+":"+name.toLowerCase().replace(/[^a-z0-9_ ]/g,"").slice(0,16)):""};
  crews.set(c.id,c);p.crew=c.id;crewPush(c);crewTagAll(p);
  p.c.send({t:"cmsg",msg:"Tripulação "+name+" ["+tag+"] criada!"});break;
 }
 case "cinv":{
  const c=p.crew&&crews.get(p.crew);if(!c)return;
  if(c.leader!==p.id)return p.c.send({t:"cmsg",msg:"Só o capitão convida."});
  const q=players.get(Number(m.to));if(!q||q===p||q.room!==p.room||q.crew)return p.c.send({t:"cmsg",msg:"Jogador indisponível."});
  if(c.members.size>=MAX_CREW)return p.c.send({t:"cmsg",msg:"Tripulação cheia ("+MAX_CREW+")."});
  q.cinv=q.cinv||{};q.cinv[p.id]=c.id;
  q.c.send({t:"cinv",from:p.id,name:p.name,crew:c.name,tag:c.tag});p.c.send({t:"cmsg",msg:"Convite enviado a "+q.name+"."});break;
 }
 case "cacc":{
  const from=Number(m.from),cid=p.cinv&&p.cinv[from];p.cinv={};
  const c=crews.get(cid);if(!c||p.crew)return p.c.send({t:"cmsg",msg:"Convite expirou."});
  if(c.members.size>=MAX_CREW)return p.c.send({t:"cmsg",msg:"Tripulação cheia."});
  c.members.add(p.id);p.crew=c.id;
  c.members.forEach(i=>sendTo(i,{t:"cmsg",msg:p.name+" entrou na tripulação!"}));crewPush(c);crewTagAll(p);break;
 }
 case "cdec":{if(p.cinv)delete p.cinv[Number(m.from)];sendTo(Number(m.from),{t:"cmsg",msg:p.name+" recusou o convite."});break}
 case "cleave":crewLeave(p);break;
 case "ckick":{
  const c=p.crew&&crews.get(p.crew);if(!c||c.leader!==p.id)return;
  const q=players.get(Number(m.id));if(!q||q===p||q.crew!==c.id)return;
  crewLeave(q,q.name+" foi expulso da tripulação.");break;
 }
 case "cchat":{
  if(isMuted(p)){p.c.send({t:"acr",msg:"🔇 Você está silenciado."});return}
  const c=p.crew&&crews.get(p.crew);if(!c)return;
  const msg=clean(m.msg,200).trim();if(!msg)return;
  c.members.forEach(i=>sendTo(i,{t:"cchat",id:p.id,name:p.name,msg}));break;
 }
 case "tstart":case "tfl":case "tlist":case "tclaim":towerMsg(p,m);break;
 case "mlist":case "msell":case "mbuy":case "mcancel":case "mmine":case "mclaim":marketMsg(p,m);break;
 case "evinfo":case "evp":case "evclaim":evMsg(p,m);break;
 case "rkq":case "rklist":case "rkclaim":case "rkdie":case "rkff":case "rkdecl":rkMsg(p,m);break;
 case "acmd":adminCmd(p,String(m.line||"").slice(0,240));break;
 case "chat":{
  if(isMuted(p)){p.c.send({t:"acr",msg:"🔇 Você está silenciado."});return}
  const msg=clean(m.msg,200).trim();if(!msg)return;
  const o={t:"chat",id:p.id,name:p.name,msg};
  p.c.send(o);inRoom(p,q=>q.c.send(o));break;
 }
 case "treq":{
  const q=players.get(Number(m.to));if(!q||q===p||q.room!==p.room||p.trade||q.trade)return p.c.send({t:"tmsg",msg:"Jogador indisponível para troca."});
  q.c.send({t:"treq",from:p.id,name:p.name});p.c.send({t:"tmsg",msg:"Convite de troca enviado a "+q.name+"."});break;
 }
 case "tacc":{
  const q=players.get(Number(m.from));if(!q||q.room!==p.room||p.trade||q.trade)return;
  const tid=nextId++;const t={a:q.id,b:p.id,off:{[q.id]:{items:[],gold:0},[p.id]:{items:[],gold:0}},lock:{[q.id]:false,[p.id]:false},conf:{[q.id]:false,[p.id]:false}};
  trades.set(tid,t);p.trade=q.trade=tid;
  q.c.send({t:"tstart",with:p.id,name:p.name});p.c.send({t:"tstart",with:q.id,name:q.name});break;
 }
 case "tdec":{sendTo(Number(m.from),{t:"tmsg",msg:p.name+" recusou a troca."});break}
 case "toff":{
  const t=trades.get(p.trade);if(!t)return;const o=validOffer(m);if(!o)return;
  t.off[p.id]=o;t.lock[t.a]=t.lock[t.b]=false;t.conf[t.a]=t.conf[t.b]=false;
  const other=p.id===t.a?t.b:t.a;
  sendTo(other,{t:"toff",items:o.items,gold:o.gold});
  sendTo(t.a,{t:"tlk",lock:t.lock[t.a],other:t.lock[t.b]});sendTo(t.b,{t:"tlk",lock:t.lock[t.b],other:t.lock[t.a]});break;
 }
 case "tlock":{
  const t=trades.get(p.trade);if(!t)return;t.lock[p.id]=!!m.v;t.conf[t.a]=t.conf[t.b]=false;
  sendTo(t.a,{t:"tlk",lock:t.lock[t.a],other:t.lock[t.b]});sendTo(t.b,{t:"tlk",lock:t.lock[t.b],other:t.lock[t.a]});break;
 }
 case "tconf":{
  const t=trades.get(p.trade);if(!t||!(t.lock[t.a]&&t.lock[t.b]))return;
  t.conf[p.id]=true;
  if(t.conf[t.a]&&t.conf[t.b]){
   const tid=p.trade;
   sendTo(t.a,{t:"tdone",tid,give:t.off[t.a],get:t.off[t.b]});sendTo(t.b,{t:"tdone",tid,give:t.off[t.b],get:t.off[t.a]});
   [t.a,t.b].forEach(id=>{const q=players.get(id);if(q)q.trade=null});trades.delete(tid);
  }else sendTo(p.id===t.a?t.b:t.a,{t:"tmsg",msg:p.name+" confirmou a troca."});
  break;
 }
 case "tx":if(p.trade)endTrade(p.trade,p.name+" cancelou a troca.");break;
 }
}

/* ---------- contas + saves na nuvem (Neon/Postgres) ou em arquivo ---------- */
let pool=null;
const FILE=path.join(process.env.DATA_DIR||__dirname,"saves.json");
let mem={users:{},saves:{},secret:""};
try{const d=JSON.parse(fs.readFileSync(FILE,"utf8"));if(d&&d.users&&d.saves)mem=Object.assign(mem,d)}catch(e){}
function persistFile(){try{fs.writeFileSync(FILE,JSON.stringify(mem))}catch(e){}}
let SECRET=process.env.SECRET||"";
async function initDb(){
 if(process.env.DATABASE_URL){
  try{
   const {Pool}=require("pg");
   pool=new Pool({connectionString:process.env.DATABASE_URL,ssl:{rejectUnauthorized:false},max:3});
   await pool.query("CREATE TABLE IF NOT EXISTS users (username text PRIMARY KEY, salt text NOT NULL, hash text NOT NULL, created_at timestamptz NOT NULL DEFAULT now())");
   await pool.query("CREATE TABLE IF NOT EXISTS game_saves (owner text NOT NULL, id text NOT NULL, name text NOT NULL, level int NOT NULL DEFAULT 1, data jsonb NOT NULL, updated_at timestamptz NOT NULL DEFAULT now(), PRIMARY KEY(owner,id))");
   await pool.query("CREATE TABLE IF NOT EXISTS crew_ships (name text PRIMARY KEY, data jsonb NOT NULL)");
   await pool.query("CREATE TABLE IF NOT EXISTS srv_kv (k text PRIMARY KEY, v jsonb NOT NULL)");
   try{const r=await pool.query("SELECT k,v FROM srv_kv");r.rows.forEach(x=>{if(x.k==="bans")mem.bans=x.v;else if(x.k==="tower")mem.tower=x.v;else if(x.k==="rank")mem.rank=x.v;else if(x.k==="market")mem.market=x.v;else if(x.k==="evt")mem.evt=x.v})}catch(e){}
   try{const r=await pool.query("SELECT name,data FROM crew_ships");mem.ships=mem.ships||{};r.rows.forEach(x=>{mem.ships[x.name]=x.data})}catch(e){}
   console.log("💾 Contas e saves no Neon/Postgres.");
  }catch(e){console.log("⚠️ Banco indisponível, usando arquivo:",e.message);pool=null}
 }else console.log("💾 Contas e saves em arquivo (defina DATABASE_URL para usar o Neon).");
 if(!SECRET){
  if(process.env.DATABASE_URL)SECRET=crypto.createHash("sha256").update("lsm|"+process.env.DATABASE_URL).digest("hex");
  else{if(!mem.secret){mem.secret=crypto.randomBytes(32).toString("hex");persistFile()}SECRET=mem.secret}
 }
}
const hits=new Map(),tries=new Map();
function rate(map,ip,max){const n=Date.now(),a=(map.get(ip)||[]).filter(t=>n-t<60000);a.push(n);map.set(ip,a);return a.length>max}
function readBody(req,max){return new Promise((ok,no)=>{let n=0;const c=[];req.on("data",d=>{n+=d.length;if(n>max){no(new Error("grande"));req.destroy();return}c.push(d)});req.on("end",()=>ok(Buffer.concat(c).toString("utf8")));req.on("error",no)})}
function sendJson(res,code,o){res.writeHead(code,{"Content-Type":"application/json; charset=utf-8","Cache-Control":"no-store"});res.end(JSON.stringify(o))}
const hashPw=(p,salt)=>crypto.scryptSync(p,salt,32).toString("hex");
function sign(user){const exp=Date.now()+30*864e5,pl=user+"."+exp;return pl+"."+crypto.createHmac("sha256",SECRET).update(pl).digest("hex")}
function verify(tok){
 const p=String(tok||"").split(".");if(p.length!==3)return null;
 const good=crypto.createHmac("sha256",SECRET).update(p[0]+"."+p[1]).digest("hex");
 try{if(!crypto.timingSafeEqual(Buffer.from(good),Buffer.from(p[2])))return null}catch(e){return null}
 return Number(p[1])>Date.now()&&/^[a-z0-9_]{3,20}$/.test(p[0])?p[0]:null;
}
async function getUser(u){return pool?(await pool.query("SELECT username,salt,hash FROM users WHERE username=$1",[u])).rows[0]:mem.users[u]}
async function addUser(u,salt,hash){
 if(pool){const r=await pool.query("INSERT INTO users(username,salt,hash) VALUES($1,$2,$3) ON CONFLICT DO NOTHING",[u,salt,hash]);return r.rowCount===1}
 if(mem.users[u])return false;mem.users[u]={username:u,salt,hash};persistFile();return true;
}
async function apiMain(req,res){
 try{
  const ip=String(req.headers["x-forwarded-for"]||req.socket.remoteAddress||"").split(",")[0].trim();
  if(rate(hits,ip,120))return sendJson(res,429,{ok:false,error:"Muitas requisições"});
  const u=req.url.split("?")[0],parts=u.split("/").filter(Boolean),route=parts[1],id=parts[2]?decodeURIComponent(parts[2]):null;
  if(req.method==="POST"&&(route==="register"||route==="login")){
   if(rate(tries,ip,15))return sendJson(res,429,{ok:false,error:"Muitas tentativas. Espere 1 minuto."});
   const b=JSON.parse(await readBody(req,5e3)||"{}"),user=String(b.user||"").trim().toLowerCase(),pass=String(b.pass||"");
   if(!/^[a-z0-9_]{3,20}$/.test(user))return sendJson(res,400,{ok:false,error:"Usuário: 3 a 20 letras minúsculas, números ou _"});
   if(pass.length<6||pass.length>64)return sendJson(res,400,{ok:false,error:"A senha deve ter de 6 a 64 caracteres"});
   if(route==="register"){
    const salt=crypto.randomBytes(16).toString("hex");
    if(!await addUser(user,salt,hashPw(pass,salt)))return sendJson(res,409,{ok:false,error:"Esse usuário já existe"});
    return sendJson(res,200,{ok:true,user,token:sign(user)});
   }
   const row=await getUser(user);
   let ok=false;if(row){try{ok=crypto.timingSafeEqual(Buffer.from(hashPw(pass,row.salt),"hex"),Buffer.from(row.hash,"hex"))}catch(e){}}
   else hashPw(pass,"0000000000000000");
   if(!ok)return sendJson(res,401,{ok:false,error:"Usuário ou senha incorretos"});
   return sendJson(res,200,{ok:true,user,token:sign(user)});
  }
  if(route==="ranking"&&req.method==="GET")return sendJson(res,200,await ranking());
  const owner=verify((req.headers.authorization||"").replace(/^Bearer\s+/i,""));
  if(route==="me")return owner?sendJson(res,200,{ok:true,user:owner}):sendJson(res,401,{ok:false,error:"Sessão expirada"});
  if(route!=="saves")return sendJson(res,404,{ok:false,error:"rota"});
  if(!owner)return sendJson(res,401,{ok:false,error:"Faça login"});
  if(req.method==="GET"&&!id){
   if(pool){const r=await pool.query("SELECT id,name,level FROM game_saves WHERE owner=$1 ORDER BY updated_at DESC LIMIT 20",[owner]);return sendJson(res,200,{saves:r.rows})}
   return sendJson(res,200,{saves:Object.values(mem.saves).filter(x=>x.owner===owner).sort((a,b)=>b.t-a.t).slice(0,20).map(x=>({id:x.id,name:x.name,level:x.level}))});
  }
  if(req.method==="GET"&&id){
   if(!/^[a-z0-9_-]{1,40}$/.test(id))return sendJson(res,400,{ok:false,error:"id inválido"});
   if(pool){const r=await pool.query("SELECT data FROM game_saves WHERE owner=$1 AND id=$2",[owner,id]);if(!r.rows.length)return sendJson(res,404,{ok:false,error:"não encontrado"});return sendJson(res,200,{ok:true,data:r.rows[0].data})}
   const s=mem.saves[owner+":"+id];return s?sendJson(res,200,{ok:true,data:s.data}):sendJson(res,404,{ok:false,error:"não encontrado"});
  }
  if(req.method==="POST"&&!id){
   const b=JSON.parse(await readBody(req,3e6)||"{}");
   const sid=String(b.id||""),name=clean(b.name,40)||"Pirata";
   if(!/^[a-z0-9_-]{1,40}$/.test(sid))return sendJson(res,400,{ok:false,error:"id inválido"});
   if(!b.data||typeof b.data!=="object"||!b.data.P||typeof b.data.P!=="object")return sendJson(res,400,{ok:false,error:"save inválido"});
   const level=Math.floor(num(b.data.P.level,1,99999,1));
   if(pool){
    const ex=await pool.query("SELECT 1 FROM game_saves WHERE owner=$1 AND id=$2",[owner,sid]);
    if(!ex.rows.length){const c=await pool.query("SELECT count(*)::int AS n FROM game_saves WHERE owner=$1",[owner]);if(c.rows[0].n>=10)return sendJson(res,400,{ok:false,error:"Limite de 10 personagens por conta"})}
    await pool.query("INSERT INTO game_saves(owner,id,name,level,data,updated_at) VALUES($1,$2,$3,$4,$5,now()) ON CONFLICT (owner,id) DO UPDATE SET name=$3,level=$4,data=$5,updated_at=now()",[owner,sid,name,level,JSON.stringify(b.data)]);
   }else{
    const mine=Object.values(mem.saves).filter(x=>x.owner===owner);
    if(!mem.saves[owner+":"+sid]&&mine.length>=10)return sendJson(res,400,{ok:false,error:"Limite de 10 personagens por conta"});
    mem.saves[owner+":"+sid]={owner,id:sid,name,level,data:b.data,t:Date.now()};persistFile();
   }
   return sendJson(res,200,{ok:true});
  }
  sendJson(res,404,{ok:false,error:"rota"});
 }catch(e){console.log("api erro:",e.message);sendJson(res,500,{ok:false,error:"erro no servidor"})}
}

/* ---------- HTTP + upgrade ---------- */
function sendFile(res,file,fallback){
 fs.readFile(file,(e,d)=>{
  if(e){if(fallback)return sendFile(res,fallback);res.writeHead(404,{"Content-Type":"text/plain; charset=utf-8"});res.end("Arquivo não encontrado: "+path.basename(file));return}
  res.writeHead(200,{"Content-Type":"text/html; charset=utf-8","Cache-Control":"no-cache"});res.end(d);
 });
}

/* ---------- ADMIN / MODERAÇÃO ----------
 * Quem é admin: contas listadas em ADMIN_USERS (separadas por vírgula, nome da CONTA do jogo)
 * ou quem digitar /admin <ADMIN_KEY> no chat (defina ADMIN_KEY no Render). */
const ADMINS=new Set(String(process.env.ADMIN_USERS||"").split(",").map(x=>x.trim().toLowerCase()).filter(Boolean));
const ADMIN_KEY=String(process.env.ADMIN_KEY||"");
const ENV={time:"auto",weather:"auto"};
const mutes=new Map(); // chave -> expira (0 = até /unmute ou reinício)
const keyOf=p=>p.user?"u:"+p.user.toLowerCase():"n:"+p.name.toLowerCase();
function bansObj(){mem.bans=mem.bans||{};return mem.bans}
function saveBans(){
 if(pool){pool.query("INSERT INTO srv_kv(k,v) VALUES('bans',$1) ON CONFLICT (k) DO UPDATE SET v=$1",[JSON.stringify(bansObj())]).catch(()=>{})}
 else persistFile();
}
function banOf(p){
 const b=bansObj(),k=keyOf(p),e=b[k]||b["n:"+p.name.toLowerCase()];
 if(!e)return null;
 if(e.until&&e.until<Date.now()){delete b[k];delete b["n:"+p.name.toLowerCase()];saveBans();return null}
 return e;
}
function isMuted(p){
 const k=keyOf(p),t=mutes.get(k);
 if(t===undefined)return false;
 if(t&&t<Date.now()){mutes.delete(k);return false}
 return true;
}
function durMs(s){const m=/^(\d+)(s|m|h|d)?$/i.exec(s||"");if(!m)return null;return Number(m[1])*({s:1e3,m:6e4,h:36e5,d:864e5}[(m[2]||"m").toLowerCase()])}
function durTxt(ms){if(!ms)return "permanente";const m=Math.round(ms/6e4);return m>=1440?Math.round(m/1440)+" dia(s)":m>=60?Math.round(m/60)+" h":m+" min"}
function findP(s){
 s=String(s||"").toLowerCase();if(!s)return null;
 if(/^#\d+$/.test(s))return players.get(Number(s.slice(1)))||null;
 let pre=null;
 for(const q of players.values()){const n=q.name.toLowerCase();if(n===s||(q.user&&q.user.toLowerCase()===s))return q;if(!pre&&n.startsWith(s))pre=q}
 return pre;
}
const say=(p,msg)=>p.c.send({t:"acr",msg});
const ADM_HELP=[
 "🛠️ Comandos de admin (digite no chat com Enter):",
 "👮 /kick Nick [motivo] • /ban Nick [30m|2h|7d] [motivo] • /unban Nick • /banlist • /mute Nick [30m] • /unmute Nick • /freeze Nick • /unfreeze Nick • /players",
 "🧭 /tp Nick • /tp Nick1 Nick2 • /tp X Y • /tp região • /tphere Nick • /noclip (ou /fly) • /speed N (% extra, 0 = normal)",
 "🧙 /god • /heal [Nick] • /revive [Nick] • /give (ouro|xp|estilo|item|pet|pedras|pontos|…) • /set (level|gold|bounty|hp|mana|stat…)",
 "🌍 /time day|dawn|dusk|night|auto|HH:MM • /weather auto|clear|rain|storm|snow|fog • /announce mensagem • /temporada (encerra a temporada da arena) • /evento [nome|0-5|auto|top] • /mercado [lista|remover ID]"
];
function adminCmd(p,line){
 const parts=line.trim().replace(/^\//,"").split(/\s+/).filter(Boolean);
 const cmd=(parts.shift()||"").toLowerCase();
 if(!cmd)return;
 if(cmd==="admin"){
  if(p.admin){say(p,"✅ Você já é admin.");return}
  p.atry=(p.atry||0)+1;if(p.atry>5){say(p,"⛔ Muitas tentativas.");return}
  if(ADMIN_KEY&&parts[0]&&crypto.createHash("sha256").update(parts[0]).digest("hex")===crypto.createHash("sha256").update(ADMIN_KEY).digest("hex")){
   p.admin=true;p.c.send({t:"adm",a:"on"});say(p,"✅ Modo admin ativado. /help para ver os comandos.");console.log("🛠️ admin ativado por senha:",p.name);
  }else say(p,ADMIN_KEY?"⛔ Senha incorreta.":"⛔ O servidor não tem ADMIN_KEY definido. Defina ADMIN_KEY ou ADMIN_USERS no Render.");
  return;
 }
 if(!p.admin){say(p,"⛔ Sem permissão. Se você é o dono, use /admin <senha> (ADMIN_KEY) ou coloque sua conta em ADMIN_USERS.");return}
 console.log("🛠️ "+p.name+": /"+cmd+" "+parts.join(" "));
 const tgt=(n,self)=>{const q=findP(n);if(!q&&!(self&&(!n||n==="me"||n==="eu")))say(p,"❌ Jogador não encontrado: "+(n||"(vazio)"));return q};
 const fwd=()=>p.c.send({t:"acl",cmd,args:parts});
 switch(cmd){
 case "help":case "ajuda":ADM_HELP.forEach(l=>say(p,l));break;
 case "mercado":case "market":{
  const mk=mkObj(),sub=String(parts[0]||"").toLowerCase();
  if(sub==="remover"||sub==="remove"){
   const ix=mk.list.findIndex(l=>l.id===Number(parts[1]));if(ix<0)return say(p,"Anúncio não encontrado.");
   const l=mk.list.splice(ix,1)[0];(mk.ret[l.u]=mk.ret[l.u]||[]).push({k:l.k,i:l.i,q:l.q});saveMarket();say(p,"Anúncio #"+l.id+" removido; item devolvido à caixa de "+l.u+".");break;
  }
  if(sub==="lista"||sub==="list"){mk.list.slice(0,15).forEach(l=>say(p,"#"+l.id+" "+l.sn+" • "+l.k+":"+l.i+" x"+l.q+" • "+l.p+"💰"));if(!mk.list.length)say(p,"Nenhum anúncio.");break}
  say(p,"🏪 Mercado: "+mk.list.length+" anúncios • volume total "+mk.vol+"💰 • /mercado lista | remover ID");break;
 }
 case "evento":case "event":{
  const e=evRoll(),sub=(parts[0]||"").toLowerCase();
  if(sub==="top"){const t=evTop(e,10);say(p,"🎉 Ranking do evento ("+EV_NAMES[evId(e)]+"):");t.forEach((x,i)=>say(p,(i+1)+". "+x.n+" — "+x.p+" pts"));if(!t.length)say(p,"Ninguém pontuou ainda.");break}
  if(sub){
   let id=-1;
   if(sub==="auto")e.ovr=null;
   else{id=/^[0-5]$/.test(sub)?Number(sub):EV_KEYS.findIndex(k=>k.indexOf(sub)===0||EV_NAMES[EV_KEYS.indexOf(k)].toLowerCase().indexOf(sub)>=0);if(id<0){say(p,"Evento? "+EV_KEYS.map((k,i)=>i+"="+k).join(" • ")+" • auto • top");break}e.ovr=id}
   saveEvt();players.forEach(q=>{try{q.c.send({t:"evt",id:evId(e)})}catch(er){}});
  }
  say(p,"🎉 Evento atual: "+EV_NAMES[evId(e)]+(e.ovr!=null?" (forçado — /evento auto volta ao ciclo semanal)":" (ciclo semanal)")+". Opções: "+EV_KEYS.map((k,i)=>i+"="+k).join(" • ")+" • auto • top");break}
 case "temporada":case "season":{
  const r=rankObj();r.season=rkSeasonId()-1;rankRoll();
  say(p,"🏅 Temporada ranqueada encerrada (Elo reduzido pela metade, recompensas liberadas em 🏆 Desafios → Arena). Nova: "+rkSeasonNo(r.season));break}
 case "players":case "list":case "jogadores":{
  say(p,"👥 Online ("+players.size+"):");
  players.forEach(q=>say(p,"#"+q.id+" "+q.name+(q.user?" ("+q.user+")":"")+" Nv."+q.level+" • "+q.region+" • sala "+q.room+(q.admin?" • 🛠️":"")+(isMuted(q)?" • 🔇":"")+(q.frozen?" • 🧊":"")));
  break}
 case "kick":case "expulsar":{
  const q=tgt(parts[0]);if(!q)break;if(q.admin&&q!==p){say(p,"❌ Não dá para expulsar outro admin.");break}
  const why=parts.slice(1).join(" ");
  q.c.send({t:"kicked",why});setTimeout(()=>q.c.close(),200);say(p,"👢 "+q.name+" foi expulso."+(why?" Motivo: "+why:""));break}
 case "ban":case "banir":{
  const q=tgt(parts[0]);if(!q)break;if(q.admin){say(p,"❌ Não dá para banir um admin.");break}
  let ms=0,rest=parts.slice(1);const d=rest.length?durMs(rest[0]):null;
  if(d){ms=d;rest=rest.slice(1)}else if(rest[0]&&/^(perm|permanente|forever)$/i.test(rest[0]))rest=rest.slice(1);
  const why=rest.join(" ");
  bansObj()[keyOf(q)]={until:ms?Date.now()+ms:0,why,name:q.name,by:p.name,at:Date.now()};saveBans();
  q.c.send({t:"banned",why,until:ms?Date.now()+ms:0});setTimeout(()=>q.c.close(),200);
  say(p,"🔨 "+q.name+" banido ("+durTxt(ms)+")."+(why?" Motivo: "+why:""));break}
 case "unban":case "desbanir":{
  const n=String(parts[0]||"").toLowerCase(),b=bansObj();let c=0;
  Object.keys(b).forEach(k=>{if(n&&(k.slice(2)===n||String(b[k].name||"").toLowerCase()===n)){delete b[k];c++}});
  if(c){saveBans();say(p,"✅ Desbanido: "+n)}else say(p,"❌ Nenhum banimento com esse nome. Use /banlist.");break}
 case "banlist":{
  const b=bansObj(),ks=Object.keys(b);
  say(p,ks.length?"🔨 Banidos ("+ks.length+"): "+ks.map(k=>(b[k].name||k.slice(2))+" ("+(b[k].until?durTxt(b[k].until-Date.now()):"perm")+")").join(", "):"🔨 Ninguém banido.");break}
 case "mute":case "silenciar":{
  const q=tgt(parts[0]);if(!q)break;if(q.admin){say(p,"❌ Não dá para silenciar um admin.");break}
  const d=durMs(parts[1]);mutes.set(keyOf(q),d?Date.now()+d:0);
  q.c.send({t:"acr",msg:"🔇 Você foi silenciado ("+durTxt(d||0)+")."});say(p,"🔇 "+q.name+" silenciado ("+durTxt(d||0)+").");break}
 case "unmute":case "dessilenciar":{
  const q=tgt(parts[0]);if(!q)break;mutes.delete(keyOf(q));q.c.send({t:"acr",msg:"🔊 Você pode falar de novo."});say(p,"🔊 "+q.name+" pode falar.");break}
 case "freeze":case "congelar":case "unfreeze":case "descongelar":{
  const q=tgt(parts[0]);if(!q)break;const on=cmd==="freeze"||cmd==="congelar";
  q.frozen=on;q.c.send({t:"adm",a:"freeze",on});say(p,(on?"🧊 ":"🔥 ")+q.name+(on?" congelado.":" liberado."));break}
 case "tp":case "teleport":{
  const a=findP(parts[0]),b=parts[1]?findP(parts[1]):null;
  if(a&&b){if(a.admin&&a!==p&&!p.admin)break;sendTo(a.id,{t:"adm",a:"tp",region:b.region,x:b.x,y:b.y});say(p,"🌀 "+a.name+" → "+b.name);break}
  if(a&&!parts[1]){p.c.send({t:"adm",a:"tp",region:a.region,x:a.x,y:a.y});say(p,"🌀 Você foi até "+a.name);break}
  if(!a&&parts[0]){fwd();break}
  say(p,"❌ Uso: /tp Nick • /tp Nick1 Nick2 • /tp X Y • /tp região");break}
 case "tphere":case "trazer":{
  const q=tgt(parts[0]);if(!q)break;
  sendTo(q.id,{t:"adm",a:"tp",region:p.region,x:p.x,y:p.y});say(p,"🌀 "+q.name+" foi trazido até você.");break}
 case "heal":case "curar":case "revive":case "reviver":{
  const q=parts[0]&&!/^(me|eu)$/i.test(parts[0])?tgt(parts[0]):null;
  if(parts[0]&&!q&&!/^(me|eu)$/i.test(parts[0]))break;
  const a=(cmd==="heal"||cmd==="curar")?"heal":"revive";
  if(q&&q!==p){q.c.send({t:"adm",a});say(p,"✨ "+q.name+(a==="heal"?" curado.":" revivido."))}else fwd();break}
 case "announce":case "say":case "anuncio":case "anunciar":{
  const msg=clean(parts.join(" "),200);if(!msg){say(p,"❌ Uso: /announce mensagem");break}
  players.forEach(q=>q.c.send({t:"announce",msg,from:p.name}));break}
 case "time":case "hora":{
  const v=(parts[0]==="set"?parts[1]:parts[0]||"").toLowerCase(),M={day:"day",dia:"day",dawn:"dawn",amanhecer:"dawn",dusk:"dusk",entardecer:"dusk",night:"night",noite:"night",auto:"auto",normal:"auto"};
  const hm=/^(\d{1,2})(?::(\d{1,2}))?$/.exec(v||"");
  if(hm&&Number(hm[1])<24){M[v]="h"+Number(hm[1])+":"+Number(hm[2]||0)}
  if(!M[v]){say(p,"❌ Uso: /time day|dawn|dusk|night|auto|HH[:MM] (ex.: /time 23:30)");break}
  ENV.time=M[v];players.forEach(q=>q.c.send({t:"env",time:ENV.time,weather:ENV.weather}));say(p,"🕒 Hora: "+ENV.time);break}
 case "weather":case "clima":{
  const v=(parts[0]==="set"?parts[1]:parts[0]||"").toLowerCase(),M={clear:"clear",limpo:"clear",sol:"clear",auto:"auto",normal:"auto",rain:"rain",chuva:"rain",storm:"storm",tempestade:"storm",snow:"snow",neve:"snow",fog:"fog",neblina:"fog"};
  if(!M[v]){say(p,"❌ Uso: /weather auto|clear|rain|storm|snow|fog");break}
  ENV.weather=M[v];players.forEach(q=>q.c.send({t:"env",time:ENV.time,weather:ENV.weather}));say(p,"🌦️ Clima: "+ENV.weather);break}
 case "god":case "fly":case "noclip":case "speed":case "velocidade":case "give":case "dar":case "set":case "definir":fwd();break;
 default:say(p,"❓ Comando desconhecido: /"+cmd+" — use /help.");
 }
}

/* ---------- MERCADO ENTRE JOGADORES (anúncios com taxa, caixa de ganhos e devolução) ----------
 * O servidor guarda anúncios, ganhos do vendedor e itens a receber (compras/cancelados/vencidos).
 * Moedas e itens do jogador ainda vivem no aparelho dele (como no resto do jogo): o servidor limita
 * quantidade, preço e ritmo, e registra tudo. */
const MK_FEE=.05,MK_MAX=10,MK_TTL=Number(process.env.MK_TTL_MS)||72*36e5,MK_MAXP=2e9,MK_MATS=["ferro","osso","cristal","escama","essencia","coracao"];
function mkObj(){const m=mem.market=mem.market||{};m.n=m.n||1;m.list=m.list||[];m.proc=m.proc||{};m.ret=m.ret||{};m.hist=m.hist||[];m.vol=m.vol||0;return m}
function saveMarket(){
 if(pool){pool.query("INSERT INTO srv_kv(k,v) VALUES('market',$1) ON CONFLICT (k) DO UPDATE SET v=$1",[JSON.stringify(mkObj())]).catch(()=>{})}
 else persistFile();
}
function mkItem(k,i,q){
 k=String(k||"");i=String(i||"");if(!/^[a-z0-9_]{1,40}$/.test(i))return null;
 if(k==="mat"){if(!MK_MATS.includes(i))return null;q=Math.floor(num(q,1,9999,1))}
 else if(k==="ars"||k==="cos")q=1;else return null;
 return {k,i,q};
}
function mkPubList(k){
 const m=mkObj(),last={};
 m.hist.forEach(h=>{last[h.k+":"+h.i]=h.u});
 const list=m.list.filter(l=>!k||l.k===k).sort((a,b)=>a.p/a.q-b.p/b.q||a.t-b.t).slice(0,300).map(l=>({id:l.id,sn:l.sn,k:l.k,i:l.i,q:l.q,p:l.p,t:l.t,u:l.u}));
 return {list,last};
}
function mkPending(u){const m=mkObj();return {gold:m.proc[u]||0,items:m.ret[u]||[]}}
function mkErr(p,msg){p.c.send({t:"merr",msg})}
function marketMsg(p,m){
 const mk=mkObj();
 if(m.t==="mlist"){if(!bucket2(p,"mkl",1,4))return;const r=mkPubList(m.k?String(m.k):"");p.c.send({t:"mlist",list:r.list.map(l=>Object.assign({own:l.u===p.user?1:0},l,{u:undefined})),last:r.last,fee:MK_FEE});return}
 if(!p.user)return mkErr(p,"Entre com uma conta (Login) para usar o mercado.");
 if(m.t==="mmine"){
  p.c.send({t:"mine",list:mk.list.filter(l=>l.u===p.user).map(l=>({id:l.id,k:l.k,i:l.i,q:l.q,p:l.p,t:l.t})),proc:mk.proc[p.user]||0,ret:(mk.ret[p.user]||[]).length});return;
 }
 if(!bucket2(p,"mkw",.5,4))return mkErr(p,"Calma! Muitas ações seguidas.");
 if(m.t==="mclaim"){
  const g=mk.proc[p.user]||0,items=mk.ret[p.user]||[];
  if(!g&&!items.length)return;
  delete mk.proc[p.user];delete mk.ret[p.user];saveMarket();
  p.c.send({t:"mclaimed",gold:g,items});
  console.log("🏪 caixa:",p.user,"ouro",g,"itens",items.length);return;
 }
 if(m.t==="msell"){
  if(p.level<=NEWBIE_LV)return mkErr(p,"O mercado exige nível "+(NEWBIE_LV+1)+".");
  const it=mkItem(m.k,m.i,m.q),price=Math.floor(num(m.p,0,MK_MAXP,0));
  if(!it||price<1)return mkErr(p,"Anúncio inválido.");
  if(mk.list.filter(l=>l.u===p.user).length>=MK_MAX)return mkErr(p,"Você já tem "+MK_MAX+" anúncios ativos.");
  if(it.k!=="mat"&&mk.list.some(l=>l.u===p.user&&l.k===it.k&&l.i===it.i))return mkErr(p,"Você já anunciou esse item.");
  const l={id:mk.n++,u:p.user,sn:p.name,k:it.k,i:it.i,q:it.q,p:price,t:Date.now()};
  mk.list.push(l);saveMarket();
  p.c.send({t:"mok",id:l.id,k:l.k,i:l.i,q:l.q,p:l.p});
  console.log("🏪 anúncio:",p.user,l.k,l.i,"x"+l.q,"por",l.p);return;
 }
 if(m.t==="mcancel"){
  const ix=mk.list.findIndex(l=>l.id===Number(m.id)&&l.u===p.user);if(ix<0)return mkErr(p,"Anúncio não encontrado.");
  const l=mk.list.splice(ix,1)[0];(mk.ret[p.user]=mk.ret[p.user]||[]).push({k:l.k,i:l.i,q:l.q});saveMarket();
  p.c.send({t:"mcanc",id:l.id});return;
 }
 if(m.t==="mbuy"){
  if(p.level<=NEWBIE_LV)return mkErr(p,"O mercado exige nível "+(NEWBIE_LV+1)+".");
  const ix=mk.list.findIndex(l=>l.id===Number(m.id));if(ix<0)return mkErr(p,"Esse anúncio já foi vendido ou removido.");
  const l=mk.list[ix];
  if(l.u===p.user)return mkErr(p,"Você não pode comprar o próprio anúncio.");
  if(num(m.gold,0,1e12,0)<l.p)return mkErr(p,"Moedas insuficientes.");
  mk.list.splice(ix,1);
  const fee=Math.max(1,Math.floor(l.p*MK_FEE)),net=l.p-fee;
  mk.proc[l.u]=(mk.proc[l.u]||0)+net;(mk.ret[p.user]=mk.ret[p.user]||[]).push({k:l.k,i:l.i,q:l.q});
  mk.hist.push({k:l.k,i:l.i,u:Math.max(1,Math.round(l.p/l.q)),t:Date.now()});if(mk.hist.length>300)mk.hist.splice(0,mk.hist.length-300);
  mk.vol+=l.p;saveMarket();
  p.c.send({t:"mgot",id:l.id,price:l.p,k:l.k,i:l.i,q:l.q});
  players.forEach(q=>{if(q.user===l.u)q.c.send({t:"msold",k:l.k,i:l.i,q:l.q,p:l.p,net,by:p.name})});
  console.log("🏪 venda:",l.u,"->",p.user,l.k,l.i,"x"+l.q,"por",l.p,"(taxa",fee+")");return;
 }
}
function mkExpire(){
 const mk=mkObj(),now=Date.now();let n=0;
 mk.list=mk.list.filter(l=>{if(now-l.t<MK_TTL)return true;(mk.ret[l.u]=mk.ret[l.u]||[]).push({k:l.k,i:l.i,q:l.q});n++;return false});
 if(n){saveMarket();console.log("🏪",n,"anúncio(s) vencido(s) devolvidos à caixa")}
}
setInterval(()=>{try{mkExpire()}catch(e){console.error("mkExpire",e)}},Math.min(60000,Math.max(500,MK_TTL/2)));

/* ---------- EVENTOS SEMANAIS: evento da semana, ranking, recompensa do Top 3 ----------
   O servidor só guarda pontos e o ranking; os eventos em si rodam no cliente. Pontos são
   limitados por ritmo e por hora, mas o cliente é confiável como no resto do jogo. */
const EV_KEYS=["meteoros","mare","pesca","lua","tesouro","forja"];
const EV_NAMES=["Chuva de Meteoros","Maré Vermelha","Festival da Pesca","Lua de Sangue","Caça ao Tesouro","Maratona da Forja"];
let evDirty=false;
function evObj(){const e=mem.evt=mem.evt||{};e.w=e.w||0;e.sc=e.sc||{};e.claimed=e.claimed||{};if(e.ovr===undefined)e.ovr=null;return e}
function saveEvt(){
 if(pool){pool.query("INSERT INTO srv_kv(k,v) VALUES('evt',$1) ON CONFLICT (k) DO UPDATE SET v=$1",[JSON.stringify(evObj())]).catch(()=>{})}
 else persistFile();
}
function evId(e){return e.ovr!=null?e.ovr:(weekId()%EV_KEYS.length)}
function evTop(e,n){return Object.keys(e.sc).map(u=>({u,p:e.sc[u].p,n:e.sc[u].n})).sort((a,b)=>b.p-a.p||(a.u<b.u?-1:1)).slice(0,n)}
function evRoll(){
 const e=evObj(),w=weekId();
 if(e.w!==w){
  if(e.w&&Object.keys(e.sc).length){
   const prevId=e.ovr!=null?e.ovr:(e.w%EV_KEYS.length);
   e.prev={w:e.w,id:prevId,res:{}};evTop(e,3).forEach((x,i)=>{e.prev.res[x.u]=i+1});
  }
  e.w=w;e.sc={};e.ovr=null;
  const keep={};Object.keys(e.claimed).forEach(k=>{if(e.prev&&k.indexOf(e.prev.w+":")===0)keep[k]=1});e.claimed=keep;
  saveEvt();
  players.forEach(q=>{try{q.c.send({t:"evt",id:evId(e)})}catch(er){}});
 }
 return e;
}
function evMsg(p,m){
 const e=evRoll();
 if(m.t==="evinfo"){
  if(!bucket2(p,"evi",.5,4))return;
  const top=evTop(e,10),me=p.user?e.sc[p.user]:null;
  let rank=0;
  if(me)rank=Object.keys(e.sc).filter(u=>e.sc[u].p>me.p||(e.sc[u].p===me.p&&u<p.user)).length+1;
  const pr=e.prev&&p.user&&e.prev.res[p.user]&&!e.claimed[e.prev.w+":"+p.user]?{id:e.prev.id,rank:e.prev.res[p.user],w:e.prev.w}:null;
  p.c.send({t:"evi",id:evId(e),w:e.w,top:top.map(x=>({n:x.n,p:x.p})),me:me?{p:me.p,rank}:null,n:Object.keys(e.sc).length,prev:pr});return;
 }
 if(m.t==="evp"){
  if(!p.user||!bucket2(p,"evp",.25,5))return;
  let d=Math.floor(num(m.d,0,40,0));if(d<1)return;
  const now=Date.now();p.evh=p.evh&&now-p.evh.t<36e5?p.evh:{t:now,s:0};
  d=Math.min(d,1500-p.evh.s);if(d<1)return;p.evh.s+=d;
  const s=e.sc[p.user]||(e.sc[p.user]={p:0,n:p.name});s.p+=d;s.n=p.name;evDirty=true;return;
 }
 if(m.t==="evclaim"){
  if(!p.user||!e.prev)return;
  const rk=e.prev.res[p.user],k=e.prev.w+":"+p.user;
  if(!rk||e.claimed[k])return;
  e.claimed[k]=1;saveEvt();
  p.c.send({t:"evre",id:e.prev.id,rank:rk,w:e.prev.w});
  console.log("🎉 recompensa de evento:",p.user,"evento",EV_KEYS[e.prev.id],"rank",rk);return;
 }
}
setInterval(()=>{try{if(evDirty){evDirty=false;saveEvt()}}catch(e){console.error("evt",e)}},20000);
setInterval(()=>{try{evRoll()}catch(e){}},60000);

/* ---------- ARENA RANQUEADA (1x1): fila, Elo, temporadas mensais, recompensas ----------
 * O servidor casa dois jogadores logados com Elo parecido, abre uma contagem e só aceita golpes entre os dois
 * depois dela. Quem cair (rkdie), sair da arena, desistir ou desconectar perde. Passou 3 min: vence quem tem
 * mais % de vida. O Elo só muda se os dois não se enfrentaram 3x na última hora (anti-combinação). */
const RK_TIERS=[["Bronze","🥉",0],["Prata","🥈",1100],["Ouro","🥇",1300],["Platina","💠",1500],["Diamante","💎",1700],["Mestre","👑",1900]];
const RK_CD=7500,RK_FIGHT=180000,RK_MINGAMES=5;
const rkTierOf=e=>{let t=0;RK_TIERS.forEach((x,i)=>{if(e>=x[2])t=i});return t};
const rkSeasonId=()=>{const d=new Date();return d.getUTCFullYear()*12+d.getUTCMonth()};
const rkSeasonNo=id=>id-(2026*12+11)+1;
const rkSeasonEnd=id=>Date.UTC(Math.floor(id/12),id%12+1,1);
function rankObj(){const r=mem.rank=mem.rank||{};r.pl=r.pl||{};r.claimed=r.claimed||{};if(!r.season)r.season=rkSeasonId();return r}
function saveRank(){
 if(pool){pool.query("INSERT INTO srv_kv(k,v) VALUES('rank',$1) ON CONFLICT (k) DO UPDATE SET v=$1",[JSON.stringify(rankObj())]).catch(()=>{})}
 else persistFile();
}
function rkRec(u,name){
 const r=rankRoll(),a=r.pl[u]||(r.pl[u]={name:name||u,elo:1000,w:0,l:0,d:0,g:0,st:0,best:1000});
 if(name)a.name=name;return a;
}
function rkResults(r){
 const res={},list=Object.keys(r.pl).map(u=>Object.assign({u},r.pl[u])).filter(x=>x.g>=RK_MINGAMES).sort((a,b)=>b.elo-a.elo);
 list.forEach((x,i)=>{res[x.u]={elo:x.elo,tier:rkTierOf(x.elo),rank:i+1,g:x.g}});
 return res;
}
function rankRoll(){
 const r=rankObj(),s=rkSeasonId();
 if(r.season!==s){
  r.prev={id:r.season,res:rkResults(r)};
  Object.keys(r.pl).forEach(u=>{const a=r.pl[u];a.elo=Math.round(1000+(a.elo-1000)*.5);a.w=a.l=a.d=a.g=a.st=0;a.best=a.elo});
  r.season=s;saveRank();
  players.forEach(q=>{if(q.user)q.rkt=rkTierOf((r.pl[q.user]||{elo:1000}).elo)});
 }
 return r;
}
const RKQ=new Map(),RKH={};
let rkNext=1;
function rkTop(r,n){return Object.keys(r.pl).map(u=>Object.assign({u},r.pl[u])).filter(x=>x.g>=1).sort((a,b)=>b.elo-a.elo||b.w-a.w).slice(0,n)}
function rkSendList(p){
 const r=rankRoll(),top=rkTop(r,10),a=p.user?r.pl[p.user]:null;
 const all=Object.keys(r.pl).map(u=>({u,e:r.pl[u].elo,g:r.pl[u].g})).filter(x=>x.g>=1).sort((a,b)=>b.e-a.e);
 const pos=a?all.findIndex(x=>x.u===p.user)+1:0;
 let claim=null;
 if(p.user&&r.prev&&r.prev.res[p.user]&&!r.claimed[r.prev.id+":"+p.user])claim=r.prev.res[p.user];
 p.c.send({t:"rkt",season:rkSeasonNo(r.season),left:rkSeasonEnd(r.season)-Date.now(),q:RKQ.size,inq:RKQ.has(p.id)?1:0,
  top:top.map(x=>({name:x.name,elo:x.elo,tier:rkTierOf(x.elo),w:x.w,l:x.l})),
  me:a?{elo:a.elo,tier:rkTierOf(a.elo),w:a.w,l:a.l,d:a.d,g:a.g,st:a.st,best:a.best,pos}:null,claim});
}
function rkSetPvp(p,on){p.pvp=!!on;const o={t:"pv",id:p.id,on:on?1:0};p.c.send(o);inRoom(p,q=>q.c.send(o))}
function rkMsg(p,m){
 const r=rankRoll();
 if(m.t==="rklist"){if(bucket2(p,"rkl",1,3))rkSendList(p);return}
 if(m.t==="rkq"){
  if(!m.on){RKQ.delete(p.id);p.c.send({t:"rkq",on:0,q:RKQ.size});return}
  const why=!p.user?"Entre com uma conta (Login) para jogar ranqueado.":p.level<=NEWBIE_LV?"A arena ranqueada exige nível "+(NEWBIE_LV+1)+".":p.rk?"Você já está em um duelo.":(p.lobby||p.trade)?"Saia do lobby/troca antes.":"";
  if(why){p.c.send({t:"rkq",on:0,msg:why,q:RKQ.size});return}
  rkRec(p.user,p.name);RKQ.set(p.id,{t:Date.now()});p.c.send({t:"rkq",on:1,q:RKQ.size});return;
 }
 if(m.t==="rkclaim"){
  if(!p.user||!r.prev)return;
  const k=r.prev.id+":"+p.user,res=r.prev.res[p.user];
  if(!res||r.claimed[k])return;
  r.claimed[k]=1;saveRank();
  p.c.send({t:"rkre",tier:res.tier,rank:res.rank,season:rkSeasonNo(r.prev.id)});
  console.log("🏅 recompensa de temporada:",p.user,"tier",res.tier,"rank",res.rank);return;
 }
 const mt=p.rk;if(!mt||mt.over)return;
 if(m.t==="rkdie"){if(Date.now()>=mt.start-500)rkEnd(mt,p);return}
 if(m.t==="rkff"){rkEnd(mt,p);return}
 if(m.t==="rkdecl"){if(Date.now()<mt.start)rkCancel(mt,p.name+" não está disponível.");return}
}
function rkCancel(mt,why){
 if(mt.over)return;mt.over=1;
 [mt.a,mt.b].forEach(i=>{const q=players.get(i);if(!q)return;q.rk=null;rkSetPvp(q,false);q.c.send({t:"rke",cancel:1,msg:why||"Duelo cancelado."})});
}
function rkStart(a,b){
 const mt={id:rkNext++,a:a.id,b:b.id,start:Date.now()+RK_CD,end:Date.now()+RK_CD+RK_FIGHT,over:0};
 a.rk=mt;b.rk=mt;RKQ.delete(a.id);RKQ.delete(b.id);
 [a,b].forEach(q=>rkSetPvp(q,true));
 const ra=rkRec(a.user,a.name),rb=rkRec(b.user,b.name);
 a.c.send({t:"rkm",side:0,cd:RK_CD/1000,opp:{id:b.id,name:b.name,level:b.level,elo:rb.elo,tier:rkTierOf(rb.elo)},limit:RK_FIGHT/1000});
 b.c.send({t:"rkm",side:1,cd:RK_CD/1000,opp:{id:a.id,name:a.name,level:a.level,elo:ra.elo,tier:rkTierOf(ra.elo)},limit:RK_FIGHT/1000});
 console.log("⚔️ duelo ranqueado:",a.name,"x",b.name);
}
function rkEnd(mt,loser){
 if(!mt||mt.over)return;mt.over=1;
 const A=players.get(mt.a),B=players.get(mt.b);
 if(!A||!B){[A,B].forEach(q=>{if(q){q.rk=null;rkSetPvp(q,false)}});return}
 const r=rankRoll(),ra=rkRec(A.user,A.name),rb=rkRec(B.user,B.name);
 const draw=!loser,winner=draw?null:(loser===A?B:A);
 const key=[A.user,B.user].sort().join("|"),now=Date.now();
 const h=(RKH[key]=(RKH[key]||[]).filter(t=>now-t<36e5));
 const counted=h.length<3;h.push(now);
 const exp=1/(1+Math.pow(10,(rb.elo-ra.elo)/400)),K=32;
 const sa=draw?.5:winner===A?1:0;
 let da=counted?Math.round(K*(sa-exp)):0,db=counted?-da:0;
 if(counted&&da===0&&!draw){da=winner===A?1:-1;db=-da}
 ra.elo=Math.max(0,ra.elo+da);rb.elo=Math.max(0,rb.elo+db);
 [[A,ra,sa],[B,rb,1-sa]].forEach(([q,rc,s])=>{
  rc.g++;if(s===1){rc.w++;rc.st++}else if(s===0){rc.l++;rc.st=0}else{rc.d++}
  if(rc.elo>rc.best)rc.best=rc.elo;
 });
 saveRank();
 [[A,ra,da,sa],[B,rb,db,1-sa]].forEach(([q,rc,d,s])=>{
  q.rk=null;q.prot=Date.now()+3000;q.lastHit=null;rkSetPvp(q,false);q.rkt=rkTierOf(rc.elo);
  const gold=s===1&&counted?Math.min(250000,300*q.level):s===.5?0:counted?Math.min(60000,60*q.level):0;
  q.c.send({t:"rke",win:s===1?1:s===0?0:2,d,elo:rc.elo,tier:rkTierOf(rc.elo),gold,counted:counted?1:0,st:rc.st,opp:(q===A?B:A).name});
 });
}
function rkLeave(p){RKQ.delete(p.id);if(p.rk&&!p.rk.over)rkEnd(p.rk,p)}
function rkTick(){
 const now=Date.now();
 players.forEach(p=>{
  const mt=p.rk;if(!mt||mt.over||mt.a!==p.id)return;
  const A=p,B=players.get(mt.b);
  if(!B){rkEnd(mt,A);return}
  if(now>=mt.start+6000){
   const inA=A.region==="awaken_arena",inB=B.region==="awaken_arena";
   if(!inA||!inB){rkEnd(mt,!inA?A:B);return}
  }
  if(now>=mt.start+1500){
   if(A.hp<=0&&B.hp>0){rkEnd(mt,A);return}
   if(B.hp<=0&&A.hp>0){rkEnd(mt,B);return}
  }
  if(now>=mt.end){
   const fa=A.hp/Math.max(1,A.mhp),fb=B.hp/Math.max(1,B.mhp);
   rkEnd(mt,Math.abs(fa-fb)<.02?null:fa<fb?A:B);
  }
 });
 const q=[...RKQ.entries()].filter(([id])=>players.has(id)).sort((x,y)=>x[1].t-y[1].t);
 RKQ.forEach((v,id)=>{if(!players.has(id))RKQ.delete(id)});
 const used=new Set();
 for(const [ia,va] of q){
  if(used.has(ia))continue;
  const a=players.get(ia);if(!a||a.rk)continue;
  const ea=rkRec(a.user).elo,wa=(now-va.t)/1000;
  let best=null,bd=1e9;
  for(const [ib,vb] of q){
   if(ib===ia||used.has(ib))continue;
   const b=players.get(ib);if(!b||b.rk||b.user===a.user||sameCrew(a,b))continue;
   const eb=rkRec(b.user).elo,w=Math.max(wa,(now-vb.t)/1000);
   const d=Math.abs(ea-eb),lr=Math.max(a.level,b.level)/Math.max(1,Math.min(a.level,b.level));
   if(d>150+w*8)continue;
   if(w<60&&lr>1.25+w*.01)continue;
   if(d<bd){bd=d;best=b}
  }
  if(best){used.add(ia);used.add(best.id);rkStart(a,best)}
 }
}
setInterval(()=>{try{rkTick()}catch(e){console.error("rkTick",e)}},1500);

/* ---------- TORRE INFINITA: ranking semanal + anti-fraude simples ----------
 * O cliente avisa o início da corrida (tstart) e cada andar concluído (tfl). O servidor só aceita
 * andares em sequência e com um tempo mínimo entre eles. Semana começa na segunda (UTC). */
const TW_MIN_MS=9000;
function towerObj(){
 const t=mem.tower=mem.tower||{};t.all=t.all||{};t.claimed=t.claimed||{};
 if(!t.week)t.week={id:weekId(),best:{}};
 return t;
}
function topOf(best,n){
 return Object.keys(best).map(u=>({u,name:best[u].name,floor:best[u].floor,at:best[u].at||0}))
  .sort((a,b)=>b.floor-a.floor||a.at-b.at).slice(0,n);
}
function saveTower(){
 if(pool){pool.query("INSERT INTO srv_kv(k,v) VALUES('tower',$1) ON CONFLICT (k) DO UPDATE SET v=$1",[JSON.stringify(towerObj())]).catch(()=>{})}
 else persistFile();
}
function towerRoll(){
 const t=towerObj(),w=weekId();
 if(t.week.id!==w){t.prev={id:t.week.id,top:topOf(t.week.best,10)};t.week={id:w,best:{}};saveTower()}
 return t;
}
const TW_REW=[null,{g:5000000,c:150,s:10},{g:3000000,c:100,s:6},{g:2000000,c:70,s:4}];
const twRew=r=>r<=3?TW_REW[r]:{g:1000000,c:40,s:2};
function towerMsg(p,m){
 const t=towerRoll();
 if(m.t==="tstart"){
  let from=Math.floor(Number(m.from))||1;
  const best=p.user?((t.all[p.user]||{}).floor||0):0;
  if(from<1||(from-1)%10!==0||from-1>best)from=1;
  p.tr={floor:from-1,t:Date.now()};
  p.c.send({t:"tst",from,ranked:!!p.user});
 }else if(m.t==="tfl"){
  if(!p.tr||!p.user)return;
  const fl=Math.floor(Number(m.floor));
  if(fl!==p.tr.floor+1||Date.now()-p.tr.t<TW_MIN_MS)return;
  p.tr.floor=fl;p.tr.t=Date.now();
  const a=t.all[p.user]||(t.all[p.user]={floor:0});if(fl>a.floor){a.floor=fl;a.name=p.name}
  const b=t.week.best[p.user];
  if(!b||fl>b.floor){t.week.best[p.user]={name:p.name,floor:fl,at:Date.now()};saveTower()}
 }else if(m.t==="tlist"){
  const top=topOf(t.week.best,20),mine=t.week.best[p.user||"?"],rank=mine?topOf(t.week.best,9999).findIndex(x=>x.u===p.user)+1:0;
  let claim=null;
  if(t.prev&&p.user){const i=t.prev.top.findIndex(x=>x.u===p.user);if(i>=0&&!t.claimed[t.prev.id+":"+p.user])claim=Object.assign({rank:i+1},twRew(i+1))}
  p.c.send({t:"tops",week:t.week.id,left:((t.week.id+1)*7-3)*864e5-Date.now(),top:top.map(x=>({name:x.name,floor:x.floor})),me:{rank,floor:mine?mine.floor:0,all:p.user?((t.all[p.user]||{}).floor||0):0},
   prev:t.prev?t.prev.top.map(x=>({name:x.name,floor:x.floor})):[],claim});
 }else if(m.t==="tclaim"){
  if(!t.prev||!p.user)return;
  const i=t.prev.top.findIndex(x=>x.u===p.user),k=t.prev.id+":"+p.user;
  if(i<0||t.claimed[k]){p.c.send({t:"tinfo",msg:"Nenhuma recompensa semanal disponível para você."});return}
  t.claimed[k]=1;saveTower();
  const r=twRew(i+1);p.c.send({t:"tre",rank:i+1,g:r.g,c:r.c,s:r.s});
  console.log("🏆 recompensa da torre:",p.user,"rank",i+1);
 }
}
const server=http.createServer((req,res)=>{
 const u=req.url.split("?")[0];
 if(u==="/"||u==="/index.html"){sendFile(res,SITE,HTML)}
 else if(u==="/jogo"||u==="/jogo/"){sendFile(res,HTML)}
 else if(u==="/wiki"||u==="/wiki/"){sendFile(res,WIKI)}
 else if(u.startsWith("/api/")){apiMain(req,res)}
 else if(u==="/status"){
  res.writeHead(200,{"Content-Type":"application/json"});res.end(JSON.stringify({online:players.size,max:MAX_PLAYERS,crews:crews.size,wb:WB.on?WB.name:null,pvp:[...players.values()].filter(p=>p.pvp).length}));}
 else{res.writeHead(404);res.end()}
});
server.on("upgrade",(req,sock)=>{
 const key=req.headers["sec-websocket-key"];
 if(!key||String(req.headers.upgrade).toLowerCase()!=="websocket"){sock.destroy();return}
 if(players.size>=MAX_PLAYERS){sock.write("HTTP/1.1 503 Service Unavailable\r\n\r\n");sock.destroy();return}
 const acc=crypto.createHash("sha1").update(key+GUID).digest("base64");
 sock.write("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: "+acc+"\r\n\r\n");
 const c=new Conn(sock);let me=null;
 c.onmsg=m=>{
  if(!me){
   if(m.t!=="join")return;
   me={id:nextId++,c,room:clean(m.room,16)||"mar",name:clean(m.name,14)||"Pirata",race:clean(m.race,12),tool:clean(m.tool,10)||"melee",level:num(m.level,1,999,1),
       region:clean(m.region,24)||"village",x:0,y:0,face:0,hp:1,mhp:1,trade:null,pvp:false,crew:0,cinv:{},streak:0,user:verify(m.tok)||""};
   const bk=banOf(me);
   if(bk){c.send({t:"banned",why:bk.why||"",until:bk.until||0});setTimeout(()=>c.close(),200);return}
   me.admin=!!(me.user&&ADMINS.has(me.user.toLowerCase()));
   me.rkt=me.user?rkTierOf((rankRoll().pl[me.user]||{elo:1000}).elo):0;
   players.set(me.id,me);
   const list=[];inRoom(me,o=>list.push(pub(o)));
   c.send({t:"hello",id:me.id,room:me.room,players:list});
   if(WB.on)c.send(wbInfo());
   c.send({t:"env",time:ENV.time,weather:ENV.weather});
   if(me.admin)c.send({t:"adm",a:"on"});
   inRoom(me,o=>o.c.send({t:"join",p:pub(me)}));
   console.log("+",me.name,"(#"+me.id+") sala",me.room,"—",players.size,"online");
   return;
  }
  handle(me,m);
 };
 c.onclose=()=>{
  if(!me)return;
  rkLeave(me);
  if(me.lobby)lobbyLeave(me);
  if(me.crew)crewLeave(me,me.name+" saiu do jogo.");
  if(me.trade)endTrade(me.trade,me.name+" saiu do jogo.");
  players.delete(me.id);inRoom(me,o=>o.c.send({t:"leave",id:me.id}));
  console.log("-",me.name,"—",players.size,"online");
 };
});
initDb().then(()=>server.listen(PORT,()=>{
 console.log("⚓ Lenda dos Sete Mares — servidor no ar na porta "+PORT);
 console.log("   Neste PC:      http://localhost:"+PORT);
 Object.values(os.networkInterfaces()).flat().filter(i=>i&&i.family==="IPv4"&&!i.internal).forEach(i=>console.log("   Na sua rede:   http://"+i.address+":"+PORT+"   (amigos na mesma rede/VPN)"));
 console.log("   Cada um abre esse endereço no navegador e usa a aba 👥 Jogadores → Conectar.");
}));
