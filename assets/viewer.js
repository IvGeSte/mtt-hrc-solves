Object.assign(D,window.EQ);
const $=q=>document.getElementById(q),P=M.stacks.length,T={};
for(const[k,C]of Object.entries({par:Int32Array,typ:Uint8Array,street:Uint8Array,act:Uint8Array,e0:Uint32Array,eT:Uint8Array,eS:Uint8Array,eP:Uint8Array,eM:Uint8Array,eA:Float32Array,freq:Float32Array,smp:Float32Array,pi:Int32Array,ti:Int32Array,tk:Uint8Array,fr:Uint16Array,ev:Float32Array,pay:Float32Array,eq:Uint16Array,en:Uint16Array})){
  const s=atob(D[k]),b=new Uint8Array(s.length);for(let i=0;i<s.length;i++)b[i]=s.charCodeAt(i);T[k]=new C(b.buffer)}
window.D=null;
const kid=Array(M.n);for(let i=1;i<M.n;i++)if(T.par[i]>=0)(kid[T.par[i]]??=[]).push(i);
const kids=i=>kid[i]||[],HI=Object.fromEntries(M.hands.map((h,i)=>[h,i])),CO=M.hands.map(h=>h.length==2?6:h[2]=='s'?4:12);
const STREET=['Preflop','Flop','Turn','River'],esc=s=>String(s).replace(/[&<>"]/g,c=>'&#'+c.charCodeAt()+';');
const bb=x=>{const v=x/M.bb;return(v>=100?v.toFixed(0):v.toFixed(v<10?2:1).replace(/\.?0+$/,''))+'bb'};
const pct=x=>!isFinite(x)?'–':x>0&&x<.001?'<0.1%':(x*100).toFixed(x<.0995&&x>0?1:0)+'%';
const usd=(x,s)=>!isFinite(x)?'–':(x<-.004?'−':s&&x>.004?'+':'')+(window.M.cur||'$')+Math.abs(x).toFixed(2);
let node=M.start??M.root,pick=-1,view=-1,vs=-1,mode='s',unit='%',hand=HI[M.hand]??HI.AA;

const path=i=>{const r=[i];while(i>0)r.unshift(i=T.par[i]);return r};
function state(i){
  const s={st:[...M.stacks],bet:Array(P).fill(0),tot:Array(P).fill(0),out:Array(P).fill(false),last:Array(P).fill(''),pot:0,street:0,acted:[],top:-1};
  const pay=(p,x)=>{x=Math.min(x,s.st[p]);s.st[p]-=x;s.pot+=x;s.tot[p]+=x;return x};
  const sb=P-2,B=P-1;
  if(M.anteType=='REGULAR')for(let p=0;p<P;p++)pay(p,M.ante);
  if(M.anteType=='BB_ANTE_ANTE_FIRST')pay(B,M.ante);
  s.bet[sb]=pay(sb,M.sb);s.bet[B]=pay(B,M.bb);if(M.anteType=='BB_ANTE_BLIND_FIRST')pay(B,M.ante);
  for(const n of path(i))for(let e=T.e0[n];e<T.e0[n+1];e++){
    const p=T.eP[e];if(T.eS[e]>s.street){s.street=T.eS[e];s.bet.fill(0);s.last=s.last.map((x,q)=>s.out[q]?x:'');s.top=-1}
    s.last[p]=label(e,s);
    if(T.eT[e]==0)s.out[p]=true;
    else{if(T.eT[e]==2)s.bet[p]+=pay(p,T.eA[e]);if(T.eT[e]==3){s.bet[p]+=pay(p,T.eA[e]-s.bet[p]);s.top=p}
      if(!s.acted.includes(p)&&T.eT[e]>1)s.acted.push(p)}}
  if(T.typ[i]==2){const o=[...s.tot].sort((a,b)=>b-a),q=s.tot.indexOf(o[0]),x=o[0]-o[1];s.pot-=x;s.st[q]+=x;s.bet[q]=Math.max(0,s.bet[q]-x);s.street=Math.max(s.street,T.street[i])}
  else s.street=T.street[i];
  return s}
function label(e,s){const t=T.eT[e];if(t<3)return['Fold','Check','Call'][t];if(T.eM[e])return'All-in';
  const a=T.eA[e];if(T.eS[e]==0)return'Raise '+bb(a);
  const post=T.eS[e]>s.street||!s.bet.some(x=>x>0);return post?'Bet '+Math.round(a/s.pot*100)+'%':'Raise '+bb(a)}
const F=(i,h,j)=>T.fr[T.pi[i]+h*kids(i).length+j]/65535,EV=(i,h,j)=>T.ev[T.pi[i]+h*kids(i).length+j];
function reach(p,i){const r=new Float64Array(169).fill(1),a=path(i);
  for(let k=0;k<a.length-1;k++){const n=a[k];if(T.typ[n]==1&&T.act[n]==p&&T.pi[n]>=0){const j=kids(n).indexOf(a[k+1]);for(let h=0;h<169;h++)r[h]*=F(n,h,j)}}return r}
const share=r=>r.reduce((s,x,h)=>s+x*CO[h],0)/1326;
function total(i){const L=kids(i);if(T.pi[i]<0)return L.map(c=>T.freq[c]);
  const r=reach(T.act[i],i),w=share(r)*1326;return L.map((c,j)=>w?r.reduce((s,x,h)=>s+x*CO[h]*F(i,h,j),0)/w:NaN)}
function equity(h,r){let a=0,b=0;for(let o=0;o<169;o++)if(r[o]){const w=r[o]*T.en[h*169+o];a+=w*T.eq[h*169+o]/65535;b+=w}return b?a/b:NaN}
function ranges(a,b){let x=0,y=0;for(let h=0;h<169;h++)if(a[h])for(let o=0;o<169;o++)if(b[o]){const w=a[h]*b[o]*T.en[h*169+o];x+=w*T.eq[h*169+o]/65535;y+=w}return y?x/y:NaN}

const edge=c=>T.e0[c],kind=c=>T.eT[edge(c)],allin=c=>T.eM[edge(c)],n2=x=>(x/M.bb).toFixed(2).replace(/\.?0+$/,''),big=x=>x>=1e6?(x/1e6).toFixed(2).replace(/\.?0+$/,'')+'M':x>=1e3?(x/1e3).toFixed(1).replace(/\.0$/,'')+'k':String(Math.round(x*100)/100);
const UNIT=M.pre?M.pre.reduce((a,b)=>a+b,0)/100:NaN,sg=(x,d=2)=>!isFinite(x)?'–':(x>=0?'+':'−')+Math.abs(x).toFixed(d);
function colour(i,c){const k=kind(c);if(k==0)return'var(--f)';if(k<3)return'var(--c)';if(allin(c))return'var(--j)';return kids(i).filter(x=>kind(x)==3&&!allin(x)).indexOf(c)?'var(--r2)':'var(--r)'}
function short(i,c,s){const e=edge(c),k=kind(c);if(k==0)return'F';if(k==1)return'X';if(k==2)return'C';if(allin(c))return'JAM';return T.eS[e]?'B'+Math.round(T.eA[e]/s.pot*100)+'%':'R'+n2(T.eA[e])}
const words=(i,c,s)=>['folds','checks','calls'][kind(c)]??(allin(c)?'all-in':T.street[i]?'bets '+n2(T.eA[edge(c)])+'bb':'raises '+n2(T.eA[edge(c)])+'bb');
const next=i=>kids(i).find(c=>kind(c)<2)??kids(i)[0];                       // fold, else check
function story(i){const a=[],tag=Array(P).fill('');let raises=0,calls=0;tag[P-2]='SB '+n2(M.sb);tag[P-1]='BB 1';
  for(const n of path(i))for(let e=T.e0[n];e<T.e0[n+1];e++){const p=T.eP[e],k=T.eT[e],z=T.eM[e]?'jam':n2(T.eA[e]);
    if(T.eS[e]){tag[p]=['fold','check','call '+n2(T.eA[e]),T.eM[e]?'jam':'bet '+n2(T.eA[e])][k];if(k==0)a.push({p,t:'fold',k,s:1});continue}
    if(k==0)tag[p]='fold';if(k==1)tag[p]='check';
    if(k==2){calls++;const t=raises?'call':'limp';tag[p]=t+' '+n2(T.eA[e]);a.push({p,t,k})}
    if(k==3){const t=raises==0?(calls?'ISO':'RFI'):raises==1?(calls?'SQZ':'3B'):raises+2+'B';raises++;calls=0;tag[p]=(t=='RFI'||z!='jam'?t+' ':'')+z;a.push({p,t:t+' '+z,k})}}
  return{a:a.filter(x=>!x.s),tag}}
function spotName(i){const A=T.act[i],{a}=story(i);let k=-1;a.forEach((x,j)=>{if(x.p==A)k=j});const own=k>=0?' '+a[k].t:'',r=[];
  for(const x of a.slice(k+1)){const l=r.at(-1);if(l&&l.t==x.t&&x.k==2)l.p.push(M.pos[x.p]);else r.push({p:[M.pos[x.p]],t:x.t,k:x.k})}
  const st=T.street[i];if(st)return M.pos[A]+' on the '+STREET[st].toLowerCase();
  return M.pos[A]+own+(r.length?' vs '+r.map(x=>x.p.join(', ')+' '+x.t).join(' - '):' · RFI')}
const OK=new Uint8Array(M.n).fill(1),all=!!M.cut;
if(!all){const good=new Set(M.good);for(let i=0;i<M.n;i++)OK[i]=i<M.root||i>=M.rootEnd?0:i==M.root?1:OK[T.par[i]]&&(T.typ[i]!=1||(T.street[i]?T.smp[i]>=M.floor:good.has(i)))}
let solved=0;for(let i=0;i<M.n;i++)solved+=OK[i]&&T.typ[i]==1&&!T.street[i];
const whyNot=i=>solved==1?`Only the ${M.pos[T.act[M.root]]}'s decision was solved in this sim, so nothing else can be opened.`:
  i<M.root||i>=M.rootEnd?`Not solved. This sim was solved from the ${M.pos[T.act[M.root]]}'s decision onwards.`:'Too rare in this solve: it got too little solver time to trust, so it can\'t be opened.';
const quality=i=>M.locked?.includes(i)?'Nodelock: part of this range was fixed by hand, so a hand can skip an option even when its EV looks higher.':M.fine&&i<M.rootEnd&&(i<M.fine[0]||i>=M.fine[1])?`Rough solve (CI ${M.ci[0]}): the range is good, but exact mixes and small EV differences are not. Click ${$('mine').textContent} for the decision solved to CI ${M.ci[1]}.`:M.cut&&i!=M.start&&T.smp[i]<1e9?'Solved with less solver time: small EV differences are rough.':M.cut||i>=M.root&&i<M.rootEnd?'':'Not solved: this seat acts before the solved part, so its range is only a quick first guess.';

function go(i,c){if(!OK[i])return;node=i;view=vs=-1;const L=kids(i);
  if(c!=null)pick=c;else if(L.length){let b=L[0];if(T.pi[i]>=0){const h=T.act[i]==M.hero?hand:-1,t=total(i);let m=-1;L.forEach((x,j)=>{const v=h>=0?F(i,h,j):kind(x)==0?0:t[j];if(v>m){m=v;b=x}})}pick=b}else pick=-1;
  history.replaceState(null,'','#'+i);$('tip').hidden=true;draw()}
function ahead(){const r=[];let i=pick;while(i>=0&&r.length<12){r.push(i);if(T.typ[i]==2||T.street[i]>T.street[node])break;i=next(i)}return r}
function seat(p){if(T.typ[node]==1&&T.act[node]==p)return[];
  const f=ahead().find(i=>T.typ[i]==1&&T.act[i]==p);if(f)return[f];
  if(!state(node).out[p]){let i=node,k=0;while(T.typ[i]==1&&k++<40){i=next(i);if(T.typ[i]==1&&T.act[i]==p&&T.street[i]==T.street[node])return[i]}}
  const a=path(node).filter(n=>n!=node&&T.act[n]==p&&T.typ[n]==1);if(a.length){const n=a.at(-1);return[n,path(node)[path(node).indexOf(n)+1]]}return[]}

const LOCK='<svg width="9" height="11" viewBox="0 0 9 11" style="margin-left:4px" aria-label="locked"><path d="M2.2 5V3.2a2.3 2.3 0 0 1 4.6 0V5" fill="none" stroke="currentColor" stroke-width="1.3"/><rect x=".8" y="5" width="7.4" height="5.4" rx="1" fill="currentColor"/></svg>';
const NL=(n,c)=>{const k=M.locked?.indexOf(n)??-1,on=k<0?[]:M.lockOn?.[k]??[];if(k<0||c!=null&&!on.includes(kids(n).indexOf(c)))return'';
  const say=on.map(j=>{const r=T.pi[n]<0?[]:M.hands.filter((h,i)=>F(n,i,j)>.0005);return short(n,kids(n)[j],state(n))+(r.length&&r.length<13?' only with '+r.join(', '):'')}).join('; ');
  return`<svg class="nlk" width="11" height="13" viewBox="0 0 11 13" role="img" aria-label="Range fixed by hand"><title>Nodelock, fixed by hand: ${say}</title><path d="M3 6V4a2.5 2.5 0 0 1 5 0v2" fill="none" stroke="#8a6410" stroke-width="1.6"/><rect x="1" y="5.6" width="9" height="6.8" rx="1.3" fill="#efb52c" stroke="#8a6410"/></svg>`};
const btn=(a,v,l,on)=>`<button data-${a}="${v}" aria-pressed="${!!on}">${l}</button>`;
function draw(){
  const s=state(node),end=T.typ[node]==2,A=end?-1:T.act[node],pre=!end&&T.pi[node]>=0,L=kids(node),t=end?[]:total(node);
  if(view<0)view=end?s.acted.find(p=>!s.out[p])??s.out.indexOf(false):A;
  if(vs<0||vs==view)vs=s.top>=0&&s.top!=view&&!s.out[s.top]?s.top:s.acted.find(p=>p!=view&&!s.out[p])??-1;
  const full=path(node),fut=end?[]:ahead();let h='',st=0;
  const step=(n,on,cls)=>{if(T.street[n]>st){st=T.street[n];h+=`<div class="gap">${STREET[st]}</div>`}const x=state(n);
    const no=!OK[n];h+=`<div class="step ${cls} ${no?'lock':''}" ${no?`data-lock="${n}"`:''}><button class="h" ${no?'aria-disabled="true"':''} data-go="${n}" ${on!=null?`data-c="${on}"`:''}><b>${M.pos[T.act[n]]}${no?LOCK:''}${NL(n)}</b><span class="num">${Math.round(x.st[T.act[n]]/M.bb)}</span></button>`+kids(n).map(c=>`<button ${no?'aria-disabled="true"':''} data-go="${n}" data-c="${c}" class="${c==on?'on':''}" ${c==on&&cls=='past'?`style="background:${colour(n,c)}"`:''}><i class="sw" style="background:${colour(n,c)}"></i>${short(n,c,x)}${NL(n,c)}</button>`).join('')+'</div>'};
  full.forEach((n,k)=>{if(T.typ[n]==1)step(n,n==node?pick:full[k+1],n==node?'now':'past')});
  fut.forEach((n,k)=>{if(T.typ[n]==1&&T.street[n]==T.street[node])step(n,null,'later')});
  const last=end?node:fut.at(-1);
  if(last!=null&&T.typ[last]==2)h+=`<div class="step ${end?'now':'later'} ${OK[last]?'':'lock'}" ${OK[last]?'':`data-lock="${last}"`}><button class="h" data-go="${last}"><b>${T.street[last]?STREET[T.street[last]]:'Result'}${OK[last]?'':LOCK}</b></button></div>`;
  else if(last!=null&&T.street[last]>T.street[node])h+=`<div class="step later ${OK[last]?'':'lock'}" ${OK[last]?'':`data-lock="${last}"`}><button class="h" data-go="${last}"><b>${STREET[T.street[last]]}${OK[last]?'':LOCK}</b></button></div>`;
  $('line').innerHTML=h;const nw=$('line').querySelector('.now');if(nw)$('line').scrollLeft=nw.offsetLeft-$('line').offsetLeft-420;
  const q=end?'':T.street[node]?'After the flop the file has no board: these are averages over all boards and hands. The grid shows the range each player brings to the flop.':quality(node);
  $('warn').hidden=!q;$('warn').textContent=q;$('spot').textContent=end?T.street[node]?'Flop':'Hand over':spotName(node);$('end').innerHTML=end?ending(s):'';
  $('legend').innerHTML=L.map((c,j)=>`<button data-go="${node}" data-c="${c}" class="${c==pick&&mode=='e'?'on':''}"><i class="sw" style="background:${colour(node,c)}"></i>${short(node,c,s)}${NL(node,c)}<span class="num">${isFinite(t[j])?(t[j]*100).toFixed(1)+'%':'–'}</span></button>`).join('');
  const strat=pre&&view==A,m=mode=='e'&&!strat?'s':mode,live=[...new Set([...s.acted,...(A>=0?[A]:[])])].filter(p=>!s.out[p]),opp=live.filter(p=>p!=view);
  $('mode').innerHTML=(strat?btn('mode','e','EV',m=='e'):'')+btn('mode','q','Equity',m=='q')+btn('mode','s',strat?'Strategy':'Range',m=='s');
  $('unit').hidden=m!='e';$('unit').innerHTML=btn('unit','%','%',unit=='%')+btn('unit','$',M.cur||'$',unit=='$');
  $('opp').hidden=!(live.length>1&&(end||T.street[node]||m=='q'&&opp.length>1));
  $('opp').innerHTML=end||T.street[node]?live.map(p=>btn('view',p,M.pos[p],p==view)).join(''):opp.map(p=>btn('vs',p,'vs '+M.pos[p],p==vs)).join('');
  grid(m,strat);
  const {tag}=story(node);h=`<div class="oval"></div><div class="potc">Pot<b class="num">${n2(s.pot)}bb</b></div>`;
  for(let p=0;p<P;p++){const g=(p-(M.hero<0?P-1:M.hero))/P*2*Math.PI+Math.PI/2;
    h+=`<div class="seat ${s.out[p]?'out':''} ${p==A?'turn':''}" style="left:${50+41*Math.cos(g)}%;top:${50+40*Math.sin(g)}%"><button data-seat="${p}" ${(x=>x!=null&&!OK[x]?`data-lock="${x}" aria-disabled="true"`:'')(seat(p)[0])} aria-label="${M.pos[p]} ${esc(M.names[p])}">${M.pos[p]}${p==M.hero&&M.hand?`<i>${M.hand}</i>`:''}<small class="num">${s.st[p]>0||s.out[p]?n2(s.st[p])+'bb':'all-in'}</small></button>${p==P-3||P==2&&p==0?'<span class="d">D</span>':''}${tag[p]?`<em>${tag[p]}</em>`:''}</div>`}
  $('table').innerHTML=h;replies(s,pre,A)}

function mix(v,hi,lo){if(!isFinite(v))return'var(--f)';const g=v>=0,t=g?Math.sqrt(Math.min(1,v/hi)):Math.min(1,-v/lo),a=g?[46,160,95]:[208,72,90];return`rgb(${a.map(x=>Math.round(255+(x-255)*(.04+.96*t))).join()})`}
function grid(m,strat){
  const r=reach(view,node),L=kids(node),n=L.length,j=L.indexOf(pick),o=vs>=0?reach(vs,node):new Float64Array(169).fill(1),R='AKQJT98765432',k=unit=='$'?1:1/UNIT;let hi=.01,h='';
  if(m=='e')for(let i=0;i<169;i++)if(EV(node,i,j)>hi)hi=EV(node,i,j);
  for(let a=0;a<13;a++)for(let b=0;b<13;b++){const name=a==b?R[a]+R[a]:a<b?R[a]+R[b]+'s':R[b]+R[a]+'o',i=HI[name],w=r[i];let bg='',x='',c=i==hand?'pin ':'';
    if(w<=.0005)c+='no';
    else if(m=='q'){const e=equity(i,o);x=pct(e);bg=mix(e-.5,.35,.3);c+='play'}
    else if(m=='e'){const v=EV(node,i,j);x=isFinite(v)?(v*k).toFixed(2).replace(/^-0\.00$/,'0.00').replace('-','−'):'–';bg=mix(v,hi,Math.max(hi*.08,.02));if(F(node,i,j)>.01)c+='play'}
    else if(strat){let z=0,g=[];L.forEach((q,y)=>{const f=F(node,i,y)*100;if(f>.05)g.push(`${colour(node,q)} ${z}% ${z+f}%`);z+=f});const f0=kind(L[0])==0?F(node,i,0):0;x=1-f0>.005?pct(1-f0):'';bg=`linear-gradient(90deg,${g.join()||'var(--f) 0 100%'}) bottom/100% ${Math.max(8,w*100)}% no-repeat var(--panel)`}
    else{x=pct(w);bg=`linear-gradient(var(--c),var(--c)) bottom/100% ${Math.max(8,w*100)}% no-repeat var(--panel)`}
    h+=`<button data-hand="${i}" class="${c}" style="background:${bg}">${name}${x?`<small>${x}</small>`:''}</button>`}
  $('grid').className=m=='s'?'':'ev';$('grid').innerHTML=h}

function tip(i,el){
  const s=state(node),A=T.act[node],H=M.hands[i],L=kids(node);let h=`<b class="t">Details for ${H}</b>`;
  if(T.typ[node]==1&&T.pi[node]>=0&&view==A){
    if(reach(A,node)[i]<.0005)h+=`<div class="l">${M.pos[A]} never has ${H} here.</div>`;
    let b=0;L.forEach((c,j)=>{if(F(node,i,j)>F(node,i,b))b=j});
    L.forEach((c,j)=>{const v=EV(node,i,j),w=`${(F(node,i,j)*100).toFixed(1)}% ${words(node,c,s)}`;h+=`<div>${j==b?`<b>${w}</b>`:w}</div><div class="l">${sg(v/UNIT)}% table equity <span class="num ${v>.004?'g':v<-.004?'b':''}">${sg(v)}${M.cur||'$'}</span></div>`})}
  const o=s.acted.filter(p=>p!=view&&!s.out[p]);
  for(const p of o)h+=`<div>${pct(equity(i,reach(p,node)))} equity against ${M.pos[p]}</div>`;
  if(!o.length&&!(T.pi[node]>=0))h+=`<div>${pct(reach(view,node)[i])} still in the range</div>`;
  const t=$('tip');t.innerHTML=h;t.hidden=false;const r=el.getBoundingClientRect(),w=t.offsetWidth,g=t.offsetHeight;
  t.style.left=Math.max(8,r.right+8+w>innerWidth?r.left-w-8:r.right+8)+'px';t.style.top=Math.max(8,Math.min(innerHeight-g-8,r.top-20))+'px'}

function ending(s){
  if(M.cut||T.street[node])return`<p class="note" style="text-align:center;margin-bottom:10px">${T.street[node]?'Play after the flop is not shown. The grid shows the range each player brings to the flop.':'This shared file has no results for the end of the hand.'}</p>`;
  const live=s.out.map((o,p)=>o?-1:p).filter(p=>p>=0),K=T.tk[node],m=live.length==1?`${M.pos[live[0]]} wins the pot.`:live.map(p=>M.pos[p]).join(' and ')+' go to showdown.';
  if(T.ti[node]<0||K>3)return`<p class="note" style="text-align:center;margin-bottom:10px">${m}</p>`;
  const v=(r,p)=>T.pay[T.ti[node]+r*P+p],who=[...Array(P).keys()].filter(p=>s.tot[p]>M.ante||!s.out[p]),o=K==3&&v(0,live[0])<v(2,live[0])?[2,1,0]:[0,1,2];
  let h=`<p class="note">${m} What each stack is worth after it, prizes and bounties:</p><table class="rep" style="margin:4px 0 10px"><tr><th>Player</th><th>Before</th>`+(K==1?'<th>After</th><th>Change</th>':`<th>${M.pos[live[0]]} wins</th><th>Split</th><th>${M.pos[live[1]]} wins</th>`)+'</tr>';
  for(const p of who)h+=`<tr><td>${M.pos[p]}</td><td class="num">${usd(M.pre?.[p])}</td>`+(K==1?`<td class="num">${usd(v(0,p))}</td><td class="num">${usd(v(0,p)-M.pre[p],1)}</td>`:o.map(r=>`<td class="num">${usd(v(r,p))}</td>`).join(''))+'</tr>';
  if(K==3){const[a,b]=live,e=ranges(reach(a,node),reach(b,node));h+=`<tr><td colspan="5">Range against range: ${M.pos[a]} ${pct(e)}, ${M.pos[b]} ${pct(1-e)}</td></tr>`}
  return h+'</table>'}
function replies(s,pre,A){
  const H=M.hands[hand],L=kids(node),end=T.typ[node]==2,o=s.acted.filter(p=>p!=A&&!s.out[p]);let h='';
  $('repT').textContent=`${H}: equity and replies`;
  const f=L.find(c=>kind(c)==0),c=L.find(c=>kind(c)==2);
  if(pre&&f&&c&&T.tk[f]==1&&T.tk[c]==3){const v=r=>T.pay[T.ti[c]+r*P+A],W=Math.max(v(0),v(2)),l=Math.min(v(0),v(2)),X=T.pay[T.ti[f]+A];
    h+=`<p class="sub">Calling needs ${pct((X-l)/(W-l))} equity. ${H} has ${pct(equity(hand,reach(s.top,node)))} against ${M.pos[s.top]}'s range.</p>`}
  else if(o.length)h+=`<p class="sub">${H} has ${o.map(p=>pct(equity(hand,reach(p,node)))+' against '+M.pos[p]).join(', ')}.</p>`;
  let whole=true;if(pre&&pick>=0)for(let i=pick,k=0;T.typ[i]==1&&T.act[i]!=A&&kind(kids(i)[0])==0&&k++<P;i=kids(i)[0])if(!OK[i])whole=false;
  if(pre&&pick>=0&&kind(pick)==3&&!whole)h+=`<p class="note">Who plays on after this isn't shown: ${solved==1?'only the main decision was solved':'the replies were not solved accurately'}.</p>`;
  else if(pre&&pick>=0&&kind(pick)==3){let i=pick,rows='',all=1,k=0;
    while(T.typ[i]==1&&T.pi[i]>=0&&T.act[i]!=A&&kind(kids(i)[0])==0&&k++<P){const p=T.act[i],r=reach(p,i),g=new Float64Array(169);let a=0,b=0;
      for(let q=0;q<169;q++){const w=r[q]*T.en[hand*169+q],z=1-F(i,q,0);g[q]=r[q]*z;a+=w*z;b+=w}
      const q=b?a/b:0;all*=1-q;rows+=`<tr><td><button data-go="${i}" style="padding:1px 9px">${M.pos[p]}</button></td><td class="num">${pct(q)}</td><td class="num">${q?pct(equity(hand,g)):'–'}</td></tr>`;i=kids(i)[0]}
    if(rows)h+=`<p class="sub">When ${M.pos[A]} ${allin(pick)?'goes all-in':words(node,pick,s)}, everyone folds ${pct(all)}</p><table class="rep"><tr><th>If it folds to</th><th>Plays on</th><th>${H} equity against that</th></tr>${rows}</table>`}
  $('rep').innerHTML=h||`<p class="note">${end?'Hover a hand in the grid for its equity.':'Pick a raise or all-in to see who plays on, and your equity against them.'}</p>`}
(function(){
  $('title').textContent=document.title=M.title;const G=M.set,all=[...M.stacks,...(G.others||[])],avg=all.reduce((a,b)=>a+b,0)/all.length,row=(a,b)=>`<tr><td>${a}</td><td class="p">${b}</td></tr>`;
  
  const nPay=Object.keys(M.prizes).length,places=Math.max(0,...Object.keys(M.prizes).map(k=>+k.split('-').at(-1)));
  $('meta').innerHTML=[['Type',(G.bounty&&G.bounty!='NONE'&&M.bounties.length?G.bounty:'No bounty')+(G.others?'':', final table')],['Players',all.length],['Paid',M.paid||places],['Average',n2(avg)+'bb']].map(x=>`<div><small>${x[0]}</small>${x[1]}</div>`).join('');
  let h='';if(M.bf){h='<table class="bf"><tr><th class="x"></th>'+M.pos.map((p,i)=>`<th>${p}<small>${n2(M.stacks[i])}</small></th>`).join('')+'</tr>';
    M.bf.forEach((r,i)=>{h+=`<tr class="${i==M.hero?'us':''}"><th>${M.pos[i]}<small>${n2(M.stacks[i])}</small></th>`+r.map((v,j)=>{if(i==j||v==null)return'<td class="x"></td>';const rp=v/(1+v)-.5,t=Math.min(1,Math.abs(rp)/.22),c=(rp<0?[96,190,120]:[236,120,100]).map(x=>Math.round(255+(x-255)*(.12+.88*t)));return`<td style="background:rgb(${c})" title="${M.pos[i]} risks chips against ${M.pos[j]}: bubble factor ${v.toFixed(2)}, needs ${(50+rp*100).toFixed(1)}% in an even all-in">${v.toFixed(2)}<small>${sg(rp*100,1)}%</small></td>`}).join('')+'</tr>'});
    h+='</table><p class="note" style="text-align:center;margin:8px 0 12px">Row against column. Small number: extra equity needed over 50% in an all-in.</p>'}
  const S=all.map((x,i)=>[x/M.bb,i<P?i:-1]).sort((a,b)=>b[0]-a[0]),W=620,Hh=150,mx=S[0][0],bw=W/S.length;
  h+=`<svg viewBox="-34 -14 ${W+40} ${Hh+34}" style="display:block;width:100%;max-width:640px;margin:0 auto" font-family="Inter" font-size="11.5" fill="currentColor">`+[0,.5,1].map(q=>`<line x1="0" x2="${W}" y1="${Hh-q*Hh}" y2="${Hh-q*Hh}" stroke="var(--line)"/><text x="-6" y="${Hh-q*Hh+4}" text-anchor="end" opacity=".65">${Math.round(mx*q)}</text>`).join('')+
    S.map(([v,p],i)=>{const y=Hh-v/mx*Hh,few=S.length<=20;return few?`<rect x="${i*bw+bw*.14}" y="${y}" width="${bw*.72}" height="${Hh-y}" rx="2" fill="${p==M.hero?'var(--acc)':'var(--now2)'}"/><text x="${(i+.5)*bw}" y="${y-4}" text-anchor="middle">${v.toFixed(1)}</text><text x="${(i+.5)*bw}" y="${Hh+15}" text-anchor="middle" font-weight="600">${p<0?'':M.pos[p]}</text>`:`<rect x="${i*bw}" y="${y}" width="${bw+.3}" height="${Hh-y}" fill="var(--now2)"/>`+(p>=0?`<circle cx="${(i+.5)*bw}" cy="${y}" r="4" fill="${p==M.hero?'var(--acc)':'var(--bad)'}"/>`:'')}).join('')+'</svg><p class="note" style="text-align:center">Stacks in bb, biggest first</p>';
  $('bf').innerHTML=h;
  if(M.notes)$('notes').lastElementChild.innerHTML=esc(M.notes).replace(/&#42;&#42;/g,'**').replace(/^# .*\n+/,'').replace(/\*\*(.+?)\*\*/g,'<b>$1</b>').replace(/`(.+?)`/g,'$1').replace(/\n- /g,'<br>• ').replace(/\n\n/g,'<br><br>').replace(/\n/g,'<br>');else $('notes').remove();
  const sum=Object.entries(M.prizes).reduce((a,[k,v])=>{const[x,y]=k.split('-');return a+v*(y?y-x+1:1)},0),rk=(M.pre||[]).map((v,i)=>[v,i]).sort((a,b)=>b[0]-a[0]),ord=n=>n+(['th','st','nd','rd'][n%100>10&&n%100<14?0:n%10]||'th');
  const card=(t,b,c='')=>`<div class="card ${c}"><h3>${t}</h3>${b}</div>`,T1=x=>`<table>${x}</table>`;
  $('set').innerHTML=card('Stacks and players',T1(M.pos.map((p,i)=>`<tr title="${esc(M.names[i])}"><td class="p">${p}</td><td class="num">${big(M.stacks[i])}</td><td class="num m">${(M.stacks[i]/M.bb).toFixed(1)}bb</td></tr>`).join('')))+
    (M.bounties.length?card('Bounty (paid part)',T1(M.pos.map((p,i)=>`<tr><td class="p">${p}</td><td class="num">${usd(M.bounties[i])}</td></tr>`).join(''))):'')+
    card('Payouts','<div class="scroll">'+T1(Object.entries(M.prizes).map(([k,v])=>`<tr><td class="p">${esc(k)}.</td><td class="num">${M.cur||'$'}${big(v)}</td><td class="num m">${(v/sum*100).toFixed(1)}%</td></tr>`).join(''))+'</div>')+
    (rk.length?card('Worth now (rank)',T1(rk.map(([v,i],k)=>`<tr><td>${ord(k+1)}</td><td class="p" style="text-align:left">${M.pos[i]}</td><td class="num">${usd(v)}</td></tr>`).join(''))):'')+
    card('Tournament',T1(row('Players left',all.length)+row('Average',n2(avg)+'bb')+row('Prizes left',(M.cur||'$')+big(sum))+row('Blinds',big(M.sb)+'/'+big(M.bb))+row('Ante',big(M.ante)+' ('+n2(M.ante)+'bb)')),'w2')+
    card('Format',T1(row('Model',G.others?'Multi-table ICM':M.model=='icm'?'ICM':M.model)+row('Max players in a pot',G.max??'–')+row('Ante',M.anteType=='REGULAR'?'everyone':'big blind')+row('Bounty',M.bounties.length?(G.bounty||'yes')+(G.pf?', '+G.pf*100+'% paid':''):'none')+row('Hand groups after the flop',(G.buckets||[]).join(' / ')||'–')+row('Flop bets',G.bet||'–')+row('Raise',G.raise||'–')),'w2');
  if(M.dl){const d=$('dl');d.href=encodeURIComponent(M.dl[0]);d.download=M.dl[0];d.title=M.dl[0];d.textContent='Download sim ('+(M.dl[1]>=1e9?(M.dl[1]/1e9).toFixed(1)+' GB':Math.ceil(M.dl[1]/1e6)+' MB')+')'}else $('dl').remove();
  if(M.files?.length)$('files').innerHTML=M.files.map(f=>`<a ${location.protocol=='file:'?`href="${encodeURI(M.src)}${encodeURIComponent(f[0])}" target="_blank"`:'style="color:inherit"'}>${esc(f[0])}<span class="num">${f[1]>=1e6?(f[1]/1e6).toFixed(1)+' MB':Math.ceil(f[1]/1e3)+' KB'}</span></a>`).join('')+(M.pics||[]).map(p=>`<img src="${p}" alt="" style="width:100%;margin-top:10px;border-radius:6px">`).join('');else $('filebox').remove();
})();
const theme=d=>{document.documentElement.dataset.theme=d?'dark':'light';$('theme').textContent=d?'Light':'Dark';try{localStorage.hrcDark=d?1:''}catch{}};
let dark=false;try{dark=!!localStorage.hrcDark}catch{}theme(dark);$('theme').onclick=()=>theme(dark=!dark);
$('first').hidden=!all;$('first').onclick=()=>go(0);$('mine').onclick=()=>{hand=HI[M.hand]??hand;go(M.start??M.root)};
document.addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;const d=b.dataset;
  if(d.go)go(+d.go,d.c?+d.c:null);else if(d.seat){const[i,c]=seat(+d.seat);if(i!=null)go(i,c)}else if(d.hand){hand=+d.hand;draw()}
  else if(d.mode){mode=d.mode;draw()}else if(d.unit){unit=d.unit;draw()}else if(d.view){view=+d.view;vs=-1;draw()}else if(d.vs){vs=+d.vs;draw()}});
$('grid').addEventListener('mouseover',e=>{const b=e.target.closest('button');if(b)tip(+b.dataset.hand,b)});$('grid').addEventListener('mouseleave',()=>$('tip').hidden=true);
document.addEventListener('mouseover',e=>{const b=e.target.closest('[data-lock]'),t=$('tip');if(!b){if(!e.target.closest('#grid'))t.hidden=true;return}
  t.textContent=whyNot(+b.dataset.lock);t.hidden=false;const q=b.getBoundingClientRect();t.style.left=Math.max(8,Math.min(innerWidth-t.offsetWidth-8,q.left))+'px';t.style.top=(q.bottom+6+t.offsetHeight>innerHeight?q.top-t.offsetHeight-6:q.bottom+6)+'px'});
addEventListener('scroll',()=>$('tip').hidden=true,{passive:true});
addEventListener('keydown',e=>{if(e.key=='ArrowLeft'&&node){const a=path(node);go(a.at(-2),node)}if(e.key=='ArrowRight'&&pick>=0)go(pick)});
const act=c=>{const e=edge(c);return T.eT[e]+'.'+T.eM[e]+'.'+Math.round(T.eA[e])};
document.addEventListener('click',e=>{const a=e.target.closest('a.sw2');if(a)a.hash='p='+[Math.round(scrollY),hand,pick>=0&&T.par[pick]==node?act(pick):'',...path(node).slice(1).map(act)].join('/')});
function arrive(){const m=location.hash.match(/^#p=(.*)$/);if(!m)return false;const[y,h,c,...w]=m[1].split('/');let i=0;for(const x of w){i=kids(i).find(k=>act(k)==x);if(i==null)return false}
  if(!OK[i])return false;if(M.hands[+h])hand=+h;go(i,kids(i).find(k=>act(k)==c));const down=()=>scrollTo(0,+y);down();addEventListener('load',down);return true}
const h0=+location.hash.slice(1);if(!arrive())go(location.hash&&h0>=0&&h0<M.n&&OK[h0]?h0:M.start??M.root);
