  function stampTime(moment){
    const t=new Date(moment.getTime()-5*3600000);
    const month='Enero Febrero Marzo Abril Mayo Junio Julio Agosto Septiembre Octubre Noviembre Diciembre'.split(' ')[t.getUTCMonth()];
    const h=t.getUTCHours(),pad=n=>String(n).padStart(2,'0');
    return 'Fecha: '+t.getUTCDate()+' de '+month+' de '+t.getUTCFullYear()+'   Hora: '+pad(h%12||12)+
      t.toISOString().slice(13,19)+(h<12?' a.m':' p.m');
  }
  function serverPhotoMoment(form){
    return new Date(Number(form.dataset.serverEpoch)+performance.now()-Number(form.dataset.serverPerf));
  }
  function selectedPhotoMoment(form, captured){
    if(form.dataset.timestampEditable!=='1')return captured;
    const f=form.elements;
    if(!f.fecha.value || !f.hora.value || !f.fecha.validity.valid || !f.hora.validity.valid)return captured;
    const chosen=new Date(f.fecha.value+'T'+f.hora.value+'-05:00');
    return Number.isFinite(chosen.getTime())?chosen:captured;
  }

const assert=require('node:assert/strict');
const captured=new Date('2026-12-31T14:17:43Z');
const form={dataset:{timestampEditable:'1'},elements:{fecha:{value:'2026-12-30',validity:{valid:true}},hora:{value:'14:00',validity:{valid:true}}}};
assert.equal(stampTime(selectedPhotoMoment(form,captured)),'Fecha: 30 de Diciembre de 2026   Hora: 02:00:00 p.m');
form.elements.hora.value='23:59:59';
assert.equal(stampTime(selectedPhotoMoment(form,captured)),'Fecha: 30 de Diciembre de 2026   Hora: 11:59:59 p.m');
form.dataset.timestampEditable='0';
assert.equal(stampTime(selectedPhotoMoment(form,captured)),'Fecha: 31 de Diciembre de 2026   Hora: 09:17:43 a.m');
console.log('OK: photo stamp uses admin values or server capture');