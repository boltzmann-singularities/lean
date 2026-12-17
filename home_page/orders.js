// The input grid uses integer hundredths. Computing the ceiling before
// converting to decimals avoids sending a logarithmic endpoint to the
// neighbouring power case through floating-point round-off.
(() => {
  const get = id => document.getElementById(id);
  const examples = {
    hard:    ['C', 600,  100,  0, 'HardSpheres.focusing'],
    first:   ['N', 525,  100, 75, 'first_derivative_example'],
    maxwell: ['N', 525,    0, 75, 'maxwell_example'],
    log:     ['N', 600,  100,  0, 'double_log_example'],
    seventh: ['C', 600, -250,  0, 'seventh_order_example']
  };
  const inputs = ['p', 'g', 's'];
  function decimal(ticks) {
    return String(ticks / 100).replace('-', '−');
  }
  function render() {
    const noncutoff = get('angular').value === 'N';
    get('s').disabled = !noncutoff;
    if (!noncutoff) get('s').value = 0;
    for (const id of inputs) {
      const value = decimal(get(id).valueAsNumber);
      get(id + 'Out').value = value;
      get(id).setAttribute('aria-valuetext', value);
    }
    const [p, g, s] = inputs.map(id => get(id).valueAsNumber);
    const gap = p - 300 - g - 2 * s;
    const k = Math.ceil(gap / 100);
    const alpha = 100 * k - gap;
    const nu = noncutoff && s === 0 ? 1 : 0;
    get('order').textContent = 'DERIVATIVE OF ORDER ' + (k + 1);
    get('exponents').textContent = 'k = ' + k + '  ·  α = ' + decimal(alpha) + '  ·  ν = ' + nu;
    const rate = get('rate');
    rate.replaceChildren();
    const italic = text => Object.assign(document.createElement('i'), {textContent: text});
    const power = text => Object.assign(document.createElement('sup'), {textContent: text});
    if (alpha > 0) rate.append(italic('u'), power('−' + decimal(alpha)));
    if (nu || !alpha) {
      if (alpha > 0) rate.append(' ');
      rate.append('log');
      if (nu && !alpha) rate.append(power('2'));
      rate.append('(1/', italic('u'), ')');
    }
    const selected = examples[get('preset').value];
    const link = get('example');
    link.href = 'docs/find/index.html#doc/Boltzmann.' +
      (selected ? selected[4] : 'focusingTheorem_holds');
    link.textContent = selected ? 'See this example in Lean' : 'See the general theorem in Lean';
  }
  function selectExample() {
    const preset = examples[get('preset').value];
    if (preset) {
      get('angular').value = preset[0];
      inputs.forEach((id, i) => { get(id).value = preset[i + 1]; });
    }
    render();
  }
  get('preset').addEventListener('change', selectExample);
  for (const id of [...inputs, 'angular']) {
    get(id).addEventListener('input', () => {
      get('preset').value = 'custom';
      render();
    });
  }
  selectExample();
  get('parameters').hidden = false;
})();
