// Graphviz supplies the layout. D3 handles pan and zoom within the SVG.
(() => {
  const byId = id => document.getElementById(id);
  const drawing = d3.select('#drawing');
  const zoom = d3.zoom().scaleExtent([0.5, 32]).on('zoom', () => {
    byId('viewport').setAttribute('transform', d3.event.transform);
  });
  drawing.call(zoom);
  byId('zoom-in').onclick = () => drawing.call(zoom.scaleBy, 1.5);
  byId('zoom-out').onclick = () => drawing.call(zoom.scaleBy, 1 / 1.5);

  function onSelect(element, select) {
    element.onclick = select;
    element.onkeydown = event => {
      if (event.key === 'Enter' || event.key === ' ') {
        event.preventDefault();
        select();
      }
    };
  }

  const legend = byId('legend_title');
  const key = legend.nextElementSibling;
  legend.tabIndex = 0;
  legend.setAttribute('role', 'button');
  legend.setAttribute('aria-expanded', 'false');
  onSelect(legend, () => {
    const open = key.style.display !== 'block';
    key.style.display = open ? 'block' : 'none';
    legend.setAttribute('aria-expanded', String(open));
  });

  const picker = byId('graph-focus');
  const read = byId('read-node');
  const nodes = new Map();
  const edges = [...document.querySelectorAll('#drawing .edge')];
  const dialog = document.createElement('dialog');
  dialog.id = 'statement-dialog';
  document.body.append(dialog);
  for (const node of document.querySelectorAll('#drawing .node')) {
    const id = node.querySelector('title').textContent;
    const panel = byId(node.getAttribute('aria-controls'));
    const content = panel.querySelector('.dep-modal-content');
    const heading = content.querySelector('.thm_thmheading');
    const number = heading.querySelector('[class$="_thmlabel"]').textContent.trim();
    const name = heading.querySelector('[class$="_thmtitle"]').textContent.trim();
    const title = number + ' · ' + name.replace(/\s+/g, ' ');
    node.setAttribute('aria-label', title);
    node.setAttribute('aria-haspopup', 'dialog');
    node.querySelector('title').textContent = title;
    const close = content.querySelector('.dep-closebtn');
    close.textContent = '×';
    close.setAttribute('aria-label', 'Close statement');
    close.onclick = () => dialog.close();
    content.querySelector('.thm').style.display = 'block';
    nodes.set(id, {id, node, panel, content, number, title, close, inputs: [], outputs: []});
    onSelect(node, () => show(id));
  }

  const order = (a, b) => a.number.localeCompare(b.number, 'en', {numeric: true});
  const chapters = new Map();
  for (const {id, number, title} of [...nodes.values()].sort(order)) {
    const chapter = number.split('.')[0];
    if (!chapters.has(chapter)) {
      const group = document.createElement('optgroup');
      group.label = 'Chapter ' + chapter;
      chapters.set(chapter, group);
      picker.append(group);
    }
    chapters.get(chapter).append(new Option(title, id));
  }
  for (const edge of edges) {
    const from = nodes.get(edge.dataset.source);
    const to = nodes.get(edge.dataset.target);
    from.outputs.push(to);
    to.inputs.push(from);
  }

  // Focus a readable region of the graph while keeping the original
  // Graphviz coordinate transform intact, even on a narrow screen.
  function locate(id) {
    const selected = nodes.get(id);
    picker.value = selected ? id : '';
    read.disabled = !selected;
    for (const item of nodes.values()) {
      item.node.classList.toggle('current', item === selected);
    }
    for (const edge of edges) {
      edge.classList.toggle('incident', edge.dataset.source === id || edge.dataset.target === id);
    }
    let transform = d3.zoomIdentity;
    if (selected) {
      const svg = drawing.node();
      const box = svg.viewBox.baseVal;
      const shape = selected.node.getBBox();
      const point = svg.createSVGPoint();
      point.x = shape.x + shape.width / 2;
      point.y = shape.y + shape.height / 2;
      const centre = point.matrixTransform(selected.node.parentNode.transform.baseVal.consolidate().matrix);
      const scale = Math.min(32, Math.max(0.5, 1.15 / svg.getScreenCTM().a));
      transform = transform.translate(box.width / 2, box.height / 2)
        .scale(scale).translate(-centre.x, -centre.y);
    }
    drawing.call(zoom.transform, transform);
  }

  function addLinks(container, caption, neighbours) {
    if (!neighbours.length) return;
    const heading = document.createElement('h3');
    heading.textContent = caption;
    container.append(heading);
    for (const related of neighbours.sort(order)) {
      const button = document.createElement('button');
      button.type = 'button';
      button.textContent = related.title;
      button.onclick = () => show(related.id);
      container.append(button);
    }
  }

  let current;
  function restore() {
    if (current) current.panel.append(current.content);
    current = undefined;
  }
  function show(id) {
    restore();
    current = nodes.get(id);
    const related = document.createElement('nav');
    related.className = 'graph-neighbours';
    related.setAttribute('aria-label', 'Direct links in the proof graph');
    addLinks(related, 'Depends on', current.inputs);
    addLinks(related, 'Used by', current.outputs);
    dialog.setAttribute('aria-label', current.title);
    dialog.replaceChildren(current.content, related);
    locate(id);
    if (!dialog.open) dialog.showModal();
    dialog.scrollTop = 0;
    current.close.focus({preventScroll: true});
  }

  dialog.addEventListener('close', restore);
  picker.onchange = () => locate(picker.value);
  read.onclick = () => show(picker.value);
  byId('zoom-fit').onclick = () => locate('');
  byId('graph-tools').hidden = false;
  const requested = new URLSearchParams(location.search).get('focus');
  if (nodes.has(requested)) locate(requested);
})();
