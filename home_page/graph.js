// The layout is baked into the SVG. D3 handles pan and zoom locally.
(() => {
  const byId = id => document.getElementById(id);
  const drawing = d3.select('#drawing');
  const zoom = d3.zoom().scaleExtent([0.5, 32]).on('zoom', () => {
    byId('viewport').setAttribute('transform', d3.event.transform);
  });
  drawing.call(zoom);
  byId('zoom-in').onclick = () => drawing.call(zoom.scaleBy, 1.5);
  byId('zoom-out').onclick = () => drawing.call(zoom.scaleBy, 1 / 1.5);
  byId('zoom-fit').onclick = () => drawing.call(zoom.transform, d3.zoomIdentity);
  byId('graph-tools').hidden = false;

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

  // Native dialogs handle Escape, focus management and keyboard navigation.
  const dialog = document.createElement('dialog');
  dialog.id = 'statement-dialog';
  document.body.append(dialog);
  const picker = byId('choose-statement');
  const entries = [];
  for (const node of document.querySelectorAll('#drawing .node')) {
    const panel = byId(node.getAttribute('aria-controls'));
    const content = panel.querySelector('.dep-modal-content');
    const heading = content.querySelector('.thm_thmheading');
    const [kind, number, name] = Array.from(heading.children, el => el.textContent.trim());
    const label = number + ' · ' + name;
    const title = kind + ' ' + label;
    node.setAttribute('aria-label', title);
    node.setAttribute('aria-haspopup', 'dialog');
    node.querySelector('title').textContent = title;
    const close = content.querySelector('.dep-closebtn');
    close.textContent = '×';
    close.setAttribute('aria-label', 'Close statement');
    close.onclick = () => dialog.close();
    content.querySelector('.thm').style.display = 'block';
    const show = () => {
      dialog.setAttribute('aria-label', title);
      dialog.replaceChildren(content);
      dialog.addEventListener('close', () => panel.append(content), { once: true });
      dialog.showModal();
    };
    onSelect(node, show);
    entries.push({ label, number, show });
  }
  // The SVG follows the layout order. The picker follows the printed proof.
  entries.sort((a, b) => a.number.localeCompare(b.number, 'en', { numeric: true }));
  entries.forEach(entry => picker.add(new Option(entry.label, entry.number)));
  picker.onchange = () => {
    const entry = entries[picker.selectedIndex - 1];
    picker.selectedIndex = 0;
    if (entry) entry.show();
  };
})();
