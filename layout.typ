#let ink = rgb("#29252A")
#let accent = rgb("#892C45")
#let sans = "Manrope"
#let layout(title, lang, body) = {
  set document(title: title)
  set page(paper: "a4", margin: (x: 22mm, top: 21mm, bottom: 21mm))
  set text(font: "Lora", lang: lang, size: 11.65pt, fill: ink)
  set par(leading: 0.68em, spacing: 1.05em, justify: true)
  show math.equation: set text(size: 1.07em)
  show heading: it => block(above: 13pt, below: 7pt, text(font: sans, size: 14pt, fill: accent, weight: 700, it.body))
  show link: set text(fill: accent)
  show raw: set text(font: "Liberation Mono",size: 0.85em)
  block(below: 13pt, text(font: sans, weight: 700, size: 20pt, hyphenate: false, tracking: -0.02em, title))
  body
}
#let boxeq(body) = block(width: 100%, fill: rgb("#FAEFF0"), inset: (x: 10pt, y: 8pt), stroke: (left: 2pt+accent), align(center,body))
#let refs = [
  #set text(size: 10pt)
  #link("https://oeis.org/A001523")[OEIS A001523] · Chaz Reid, FORMULA, 26 Nov 2026 (rev. 142). \
  #link("https://oeis.org/A342528")[OEIS A342528] · Gus Wiseman, 24 Mar 2021. A. Howroyd, FORMULA, 16 Jan 2025. \
  #link("https://sequencedb.net/index.html?p=7&s=%21linear")[Sequence Machine] · A001523, $a(n) = a(n-1) + "A342528"(n-1)$.
]
