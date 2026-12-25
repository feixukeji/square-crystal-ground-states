import SQ.Check.Model

/-! Parsing of the quadrature data. -/

namespace SQC

def parseQuad (s : String) : Quad :=
  let a := parseInts s
  ⟨a.extract 0 40, a.extract 40 80⟩

end SQC
