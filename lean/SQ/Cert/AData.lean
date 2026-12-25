import SQ.Check.ProbA
import SQ.Check.Data

/-! Data of the certificates for theorem A (untrusted; produced by `scripts/`). -/

namespace SQCert

open SQC

def quadS : String := include_str ".." / ".." / "data" / "quad.txt"
def quad : Quad := parseQuad quadS

/-- `A_main.json`, `α = 1/2` -/
def freeHalf : Array FQ :=
  #[⟨(-70813, 100000), #[(0, (-2474281, 125000), (2209837, 200000))]⟩,
    ⟨(-104537, 1000000), #[]⟩, ⟨(14319, 62500), #[]⟩]
def dataHalf : DataA := ⟨2, 5, 1, 2, 128, 208, 48, freeHalf⟩
def refHalf : String := include_str ".." / ".." / "data" / "A_half_ref.txt"

/-- `A_main.json`, `α = 4/5` -/
def freeFifth : Array FQ :=
  #[⟨(-51621, 125000), #[(0, (-2446741, 200000), (1667957, 250000))]⟩,
    ⟨(-25739, 500000), #[]⟩, ⟨(167127, 1000000), #[]⟩]
def dataFifth : DataA := ⟨2, 5, 4, 5, 128, 208, 48, freeFifth⟩
def refFifth : String := include_str ".." / ".." / "data" / "A_fifth_ref.txt"

def invA : String := include_str ".." / ".." / "data" / "A_main_inv.txt"

end SQCert
