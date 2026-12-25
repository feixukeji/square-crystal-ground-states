import SQ.B.Certificate
import SQ.A.Certificate

/-!
# Main results, given numerical certificates

The parameter ranges of the theorems are determined by the certificates which are supplied.
Certificates are constructed in `SQ/A/Unconditional.lean` and `SQ/B/Unconditional.lean`, which
turn the two statements `MainStatementA` and `MainStatementB` into theorems without premises.
-/

open Set

namespace SQ

/-- Theorem B, with equal and unequal numbers, on every range of layer distances covered by
certificates. -/
theorem theoremB_on_range {a b : ℝ} (h : ∀ d ∈ Icc a b, Nonempty (CertificateB d)) :
    ∀ d ∈ Icc a b, TheoremB d ∧ ∃ μ, TheoremBUnequal d μ := by
  intro d hd
  obtain ⟨c⟩ := h d hd
  obtain ⟨_, -, hu⟩ := theoremBUnequal_of_certificate c
  exact ⟨theoremB_of_certificate c, _, hu⟩

/-- Theorem A, with equal and unequal masses, between two couplings carrying certificates. -/
theorem theoremA_on_range {α₀ α₁ : ℝ} (h₀ : Nonempty (CertificateA α₀))
    (h₁ : Nonempty (CertificateA α₁)) :
    ∀ α ∈ Icc α₀ α₁, TheoremA α ∧ ∃ κ, TheoremAUnequal α κ := by
  intro α hα
  obtain ⟨c₀⟩ := h₀
  obtain ⟨c₁⟩ := h₁
  exact ⟨theoremA_of_certificate c₀ c₁ hα, theoremAUnequal_of_certificate c₀ c₁ hα⟩

/-! ### The main statements -/

/-- Theorem B for `d ∈ [0.37, 0.495]`, including unequal numbers of points. -/
def MainStatementB : Prop :=
  ∀ d ∈ Icc (37 / 100 : ℝ) (99 / 200), TheoremB d ∧ ∃ μ, TheoremBUnequal d μ

/-- Theorem A for `α ∈ [0.495, 0.846]`, including unequal masses. -/
def MainStatementA : Prop :=
  ∀ α ∈ Icc (495 / 1000 : ℝ) (846 / 1000), TheoremA α ∧ ∃ κ, TheoremAUnequal α κ

theorem mainStatementB_of_certificates
    (h : ∀ d ∈ Icc (37 / 100 : ℝ) (99 / 200), Nonempty (CertificateB d)) : MainStatementB :=
  theoremB_on_range h

theorem mainStatementA_of_certificates (h₀ : Nonempty (CertificateA (495 / 1000)))
    (h₁ : Nonempty (CertificateA (846 / 1000))) : MainStatementA :=
  theoremA_on_range h₀ h₁

end SQ
