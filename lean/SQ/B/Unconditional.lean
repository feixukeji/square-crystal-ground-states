import SQ.B.CertB0
import SQ.B.CertB1
import SQ.B.CertB2a
import SQ.B.CertB2b
import SQ.B.CertB3a
import SQ.B.CertB3b
import SQ.B.CertB4
import SQ.B.CertB5
import SQ.B.CertE0
import SQ.B.CertE1a
import SQ.B.CertE1c
import SQ.B.CertE1y
import SQ.Main

/-!
# Theorem B without premises

Numerical certificates for twelve intervals of layer distances cover `d ∈ [0.37, 0.495]`.
-/

open Set SQCert

namespace SQ

theorem certificateB_range : ∀ d ∈ Icc (37 / 100 : ℝ) (99 / 200 : ℝ), Nonempty (CertificateB d) := by
  intro d hd
  obtain ⟨h1, h2⟩ := hd
  rcases le_total d (151 / 400 : ℝ) with h0 | h0
  · exact certificateB_B0 d ⟨by norm_num [dataB0]; linarith, by norm_num [dataB0]; linarith⟩
  rcases le_total d (77 / 200 : ℝ) with h1 | h1
  · exact certificateB_B1 d ⟨by norm_num [dataB1]; linarith, by norm_num [dataB1]; linarith⟩
  rcases le_total d (157 / 400 : ℝ) with h2 | h2
  · exact certificateB_B2a d ⟨by norm_num [dataB2a]; linarith, by norm_num [dataB2a]; linarith⟩
  rcases le_total d (2 / 5 : ℝ) with h3 | h3
  · exact certificateB_B2b d ⟨by norm_num [dataB2b]; linarith, by norm_num [dataB2b]; linarith⟩
  rcases le_total d (41 / 100 : ℝ) with h4 | h4
  · exact certificateB_B3a d ⟨by norm_num [dataB3a]; linarith, by norm_num [dataB3a]; linarith⟩
  rcases le_total d (21 / 50 : ℝ) with h5 | h5
  · exact certificateB_B3b d ⟨by norm_num [dataB3b]; linarith, by norm_num [dataB3b]; linarith⟩
  rcases le_total d (91 / 200 : ℝ) with h6 | h6
  · exact certificateB_B4 d ⟨by norm_num [dataB4]; linarith, by norm_num [dataB4]; linarith⟩
  rcases le_total d (97 / 200 : ℝ) with h7 | h7
  · exact certificateB_B5 d ⟨by norm_num [dataB5]; linarith, by norm_num [dataB5]; linarith⟩
  rcases le_total d (49 / 100 : ℝ) with h8 | h8
  · exact certificateB_E0 d ⟨by norm_num [dataE0]; linarith, by norm_num [dataE0]; linarith⟩
  rcases le_total d (393 / 800 : ℝ) with h9 | h9
  · exact certificateB_E1a d ⟨by norm_num [dataE1a]; linarith, by norm_num [dataE1a]; linarith⟩
  rcases le_total d (197 / 400 : ℝ) with h10 | h10
  · exact certificateB_E1c d ⟨by norm_num [dataE1c]; linarith, by norm_num [dataE1c]; linarith⟩
  exact certificateB_E1y d ⟨by norm_num [dataE1y]; linarith, by norm_num [dataE1y]; linarith⟩

/-- **Theorem B for `d ∈ [0.37, 0.495]`**, including unequal numbers of points. -/
theorem mainStatementB : MainStatementB :=
  mainStatementB_of_certificates certificateB_range

end SQ
