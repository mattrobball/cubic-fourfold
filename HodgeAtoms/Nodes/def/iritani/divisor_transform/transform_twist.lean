module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.exponential_operator_basic
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_u_flow
import HodgeAtoms.Nodes.«def».iritani.divisor_transform.divisor_r_scalar_u

public noncomputable section

open scoped Classical BigOperators
open HahnSeries
namespace HodgeAtoms

variable {H : Type*} [CommRing H] [Algebra ℚ H]

local notation "R0" => LaurentPolynomial H
local notation "LSer" => LaurentSeries (LaurentPolynomial H)

/-- The twist identity `F_e(Del_e * g) = R_e(Del_0 * g)`. -/
theorem transform_twist (e : R0) (g : LSer) :
    divisorTransform e (scalarDelSeries e * g) =
      divisorR e (scalarDelSeries 0 * g) := by
  let G : LSer → LSer := fun g => divisorR e (scalarUSeries e * g)
  have hhadd : ∀ g h, G (g + h) = G g + G h := by
    intro g h
    dsimp [G]
    rw [mul_add, divisorR_add]
  have hright : ∀ (c : R0) (g : LSer),
      G (g * HahnSeries.single 0 c) = G g * HahnSeries.single 0 c := by
    intro c g
    dsimp [G]
    have h1 : scalarUSeries e * (g * HahnSeries.single 0 c) =
        c • (scalarUSeries e * g) := by
      calc
        scalarUSeries e * (g * HahnSeries.single 0 c)
          = scalarUSeries e * (HahnSeries.single 0 c * g) := by
              rw [mul_comm g (HahnSeries.single 0 c)]
        _ = (scalarUSeries e * HahnSeries.single 0 c) * g := by rw [← mul_assoc]
        _ = (HahnSeries.single 0 c * scalarUSeries e) * g := by
              rw [mul_comm (scalarUSeries e) (HahnSeries.single 0 c)]
        _ = HahnSeries.single 0 c * (scalarUSeries e * g) := by rw [mul_assoc]
        _ = c • (scalarUSeries e * g) := by
              rw [HahnSeries.single_zero_mul_eq_smul]
    have h2 : divisorR e (scalarUSeries e * g) * HahnSeries.single 0 c =
        c • divisorR e (scalarUSeries e * g) := by
      rw [mul_comm, HahnSeries.single_zero_mul_eq_smul]
    rw [h1, divisorR_smul, h2]
  have hneg : ∀ f : LSer, divisorR e (-f) = -divisorR e f := by
    intro f
    have h := divisorR_smul e (-1) f
    have h1 : (-1 : R0) • f = -f := neg_one_smul R0 f
    have h2 : (-1 : R0) • divisorR e f = -divisorR e f :=
      neg_one_smul R0 (divisorR e f)
    rw [h1, h2] at h
    exact h
  have hsub : ∀ f g : LSer,
      divisorR e (f - g) = divisorR e f - divisorR e g := by
    intro f g
    rw [sub_eq_add_neg, divisorR_add, hneg, sub_eq_add_neg]
  have hcont : ∀ (i : ℤ) (g h : LSer),
      (∀ j ≤ i, g.coeff j = h.coeff j) →
        (G g).coeff i = (G h).coeff i := by
    intro i g h hgh
    dsimp [G]
    have hdiff_coeff : ∀ s, s ≤ i →
        (scalarUSeries e * (g - h)).coeff s = 0 := by
      apply mul_scalarUSeries_coeff_eq_zero_of_forall_le e (g - h) i
      intro j hj
      rw [HahnSeries.coeff_sub, hgh j hj, sub_self]
    have hzero := divisorR_coeff_eq_zero_of_forall_le e
      (scalarUSeries e * (g - h)) i hdiff_coeff
    have hsub_eq : scalarUSeries e * (g - h) =
        scalarUSeries e * g - scalarUSeries e * h := by ring
    have hdiff := hsub (scalarUSeries e * g) (scalarUSeries e * h)
    rw [← hsub_eq] at hdiff
    have hcoef := congrArg (fun f : LSer => f.coeff i) hdiff
    rw [hzero] at hcoef
    simp only [HahnSeries.coeff_sub] at hcoef
    exact sub_eq_zero.mp hcoef.symm
  have hone : G 1 = 1 := by
    dsimp [G]
    rw [mul_one, divisorR_scalarUSeries_eq_one]
  have hmulL_single : ∀ f : LSer,
      HahnSeries.single (-1 : ℤ) (1 : R0) * f = mulL f := by
    intro f
    apply HahnSeries.ext
    funext p
    rw [HahnSeries.coeff_single_mul, mulL_coeff]
    have hsub : p - (-1 : ℤ) = p + 1 := by ring
    rw [hsub]
    simp
  have hL : ∀ g, G (HahnSeries.single (-1 : ℤ) (1 : R0) * g) =
      divisorOperator e (G g) := by
    intro g
    dsimp [G]
    rw [show scalarUSeries e *
          (HahnSeries.single (-1 : ℤ) (1 : R0) * g) =
        HahnSeries.single (-1 : ℤ) (1 : R0) *
          (scalarUSeries e * g) by ring]
    rw [hmulL_single, divisorR_mulL_eq_divisorOperator]
  have hG : G = divisorTransform e :=
    divisorTransform_unique e G hhadd hright hcont hone hL
  have hval := congrFun hG (scalarDelSeries e * g)
  rw [← hval]
  dsimp [G]
  congr 1
  calc
    scalarUSeries e * (scalarDelSeries e * g)
      = (scalarUSeries e * scalarDelSeries e) * g := by ring
    _ = scalarDelSeries 0 * g := by rw [scalarUSeries_mul_scalarDelSeries]

end HodgeAtoms
