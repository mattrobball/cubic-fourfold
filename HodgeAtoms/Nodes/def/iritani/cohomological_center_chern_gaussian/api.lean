module
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import all HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
public section
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- The cohomological center Chern-Gaussian series equals its defining
construction: the center Gaussian Chern evaluation on the square-zero
extension of the center of the Laurent polynomial cohomology ring by that
ring, at the lifted generic loop unit and lifted Chern classes, of the input
lifted by the module inclusion, followed by the module projection. The
complex and rational algebra structures on the extension are induced through
the first-component inclusion composed with the complex structure on the
center, and the left and right module structures are those induced by the
inclusion of the center. -/
theorem cohomologicalCenterChernGaussian_def (F : Type) [TopologicalSpace F]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1))
    (ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (f : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) :
    cohomologicalCenterChernGaussian F r hr j ch f = (by
  let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let R : Type := ↥(Subalgebra.center ℂ A)
  let scalar : R →+* A := (Subalgebra.center ℂ A).val.toRingHom
  letI left : Module R A := Module.compHom A scalar
  letI right : Module Rᵐᵒᵖ A :=
    Module.compHom A (scalar.comp (RingEquiv.toOpposite R).symm.toRingHom)
  letI symmetric : @IsCentralScalar R A left.toSMul right.toSMul := ⟨fun _ _ => rfl⟩
  let u : Aˣ := LaurentPolynomial.genericUnit (OrdinaryCohomologyRing F ℂ)
  let z : Rˣ :=
    ⟨⟨(u : A), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_val]
        exact (LaurentPolynomial.commute_T 1 b).eq.symm⟩,
     ⟨(↑u⁻¹ : A), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_inv]
        exact (LaurentPolynomial.commute_T (-1) b).eq.symm⟩,
     Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
  let E := TrivSqZeroExt R A
  letI commRingE : CommRing E := @TrivSqZeroExt.commRing R A _ _ left right symmetric
  let incl : R →+* E := @TrivSqZeroExt.inlHom R A _ _ left right
  letI algR : Algebra ℂ R := @Subalgebra.algebra ℂ A _ _ _ (Subalgebra.center ℂ A)
  letI algC : @Algebra ℂ E _ commRingE.toSemiring :=
    @RingHom.toAlgebra ℂ E _ commRingE.toCommSemiring
      (@RingHom.comp ℂ R E _ _ commRingE.toNonAssocSemiring incl
        (@algebraMap ℂ R _ _ algR))
  letI algQ : @Algebra ℚ E _ commRingE.toSemiring :=
    @RingHom.toAlgebra ℚ E _ commRingE.toCommSemiring
      (@RingHom.comp ℚ ℂ E _ _ commRingE.toNonAssocSemiring
        (@algebraMap ℂ E _ commRingE.toSemiring algC) (@algebraMap ℚ ℂ _ _ _))
  letI tower : @IsScalarTower ℚ ℂ E _
      (@Algebra.toSMul ℂ E _ commRingE.toSemiring algC)
      (@Algebra.toSMul ℚ E _ commRingE.toSemiring algQ) :=
    @IsScalarTower.of_algebraMap_eq' ℚ ℂ E _ _ commRingE.toSemiring _ algC algQ rfl
  letI moduleRE : @Module R E _ commRingE.toAddCommMonoid :=
    @TrivSqZeroExt.module R R A _ _ _ _ left
  let inrTerm := @TrivSqZeroExt.inrHom R A _ _ left
  let funLikeInr := @LinearMap.instFunLike R R A E _ _ _ commRingE.toAddCommMonoid
    left moduleRE (@RingHom.id R _)
  let zeroHomInr : @ZeroHomClass _ A E _ commRingE.toZero funLikeInr :=
    @ZeroHomClass.mk _ A E _ commRingE.toZero funLikeInr (fun g => g.map_zero)
  let sndTerm := @TrivSqZeroExt.sndHom R A _ _ left
  let funLikeSnd := @LinearMap.instFunLike R R E A _ _ commRingE.toAddCommMonoid _
    moduleRE left (@RingHom.id R _)
  let zeroHomSnd : @ZeroHomClass _ E A commRingE.toZero _ funLikeSnd :=
    @ZeroHomClass.mk _ E A commRingE.toZero _ funLikeSnd (fun g => g.map_zero)
  let gauss := @centerGaussianChernEvaluation E commRingE algC algQ tower r hr j
    (@Units.map R E _ commRingE.toMonoid
      (@RingHom.toMonoidHom R E _ commRingE.toNonAssocSemiring incl) z) (incl ∘ ch)
    (@HahnSeries.map ℤ A E _ _ commRingE.toZero f
      _ funLikeInr zeroHomInr inrTerm)
  exact @HahnSeries.map ℤ E A _ commRingE.toZero _ gauss
    _ funLikeSnd zeroHomSnd sndTerm) := by
  rfl
end HodgeAtoms
