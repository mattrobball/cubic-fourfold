module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.initial_form
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack


theorem coneSpecialization_quotientTest {A B C L : Type}
    [CommRing A] [CommRing B] [CommRing C] [CommRing L]
    (π : A →+* B) (μ : A →+* C) (sur : Function.Surjective π)
    (sm : Function.Surjective μ) (ek : RingHom.ker μ = RingHom.ker π)
    (P : (B →+* L) → Prop) (Q : (C →+* L) → Prop)
    (dot : ∀ (b : B →+* L) (ρ : C →+* L), (∀ z, b (π z) = ρ (μ z)) → (P b ↔ Q ρ)) :
    (∃ b, P b) ↔ ∃ ρ, Q ρ := by
  constructor
  · rintro ⟨b, hb⟩
    let a := μ.liftOfSurjective sm ⟨π, ek.le⟩
    exact ⟨b.comp a, (dot b _ (fun z => congrArg b
      (μ.liftOfSurjective_comp_apply sm ⟨π, ek.le⟩ z).symm)).mp hb⟩
  · rintro ⟨ρ, hρ⟩
    let a := π.liftOfSurjective sur ⟨μ, ek.ge⟩
    exact ⟨ρ.comp a, (dot _ ρ (fun z => congrArg ρ
      (π.liftOfSurjective_comp_apply sur ⟨μ, ek.ge⟩ z))).mpr hρ⟩

/-- On a polynomial frame a map factors through any presentation of the
Rees special fibre precisely when its variable values come from a graded point. -/
theorem coneSpecialization_polynomialPoint {R G σ L : Type} [CommRing R] [CommRing G]
    [CommRing L] (I : Ideal R) (α : σ → R) (ha : ∀ i, α i ∈ I)
    (π : I.extendedReesAlgebra →+* G) (sur : Function.Surjective π)
    (ker : RingHom.ker π = Ideal.span {tInv I})
    (f : MvPolynomial σ (R ⧸ I) →+* G)
    (fc : ∀ a, f (MvPolynomial.C (Ideal.Quotient.mk I a)) = π (algebraMap R _ a))
    (fx : ∀ i z, tInv I * z = algebraMap R _ (α i) → f (MvPolynomial.X i) = π z)
    (y : MvPolynomial σ (R ⧸ I) →+* L) :
    (∃ b : G →+* L, b.comp f = y) ↔
    ∃ ρ : I.AssociatedGraded →+* L,
      (∀ a : R, ρ (algebraMap R _ a) = y (MvPolynomial.C (Ideal.Quotient.mk I a))) ∧
      ∀ i, ρ (Ideal.AssociatedGraded.mk I 1 ⟨α i, (pow_one I).ge (ha i)⟩) = y (MvPolynomial.X i) := by
  let μ := (toAssociatedGraded I).toRingHom
  have ek : RingHom.ker μ = RingHom.ker π := (ker_toAssociatedGraded I).trans ker.symm
  have dot (b : G →+* L) (ρ : I.AssociatedGraded →+* L) (e : ∀ z, b (π z) = ρ (μ z)) :
      b.comp f = y ↔
        (∀ a : R, ρ (algebraMap R _ a) = y (MvPolynomial.C (Ideal.Quotient.mk I a))) ∧
        ∀ i, ρ (Ideal.AssociatedGraded.mk I 1 ⟨α i, (pow_one I).ge (ha i)⟩) = y (MvPolynomial.X i) := by
    have hc (a : R) : b (f (MvPolynomial.C (Ideal.Quotient.mk I a))) = ρ (algebraMap R _ a) := by
      rw [fc, e, show μ (algebraMap R _ a) = _ from (toAssociatedGraded I).commutes a]
    have hx (i : σ) : b (f (MvPolynomial.X i)) =
        ρ (Ideal.AssociatedGraded.mk I 1 ⟨α i, (pow_one I).ge (ha i)⟩) := by
      let z : I.extendedReesAlgebra := ⟨C (α i) * T 1,
        Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simpa using ha i)⟩
      have hz : tInv I * z = algebraMap R _ (α i) := by
        apply Subtype.ext
        rw [Subalgebra.coe_mul, coe_tInv, Subalgebra.coe_algebraMap, ← C_eq_algebraMap]
        change T (-1 : ℤ) * (C (α i) * T 1) = C (α i)
        rw [mul_left_comm, ← T_add, neg_add_cancel, T_zero, mul_one]
      rw [fx i z hz, e]
      exact congrArg ρ (coneSpecialization_initialForm I _ (ha i) z hz)
    constructor
    · intro h
      exact ⟨fun a => (hc a).symm.trans (DFunLike.congr_fun h _),
        fun i => (hx i).symm.trans (DFunLike.congr_fun h _)⟩
    · rintro ⟨c, x⟩
      apply MvPolynomial.ringHom_ext
      · intro r
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        exact (hc a).trans (c a)
      · exact fun i => (hx i).trans (x i)
  exact coneSpecialization_quotientTest (C := I.AssociatedGraded) π μ sur (toAssociatedGraded_surjective I) ek
    (fun b => b.comp f = y) (fun ρ => (∀ a : R, ρ (algebraMap R I.AssociatedGraded a) =
      y (MvPolynomial.C (Ideal.Quotient.mk I a))) ∧ ∀ i, ρ (Ideal.AssociatedGraded.mk I 1
      ⟨α i, (pow_one I).ge (ha i)⟩) = y (MvPolynomial.X i)) dot

end HodgeAtoms.Stack
