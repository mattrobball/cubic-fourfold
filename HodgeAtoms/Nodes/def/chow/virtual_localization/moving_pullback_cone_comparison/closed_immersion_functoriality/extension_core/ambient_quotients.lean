module
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- On an affine ambient chart, simultaneous equations of nested closed immersions
give compatible quotient coordinates and the sum presentation of the larger ideal. -/
theorem coneSpecialization_ambientQuotients {P U Z : Scheme.{0}} [IsAffine P]
    (i : U ⟶ P) (j : Z ⟶ U) [AlgebraicGeometry.IsClosedImmersion i]
    [AlgebraicGeometry.IsClosedImmersion (j ≫ i)] {σ δ : Type}
    (α : σ → Γ(P, ⊤)) (t : σ ⊕ δ → Γ(P, ⊤))
    (left : ∀ x, t (.inl x) = α x)
    (hi : i.ker.ideal ⟨⊤, isAffineOpen_top P⟩ = Ideal.span (Set.range α))
    (hj : (j ≫ i).ker.ideal ⟨⊤, isAffineOpen_top P⟩ = Ideal.span (Set.range t)) :
    let I := RingHom.ker i.appTop.hom
    let J := RingHom.ker (j ≫ i).appTop.hom
    let β := fun x => t (.inr x)
    I ≤ J ∧ I = Ideal.span (Set.range α) ∧ J = I ⊔ Ideal.span (Set.range β) ∧
    J = Ideal.span (Set.range (Sum.elim α β)) ∧ t = Sum.elim α β ∧
    ∃ (e₀ : Γ(P, ⊤) ⧸ I ≃+* Γ(U, ⊤)) (e₁ : Γ(P, ⊤) ⧸ J ≃+* Γ(Z, ⊤)),
      (∀ x, e₀ (Ideal.Quotient.mk I x) = i.appTop x) ∧
      (∀ x, e₁ (Ideal.Quotient.mk J x) = (j ≫ i).appTop x) ∧
      (∀ x, j.appTop (e₀ (Ideal.Quotient.mk I x)) = e₁ (Ideal.Quotient.mk J x)) := by
  intro I J β
  have et : t = Sum.elim α β := funext fun x => by cases x with
    | inl x => exact left x
    | inr x => rfl
  rw [← i.ker_appTop_eq_ideal_ker] at hi
  rw [← (j ≫ i).ker_appTop_eq_ideal_ker, et] at hj
  have union : Set.range (Sum.elim α β) = Set.range α ∪ Set.range β := by
    ext x
    constructor
    · rintro ⟨a|b,rfl⟩
      · exact .inl ⟨a,rfl⟩
      · exact .inr ⟨b,rfl⟩
    · rintro (⟨a,rfl⟩|⟨b,rfl⟩)
      · exact ⟨.inl a,rfl⟩
      · exact ⟨.inr b,rfl⟩
  have sup : J = I ⊔ Ideal.span (Set.range β) := by
    change RingHom.ker _ = RingHom.ker _ ⊔ _
    rw [hj, union, Ideal.span_union, hi]
  refine ⟨le_sup_left.trans_eq sup.symm,hi,sup,hj,et,
    RingHom.quotientKerEquivOfSurjective (i.app_surjective ⊤ (isAffineOpen_top P)),
    RingHom.quotientKerEquivOfSurjective ((j ≫ i).app_surjective ⊤ (isAffineOpen_top P)),
    fun _ => rfl,fun _ => rfl,?_⟩
  intro x
  change j.appTop (i.appTop x) = (j ≫ i).appTop x
  rw [Scheme.Hom.comp_appTop]
  rfl
end HodgeAtoms.Stack
