module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

public noncomputable section

namespace HodgeAtoms

universe u

/-- A local ring homomorphism induces a compatible homomorphism between separable
closures of the residue fields: a separable closure of the source residue field, being a
separable algebraic extension, embeds over the base into any separably closed extension,
in particular into the separable closure of the target residue field along the induced
residue-field map. -/
@[blueprint "separableClosure_residueField_map"]
theorem separableClosureResidueFieldMap_exists {A B : Type u} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (ψ : A →+* B) [IsLocalHom ψ] :
    ∃ φr : SeparableClosure (IsLocalRing.ResidueField A) →+*
        SeparableClosure (IsLocalRing.ResidueField B),
      φr.comp (algebraMap A (SeparableClosure (IsLocalRing.ResidueField A))) =
        (algebraMap B (SeparableClosure (IsLocalRing.ResidueField B))).comp ψ := by
  classical
  letI : Algebra (IsLocalRing.ResidueField A)
      (SeparableClosure (IsLocalRing.ResidueField B)) :=
    ((algebraMap (IsLocalRing.ResidueField B)
      (SeparableClosure (IsLocalRing.ResidueField B))).comp
        (IsLocalRing.ResidueField.map ψ)).toAlgebra
  haveI : Algebra.IsSeparable (IsLocalRing.ResidueField A)
      (SeparableClosure (IsLocalRing.ResidueField A)) :=
    separableClosure.isSeparable (IsLocalRing.ResidueField A)
      (AlgebraicClosure (IsLocalRing.ResidueField A))
  haveI : IsSepClosed (SeparableClosure (IsLocalRing.ResidueField B)) :=
    IsSepClosure.sep_closed (IsLocalRing.ResidueField B)
  refine ⟨(IsSepClosed.lift :
    SeparableClosure (IsLocalRing.ResidueField A) →ₐ[IsLocalRing.ResidueField A]
      SeparableClosure (IsLocalRing.ResidueField B)).toRingHom, ?_⟩
  ext a
  have eA : algebraMap A (SeparableClosure (IsLocalRing.ResidueField A)) a =
      algebraMap (IsLocalRing.ResidueField A)
        (SeparableClosure (IsLocalRing.ResidueField A)) (IsLocalRing.residue A a) :=
    RingHom.congr_arg _ rfl
  have eB : algebraMap B (SeparableClosure (IsLocalRing.ResidueField B)) (ψ a) =
      algebraMap (IsLocalRing.ResidueField B)
        (SeparableClosure (IsLocalRing.ResidueField B)) (IsLocalRing.residue B (ψ a)) :=
    RingHom.congr_arg _ rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [eA, eB, ← IsLocalRing.ResidueField.map_residue, AlgHom.commutes,
    RingHom.algebraMap_toAlgebra]
  rfl

end HodgeAtoms
