module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# Restriction of scalars along an isomorphism of sheaves of rings is an equivalence
-/

@[expose] public noncomputable section

open CategoryTheory

universe v u' v' u

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C} {R R' : Sheaf J RingCat.{u}} (e : R ≅ R')

noncomputable def ringEquivAt {P P' : Cᵒᵖ ⥤ RingCat.{u}} (e : P ≅ P') (V : Cᵒᵖ) :
    P.obj V ≃+* P'.obj V :=
  (e.app V).ringCatIsoToRingEquiv

/-- The equivalence induced by restriction of scalars along an isomorphism of sheaves of rings. -/
@[blueprint "def.stack_layer.users.relative_duality.child2.sheaf_equivalence"]
def sheafRestrictEquiv (e : R ≅ R') : SheafOfModules.{v} R' ≌ SheafOfModules.{v} R where
  functor := SheafOfModules.restrictScalars.{v} e.hom
  inverse := SheafOfModules.restrictScalars.{v} e.inv
  unitIso := NatIso.ofComponents (fun M' =>
    (SheafOfModules.fullyFaithfulForget R').preimageIso
      (PresheafOfModules.isoMk (fun V =>
        ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv (ringEquivAt ((sheafToPresheaf J RingCat).mapIso e) V)).unitIso.app (M'.val.obj V))
      ) (by cat_disch))
  ) (by cat_disch)
  counitIso := NatIso.ofComponents (fun M =>
    (SheafOfModules.fullyFaithfulForget R).preimageIso
      (PresheafOfModules.isoMk (fun V =>
        (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (ringEquivAt ((sheafToPresheaf J RingCat).mapIso e) V)).counitIso.app (M.val.obj V)
      ) (by cat_disch))
  ) (by cat_disch)

/-- Restriction of scalars along an isomorphism of sheaves of rings is an equivalence, hence preserves finite limits and colimits. -/
@[blueprint "def.stack_layer.users.relative_duality.child2.sheaf_equivalence_preserves"]
theorem sheafRestrictEquivalence (e : R ≅ R') :
    (∃ (e' : SheafOfModules.{v} R' ≌ SheafOfModules.{v} R), e'.functor = SheafOfModules.restrictScalars.{v} e.hom) ∧
      Limits.PreservesFiniteLimits (SheafOfModules.restrictScalars.{v} e.hom) ∧
      Limits.PreservesFiniteColimits (SheafOfModules.restrictScalars.{v} e.hom) := by
  let eqv := sheafRestrictEquiv e
  haveI : eqv.functor.IsEquivalence := eqv.isEquivalence_functor
  have hlim : Limits.PreservesFiniteLimits eqv.functor := inferInstance
  have hcol : Limits.PreservesFiniteColimits eqv.functor := inferInstance
  exact ⟨⟨eqv, rfl⟩, hlim, hcol⟩

end
