module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

/-!
# Quasi-coherence transports along restriction of scalars by an isomorphism
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Restriction of scalars along the structure-sheaf comparison preserves quasi-coherence. -/
@[blueprint "def.stack_layer.users.relative_duality.child2.quasicoherent_transport"]
theorem quasicoherent_restrict_of_isIso (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) {M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)} :
    M.IsQuasicoherent ↔ ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).obj M).IsQuasicoherent := by
  let e := structureSheafComparison X
  have transport {R S : Sheaf (etaleTopology X.toSchPseudofunctor) RingCat.{u + 1}} (i : R ≅ S)
      (N : SheafOfModules.{u + 1} S) (hN : N.IsQuasicoherent) :
      ((SheafOfModules.restrictScalars i.hom).obj N).IsQuasicoherent := by
    obtain ⟨⟨q⟩⟩ := hN
    have restricted : SheafOfModules.QuasicoherentData.{u + 1, u + 1, u + 1, u + 1}
        ((SheafOfModules.restrictScalars i.hom).obj N) := by
      refine { I := q.I, X := q.X, coversTop := q.coversTop, presentation := ?_ }
      intro a
      let U := q.X a
      let iU : R.over U ≅ S.over U :=
        ((Over.forget U).sheafPushforwardContinuous RingCat _ _).mapIso i
      let E : SheafOfModules.{u + 1} (S.over U) ≌ SheafOfModules.{u + 1} (R.over U) :=
        sheafRestrictEquiv iU
      letI : E.functor.IsEquivalence := E.isEquivalence_functor
      have η : SheafOfModules.unit (R.over U) ≅ E.functor.obj (SheafOfModules.unit (S.over U)) := by
        let f := SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 (Over U))
          (S := R.over U) (R := S.over U) iU.hom
        refine (SheafOfModules.fullyFaithfulForget _).preimageIso
          (PresheafOfModules.isoMk
            (fun V => (ModuleCat.restrictScalarsIsoOfEquiv (ringEquivAt ((sheafToPresheaf _ RingCat).mapIso iU) V)).symm) ?_)
        intro V W g
        exact f.val.naturality g
      exact (q.presentation a).map E.functor η
    exact restricted.isQuasicoherent
  refine ⟨transport e M, fun h => ?_⟩
  have h' := transport e.symm ((SheafOfModules.restrictScalars e.hom).obj M) h
  obtain ⟨⟨q⟩⟩ := h'
  have iso : M ≅ (SheafOfModules.restrictScalars e.inv).obj
      ((SheafOfModules.restrictScalars e.hom).obj M) :=
    (sheafRestrictEquiv e).unitIso.app M
  exact (q.ofIsIso iso.inv).isQuasicoherent

end HodgeAtoms.Stack

