module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
import all HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.CategoryTheory.Adjunction.Limits
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The associated étale module functor preserves finite colimits at the site universe. -/
theorem etaleAssociatedModuleFunctor_preservesFiniteColimits
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) :
    PreservesFiniteColimits (etaleAssociatedModuleFunctor.{u, u + 1} R U eU) := by
  let C := AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor
  have const_preserves {S : Cᵒᵖ ⥤ RingCat.{u + 1}} (c : Cocone S) :
      PreservesFiniteColimits (PresheafOfModules.constFunctor.{u + 1} c) := by
    refine ⟨fun J _ _ => ⟨fun {K} => ⟨fun {d} hd => ⟨?_⟩⟩⟩⟩
    refine PresheafOfModules.evaluationJointlyReflectsColimits _ _ (fun X => ?_)
    exact isColimitOfPreserves (ModuleCat.restrictScalars (c.ι.app X).hom) hd
  have pullback_preserves {S T : Cᵒᵖ ⥤ RingCat.{u + 1}} (φ : S ⟶ (𝟭 C).op ⋙ T)
      [(PresheafOfModules.pushforward.{u + 1} (F := 𝟭 C) φ).IsRightAdjoint] :
      PreservesFiniteColimits (PresheafOfModules.pullback.{u + 1} (F := 𝟭 C) φ) := by
    have := (PresheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 C) φ).isLeftAdjoint
    infer_instance
  have extend_preserves (f : R →+* ULift.{u + 1} R) :
      PreservesFiniteColimits (ModuleCat.extendScalars.{u, u + 1, u + 1} f) := by
    have := (ModuleCat.extendRestrictScalarsAdj.{u + 1, u, u + 1} f).isLeftAdjoint
    infer_instance
  unfold etaleAssociatedModuleFunctor
  refine @comp_preservesFiniteColimits _ _ _ _ _ _ _ _ ?_ ?_
  · refine @comp_preservesFiniteColimits _ _ _ _ _ _ _ _ ?_ (const_preserves _)
    refine @comp_preservesFiniteColimits _ _ _ _ _ _ _ _ ?_ (extend_preserves _)
    refine preservesFiniteColimits_of_natIso (F := 𝟭 (ModuleCat.{u + 1} R)) ?_
    refine NatIso.ofComponents (fun J => (Shrink.linearEquiv.{u + 1} R J).symm.toModuleIso)
      (fun {J K} f => ?_)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let j := Shrink.linearEquiv.{u + 1} R J
    let k := Shrink.linearEquiv.{u + 1} R K
    change k.symm (f.hom x) = k.symm (f.hom (j (j.symm x)))
    rw [j.apply_symm_apply]
  · exact @comp_preservesFiniteColimits _ _ _ _ _ _ _ _ (pullback_preserves _) (by infer_instance)

end HodgeAtoms.Stack
