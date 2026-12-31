module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift.api
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SiteEquivalenceTransport
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import StacksFrontier.CategoryTheory.Sites.Pretopology.AsSmallSite

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace
open Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- For `M : X.Modules` and `U` in the lifted site, sections of the native Zariski sheaf
lift at `U` are `ULift` of the sections of `M` at the open of `X` corresponding to `U`. -/
theorem nativeZariskiSheafLift_val_obj (X : Scheme.{u}) (M : X.Modules)
    (U : (AsSmall.{u + 1} X.Opens)ᵒᵖ) :
    ((nativeZariskiSheafLift X).obj M).val.obj U =
      ULift.{u + 1} (M.val.obj (AsSmall.equiv.inverse.op.obj U)) := rfl

/-- The ring sheaf on the lifted site. -/
abbrev liftedRing (X : Scheme.{u}) :=
  ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1

/-- The lifted ring sheaf transported back to the small Zariski site of the scheme. -/
noncomputable abbrev liftedRingSmall (X : Scheme.{u}) :
    Sheaf (Opens.grothendieckTopology X) RingCat.{u + 1} :=
  Stacks.SheafOfModules.reindexRing
    (Opens.grothendieckTopology X)
    (AsSmall.equiv.{u, u, u + 1} (C := X.Opens)) (liftedRing X)

/-- Transporting lifted module sheaves along the small-model equivalence of the Zariski
site and taking the direct image of the lifted ring sheaf. -/
noncomputable abbrev liftedRing_reindexEquiv (X : Scheme.{u}) :
    SheafOfModules.{u + 1} (liftedRing X) ≌
      SheafOfModules.{u + 1} (liftedRingSmall X) :=
  Stacks.SheafOfModules.reindexEquivalence
    (J' := Opens.grothendieckTopology X)
    (AsSmall.equiv.{u, u, u + 1} (C := X.Opens)) (liftedRing X)

/-- On restriction maps, the reindexing equivalence of lifted module sheaves is the original
restriction map along the universe-raised open, after forgetting the scalar action. -/
theorem liftedRing_reindexEquiv_functor_map_forget₂ (X : Scheme.{u})
    (M : SheafOfModules.{u + 1} (liftedRing X))
    {U V : (X.Opens)ᵒᵖ} (f : U ⟶ V) :
    (CategoryTheory.forget₂ (ModuleCat ((liftedRingSmall X).obj.obj U)) Ab).map
      (((liftedRing_reindexEquiv X).functor.obj M).val.map f) =
    M.val.presheaf.map (AsSmall.up.map f.unop).op := by
  have hDense : (AsSmall.up : X.Opens ⥤ AsSmall.{u + 1} X.Opens).IsDenseSubsite
      (Opens.grothendieckTopology X)
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X)) := by
    simpa only [CategoryTheory.AsSmall.equiv_inverse] using
      (Stacks.CategoryTheory.AsSmall.isDenseSubsite_up_inducedTopology
        (C := X.Opens) (Opens.grothendieckTopology X))
  letI := hDense
  have h := SheafOfModules.forget₂_map_pushforward_obj_val_map
    (F := (AsSmall.up : X.Opens ⥤ AsSmall.{u + 1} X.Opens))
    (S := liftedRingSmall X) (R := liftedRing X)
    (φ := 𝟙 (liftedRingSmall X)) f M
  exact h

/-- On restriction maps of the underlying abelian sheaves, the reindexing equivalence is the
original restriction map along the universe-raised open. -/
theorem liftedRing_reindexEquiv_functor_toSheaf_map (X : Scheme.{u})
    (M : SheafOfModules.{u + 1} (liftedRing X))
    {U V : (X.Opens)ᵒᵖ} (f : U ⟶ V) :
    (((SheafOfModules.toSheaf (liftedRingSmall X)).obj
      ((liftedRing_reindexEquiv X).functor.obj M)).obj.map f) =
    (((SheafOfModules.toSheaf (liftedRing X)).obj M).obj.map (AsSmall.up.map f.unop).op) := by
  rfl

end HodgeAtoms.SchemeEtaleZariski
