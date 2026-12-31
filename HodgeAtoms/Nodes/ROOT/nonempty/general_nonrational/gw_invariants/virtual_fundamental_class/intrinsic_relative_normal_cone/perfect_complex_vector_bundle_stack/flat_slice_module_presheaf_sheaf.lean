module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.Algebra.Category.Grp.Ulift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ringed_scheme_site
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe v u w

@[blueprint "flat_slice_module_presheaf_sheaf"]
theorem flatSlice_modulePresheaf_isSheaf
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : AsSmall.{w} F.CoGrothendieck)
    (M : QuasicoherentSheaf ((AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _).obj U).base.left) :
    let q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _)
    let V := (q.obj U).base.left
    let p : Over U ⥤ Over V := Over.post q ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward (q.obj U).base
    let R := (Scheme.bigRingCatSheaf V).obj
    Presheaf.IsSheaf ((q.inducedTopology site.siteTopology).over U)
      (p.op ⋙ ((Scheme.bigSheafFunctor V).obj M).val.presheaf ⋙
        AddCommGrpCat.uliftFunctor.{max 1 v u w, 0}) := by
  dsimp only
  let q := (AsSmall.down : AsSmall.{w} F.CoGrothendieck ⥤ _)
  let V := (q.obj U).base.left
  let p : Over U ⥤ Over V := Over.post q ⋙
    Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
    Over.iteratedSliceForward (q.obj U).base
  have hbase : Presheaf.IsSheaf (Scheme.fppfTopology.over V)
      (((Scheme.bigSheafFunctor V).obj M).val.presheaf) := by
    apply Presheaf.IsSheaf.of_le ?_ (SheafOfModules.isSheaf _)
    intro X S hS
    rw [GrothendieckTopology.mem_over_iff] at hS ⊢
    exact (Scheme.fppfTopology_le_fpqcTopology X.left) hS
  have hcontinuous : p.IsContinuous ((q.inducedTopology site.siteTopology).over U)
      (Scheme.fppfTopology.over V) := by
    let e : F.CoGrothendieck ≌ AsSmall.{w} F.CoGrothendieck := AsSmall.equiv
    let eOver : Over U ≌ Over (q.obj U) := Over.postEquiv (X := U) e.symm
    let p' : Over (q.obj U) ⥤ Over V :=
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
        Over.iteratedSliceForward (q.obj U).base
    have hsite := flatSlice_ringedSchemeSite F site (q.obj U)
    have hp' : p'.IsContinuous (site.siteTopology.over (q.obj U))
        (Scheme.fppfTopology.over V) := by
      rw [← hsite.2.1]
      infer_instance
    haveI : q.IsEquivalence := e.symm.isEquivalence_functor
    haveI : q.IsDenseSubsite (q.inducedTopology site.siteTopology)
        site.siteTopology := by infer_instance
    have hqCover : CoverPreserving (q.inducedTopology site.siteTopology)
        site.siteTopology q := by
      letI : q.IsContinuous (q.inducedTopology site.siteTopology) site.siteTopology := by
        infer_instance
      exact CoverPreserving.of_isContinuous q _ _
    haveI : eOver.functor.IsCocontinuous
        ((q.inducedTopology site.siteTopology).over U)
        (site.siteTopology.over (q.obj U)) := by
      change (Over.post q).IsCocontinuous _ _
      infer_instance
    have hpostCover : CoverPreserving ((q.inducedTopology site.siteTopology).over U)
        (site.siteTopology.over (q.obj U)) eOver.functor := by
      change CoverPreserving ((q.inducedTopology site.siteTopology).over U)
        (site.siteTopology.over (q.obj U)) (Over.post q)
      exact CoverPreserving.overPost U hqCover
    haveI : eOver.inverse.IsCocontinuous
        (site.siteTopology.over (q.obj U))
        ((q.inducedTopology site.siteTopology).over U) :=
      (eOver.symm.toAdjunction.isCocontinuous_iff_coverPreserving
        (site.siteTopology.over (q.obj U))
        ((q.inducedTopology site.siteTopology).over U)).2 hpostCover
    haveI : eOver.functor.IsDenseSubsite
        ((q.inducedTopology site.siteTopology).over U)
        (site.siteTopology.over (q.obj U)) :=
      Equivalence.isDenseSubsite_functor_of_isCocontinuous _ _ eOver
    letI : (Over.post q).IsContinuous ((q.inducedTopology site.siteTopology).over U)
        (site.siteTopology.over (q.obj U)) := by
      change eOver.functor.IsContinuous _ _
      infer_instance
    letI : p'.IsContinuous (site.siteTopology.over (q.obj U))
        (Scheme.fppfTopology.over V) := hp'
    exact Functor.isContinuous_comp (Over.post q) p'
      ((q.inducedTopology site.siteTopology).over U)
      (site.siteTopology.over (q.obj U)) (Scheme.fppfTopology.over V)
  have hcomp : Presheaf.IsSheaf ((q.inducedTopology site.siteTopology).over U)
      (p.op ⋙ ((Scheme.bigSheafFunctor V).obj M).val.presheaf) := by
    letI : p.IsContinuous ((q.inducedTopology site.siteTopology).over U)
        (Scheme.fppfTopology.over V) := hcontinuous
    exact Functor.op_comp_isSheaf_of_isSheaf p _ _ _ hbase
  have hlift : Presheaf.IsSheaf ((q.inducedTopology site.siteTopology).over U)
      (p.op ⋙ ((Scheme.bigSheafFunctor V).obj M).val.presheaf ⋙
        AddCommGrpCat.uliftFunctor.{max 1 v u w, 0}) := by
    exact Presheaf.isSheaf_comp_of_isSheaf _ _
      AddCommGrpCat.uliftFunctor hcomp
  exact hlift

end HodgeAtoms.Stack
