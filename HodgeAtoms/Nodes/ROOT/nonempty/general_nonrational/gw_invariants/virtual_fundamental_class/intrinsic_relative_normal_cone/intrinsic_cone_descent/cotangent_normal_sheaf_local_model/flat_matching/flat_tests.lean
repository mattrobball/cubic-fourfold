module

import TauCeti.AlgebraicGeometry.Sites.Fpqc
public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.Algebra.Category.Grp.Ulift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ringed_scheme_site
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : AsSmall.{1} F.CoGrothendieck)

set_option backward.isDefEq.respectTransparency false in
theorem flatSlice_inducedTopology :
    let q := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let V := (q.obj U).base.left
    let p : Over U ⥤ Over V := Over.post q ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙ Over.iteratedSliceForward (q.obj U).base
    p.IsEquivalence ∧ (q.inducedTopology site.siteTopology).over U =
      p.inducedTopology (Scheme.fppfTopology.over V) := by
  intro q V p
  let r : Over (q.obj U) ⥤ Over V := Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
    Over.iteratedSliceForward (q.obj U).base
  have h := flatSlice_ringedSchemeSite F site (q.obj U)
  have : q.IsEquivalence := AsSmall.equiv.symm.isEquivalence_functor
  have : (Over.post (X := U) q).IsEquivalence :=
    (Over.postEquiv (X := U) AsSmall.equiv.symm).isEquivalence_functor
  have : r.IsEquivalence := h.1
  have hp : p.IsEquivalence := inferInstanceAs ((Over.post q ⋙ r).IsEquivalence)
  refine ⟨hp, ?_⟩
  ext W A
  rw [GrothendieckTopology.mem_over_iff, Functor.mem_inducedTopology_iff_of_isCoverDense,
    Functor.mem_inducedTopology_iff_of_isCoverDense]
  have hover : (Sieve.overEquiv W A).functorPushforward q =
      Sieve.overEquiv ((Over.post q).obj W) (A.functorPushforward (Over.post q)) := by
    simp only [Sieve.overEquiv_apply, ← Sieve.functorPushforward_comp, Over.post_forget_eq_forget_comp]
  rw [hover]
  change Sieve.overEquiv ((Over.post q).obj W) (A.functorPushforward (Over.post q)) ∈
    site.siteTopology (((Over.post q).obj W).left) ↔ _
  rw [← GrothendieckTopology.mem_over_iff, ← h.2.1]
  change A.functorPushforward (Over.post q) ∈ r.inducedTopology (Scheme.fppfTopology.over V)
    ((Over.post q).obj W) ↔ _
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense, ← Sieve.functorPushforward_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Affine tests cover the big flat slice. -/
theorem flatSlice_affine_cover (W : Over U) :
    Sieve.generate (fun B (_ : B ⟶ W) => IsAffine ((AsSmall.down.obj B.left).base.left)) ∈
      (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology).over U) W := by
  let q := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
  let V := (q.obj U).base.left
  let p : Over U ⥤ Over V := Over.post q ⋙
    Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙ Over.iteratedSliceForward (q.obj U).base
  have hp : p.IsEquivalence := (flatSlice_inducedTopology F site U).1
  rw [(flatSlice_inducedTopology F site U).2]
  let A : Sieve W := Sieve.generate (fun B _ => IsAffine (p.obj B).left)
  change A ∈ p.inducedTopology (Scheme.fppfTopology.over V) W
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense, GrothendieckTopology.mem_over_iff]
  let c := (p.obj W).left.affineCover
  have hc : Sieve.ofArrows c.X c.f ∈ Scheme.fppfTopology (p.obj W).left :=
    Scheme.zariskiTopology_le_fppfTopology _ c.mem_grothendieckTopology
  refine Scheme.fppfTopology.superset_covering ?_ hc
  apply (Sieve.generate_le_iff _ _).mpr
  rintro _ _ ⟨i⟩
  let B : Over V := Over.mk (c.f i ≫ (p.obj W).hom)
  let m : B ⟶ p.obj W := Over.homMk (c.f i)
  let Z := p.objPreimage B
  let a := p.objObjPreimageIso B
  let j : Z ⟶ W := p.preimage (a.hom ≫ m)
  have : IsAffine ((Over.forget V).obj B) := inferInstanceAs (IsAffine ((p.obj W).left.affineCover.X i))
  have hz : IsAffine (p.obj Z).left := IsAffine.of_isIso ((Over.forget V).mapIso a).hom
  refine ⟨B, m, 𝟙 _, ⟨Z, j, a.inv, Sieve.le_generate _ _ _ hz, ?_⟩, ?_⟩
  · simp [j]
  · exact (Category.id_comp (c.f i)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Representables on the big flat slice are sheaves. -/
theorem flatSlice_yoneda_isSheaf (B : Over U) :
    Presheaf.IsSheaf (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
      site.siteTopology).over U) (yoneda.obj B) := by
  let q := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
  let V := (q.obj U).base.left
  let p : Over U ⥤ Over V := Over.post q ⋙
    Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙ Over.iteratedSliceForward (q.obj U).base
  have hp : p.IsEquivalence := (flatSlice_inducedTopology F site U).1
  rw [(flatSlice_inducedTopology F site U).2]
  let J := p.inducedTopology (Scheme.fppfTopology.over V)
  have hf : Presheaf.IsSheaf (Scheme.fpqcTopology.over V) (yoneda.obj (p.obj B)) := by
    rw [isSheaf_iff_isSheaf_of_type]
    exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hbase : Presheaf.IsSheaf (Scheme.fppfTopology.over V) (yoneda.obj (p.obj B)) := by
    apply Presheaf.IsSheaf.of_le ?_ hf
    intro X A hA
    rw [GrothendieckTopology.mem_over_iff] at hA ⊢
    exact (Scheme.fppfTopology_le_fpqcTopology X.left) hA
  have hcomp : Presheaf.IsSheaf J (p.op ⋙ yoneda.obj (p.obj B)) :=
    Functor.op_comp_isSheaf_of_isSheaf p _ _ _ hbase
  let e : yoneda.obj B ≅ (p.op ⋙ yoneda.obj (p.obj B)) ⋙ uliftFunctor.{1,0} :=
    NatIso.ofComponents (fun X =>
      ((p.asEquivalence.fullyFaithfulFunctor.homEquiv (X := X.unop) (Y := B)).trans
        Equiv.ulift.symm).toIso) (by
      intro X Y f
      ext x
      exact congrArg ULift.up (p.map_comp f.unop x))
  exact (Presheaf.isSheaf_of_iso_iff e).mpr
    (Presheaf.isSheaf_comp_of_isSheaf _ _ uliftFunctor hcomp)

end HodgeAtoms.Stack
