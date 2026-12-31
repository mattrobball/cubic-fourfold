module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_chart
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import HodgeAtoms.Nodes.def.chow.stack_point_of_scheme_eq_iff
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent.refinementOfBaseMap
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.identity_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.schemeNodalSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms



attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- For a nodal scheme chart, two curve points with the same image in the total stack agree on membership in the smooth locus of the chart family. -/
theorem qrrNodalSaturated {X S : StackInGroupoids.{0}} {f : StackInGroupoids.Hom X S}
    (c : NodalSchemeChart f) [LocallyOfFinitePresentation c.family] (x y : c.curve)
    (h : StackPoints.ofScheme c.toCurve x = StackPoints.ofScheme c.toCurve y) :
    x ∈ c.family.smoothLocus → y ∈ c.family.smoothLocus := by
  intro hx
  obtain ⟨L, -, l, t, u, rfl, rfl, ⟨e⟩⟩ := (StackPoints.ofScheme_eq_iff _ _ _).mp h
  let n := t ≫ c.family
  let m := u ≫ c.family
  let P := pullback c.family n
  let q : P ⟶ c.curve := pullback.fst _ _
  let p : P ⟶ L := pullback.snd _ _
  let w : L ⟶ P := pullback.lift t (𝟙 L) (by simp [n])
  have hw : w ≫ p = 𝟙 L := pullback.lift_snd _ _ _
  have hq : w ≫ q = t := pullback.lift_fst _ _ _
  let a := (schemeStackMap n).vcomp c.toBase
  let d := (schemeStackMap q).vcomp c.toCurve
  have hc : IsTwoCartesian c.toCurve (schemeStackMap c.family) f c.toBase :=
    ⟨c.cartesian.square,c.cartesian.apex_eq,c.cartesian.fst_heq,c.cartesian.snd_heq⟩
  have hp : IsPullback q p c.family n := IsPullback.of_hasPullback _ _
  have hs : IsTwoCartesian d (schemeStackMap p) f a :=
    isTwoCartesian_paste_left hc (schemePullbackIsTwoCartesian hp) rfl rfl
  obtain ⟨sq,hap,hfst,hsnd⟩ := hs
  let V := TwoCartesianSquareAt.mk sq hap hfst hsnd
  let F := (f.app ⟨op L⟩).toFunctor
  let B := (c.toBase.app ⟨op L⟩).toFunctor
  let D := (c.toCurve.app ⟨op L⟩).toFunctor
  let α := cartesianSquareCell c.cartesian
  let β := cartesianSquareCell V
  let A (v : L ⟶ c.curve) : F.obj (D.obj (homPoint v)) ≅ B.obj (homPoint (v ≫ c.family)) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨op L⟩)).app (homPoint v)
  let E : D.obj (homPoint u) ≅ (d.app ⟨op L⟩).toFunctor.obj (homPoint w) :=
    e.symm ≪≫ D.mapIso (eqToIso (congrArg (fun r : L ⟶ c.curve => homPoint r) hq.symm))
  let G : F.obj ((d.app ⟨op L⟩).toFunctor.obj (homPoint w)) ≅
      (a.app ⟨op L⟩).toFunctor.obj (homPoint (w ≫ p)) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨op L⟩)).app (homPoint w)
  let b := (schemeStackMap m).vcomp c.toBase
  let r : homPoint (u ≫ c.family) ≅ homPoint ((w ≫ p) ≫ m) :=
    eqToIso (congrArg (fun g : L ⟶ c.base => homPoint g) (by rw [hw, Category.id_comp]))
  let γ : (b.app ⟨op L⟩).toFunctor.obj (homPoint (w ≫ p)) ≅
      (a.app ⟨op L⟩).toFunctor.obj (homPoint (w ≫ p)) :=
    (B.mapIso r).symm ≪≫ (A u).symm ≪≫ F.mapIso E ≪≫ G
  have extend (j : L ⟶ L) (hj : j = 𝟙 L)
      (δ : (b.app ⟨op L⟩).toFunctor.obj (homPoint j) ≅
        (a.app ⟨op L⟩).toFunctor.obj (homPoint j)) :
      ∃ η : @Iso _ Pseudofunctor.StrongTrans.homCategory b a,
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op L⟩)).app
          (homPoint j)).hom = δ.hom := by
    subst j
    let Y := (Pseudofunctor.yonedaEquiv.{1} S.toSchPseudofunctor L).functor
    refine ⟨Y.preimageIso δ, ?_⟩
    simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    exact Y.map_preimage (X := b) (Y := a) δ.hom
  obtain ⟨η,hη⟩ := extend _ hw γ
  obtain ⟨k,hk,curveIso,hcurve⟩ := exists_nodalChartLift_of_square c V m η
  have hh := refinement_coheres_pt_of_square c V m k hk.w η curveIso (schemeNodalSquareCell hk)
    (congrArg Iso.hom hcurve) L w
  let H : D.obj (homPoint (w ≫ k)) ≅ (d.app ⟨op L⟩).toFunctor.obj (homPoint w) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp curveIso ⟨op L⟩)).app (homPoint w)
  let s : homPoint ((w ≫ k) ≫ c.family) ≅ homPoint ((w ≫ p) ≫ m) :=
    eqToIso (congrArg (fun g : L ⟶ c.base => homPoint g) (by rw [Category.assoc,hk.w,Category.assoc]))
  change F.map H.hom ≫ G.hom = (A (w ≫ k)).hom ≫ B.map s.hom ≫
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op L⟩)).app (homPoint (w ≫ p))).hom at hh
  rw [hη] at hh
  have ht : F.map (H ≪≫ E.symm).hom ≫ (A u).hom =
      (A (w ≫ k)).hom ≫ B.map (s ≪≫ r.symm).hom := by
    apply (cancel_mono (B.map r.hom ≫ γ.hom)).mp
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
    rw [← Category.assoc (B.map r.inv), ← Functor.map_comp, Iso.inv_hom_id, B.map_id,
      Category.id_comp, ← hh]
    simp [γ, Category.assoc]
  let Φ := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
    F B ((schemeStack c.curve).toSchPseudofunctor.obj ⟨op L⟩)).obj
      ⟨D, ((schemeStackMap c.family).app ⟨op L⟩).toFunctor,
        Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨op L⟩)⟩
  have : Φ.IsEquivalence := isEquivalence_of_twoCartesianSquareAt α c.cartesian
    (cartesianSquareCell_eq_comm c.cartesian).symm (op L)
  let o : Φ.obj (homPoint (w ≫ k)) ⟶ Φ.obj (homPoint u) :=
    ⟨(H ≪≫ E.symm).hom, (s ≪≫ r.symm).hom, ht⟩
  have he : w ≫ k = u := hom_eq (yoneda.obj c.curve) (Φ.preimage o)
  have : PrestableFamily c.family := c.prestable
  have : Flat c.family := inferInstance
  have : LocallyOfFinitePresentation p := inferInstance
  have hsm : w l ∈ p.smoothLocus := by
    rw [Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback hp
      (Or.inl inferInstance)]
    change (w ≫ q) l ∈ c.family.smoothLocus
    rwa [hq]
  rw [Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback hk
    (Or.inl inferInstance)] at hsm
  change (w ≫ k) l ∈ c.family.smoothLocus at hsm
  rwa [he] at hsm

end HodgeAtoms
