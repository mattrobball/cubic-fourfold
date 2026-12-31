module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import StacksFrontier.AlgebraicGeometry.Spaces.PointsAndCoverings.GeometricPoints
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api.markedMapPull_isPullback_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres.sliceExtension_mk_pull_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.schemeStackObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres.spaceRep_point_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres.tautCurveFamily_props
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres.tautCurveNat
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

/-- Transport a chart cell along a section of the chart's étale base map. -/
private def chartCellIso
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (k : Type) [Field k]
    (x : StackInGroupoids.Hom (schemeStack (Spec (.of k))) (stableMapDMRealization Y n β).X)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (r : U.base ⟶ Spec (.of k)) (s : Spec (.of k) ⟶ U.base) (hs : s ≫ r = 𝟙 _)
    (cellx : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap r).vcomp x) U.toBase) :
    @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap s).vcomp U.toBase) x := by
  have hcomp : (HodgeAtoms.schemeStackMap s).vcomp (HodgeAtoms.schemeStackMap r) =
      HodgeAtoms.schemeStackMap (s ≫ r) := (schemeStackMap_comp_eq s r).symm
  have hid : HodgeAtoms.schemeStackMap (𝟙 (Spec (.of k))) =
      Pseudofunctor.StrongTrans.id (schemeStack (Spec (.of k))).toSchPseudofunctor :=
    strongTrans_ofPresheaf_ext (P := yoneda.obj (Spec (.of k))) _ _
      fun _ φ => Category.comp_id φ.down.as
  rw [hs, hid] at hcomp
  have step1 : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap s).vcomp U.toBase)
      ((HodgeAtoms.schemeStackMap s).vcomp ((HodgeAtoms.schemeStackMap r).vcomp x)) := by
    refine ⟨Pseudofunctor.StrongTrans.whiskerLeft (HodgeAtoms.schemeStackMap s)
        cellx.symm.hom,
      Pseudofunctor.StrongTrans.whiskerLeft (HodgeAtoms.schemeStackMap s)
        cellx.symm.inv, ?_, ?_⟩
    · ext a x'
      simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.homCategory_id_as_app]
      have hαβ : cellx.symm.hom.as.app a ≫ cellx.symm.inv.as.app a = 𝟙 _ := by
        have h := congrArg (fun Γ => Γ.as.app a) cellx.symm.hom_inv_id
        rw [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.homCategory_id_as_app] at h
        exact h
      have step1 : (HodgeAtoms.schemeStackMap s).app a ◁ cellx.symm.hom.as.app a ≫
            (HodgeAtoms.schemeStackMap s).app a ◁ cellx.symm.inv.as.app a
          = (HodgeAtoms.schemeStackMap s).app a ◁ 𝟙 _ :=
        (Bicategory.whiskerLeft_comp _ _ _).symm.trans (congrArg _ hαβ)
      exact congrArg (fun α => α.toNatTrans.app x') step1
    · ext a x'
      simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.homCategory_id_as_app]
      have hαβ : cellx.symm.inv.as.app a ≫ cellx.symm.hom.as.app a = 𝟙 _ := by
        have h := congrArg (fun Γ => Γ.as.app a) cellx.symm.inv_hom_id
        rw [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.homCategory_id_as_app] at h
        exact h
      have step1 : (HodgeAtoms.schemeStackMap s).app a ◁ cellx.symm.inv.as.app a ≫
            (HodgeAtoms.schemeStackMap s).app a ◁ cellx.symm.hom.as.app a
          = (HodgeAtoms.schemeStackMap s).app a ◁ 𝟙 _ :=
        (Bicategory.whiskerLeft_comp _ _ _).symm.trans (congrArg _ hαβ)
      exact congrArg (fun α => α.toNatTrans.app x') step1
  have step2 : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap s).vcomp ((HodgeAtoms.schemeStackMap r).vcomp x))
      (((HodgeAtoms.schemeStackMap s).vcomp (HodgeAtoms.schemeStackMap r)).vcomp x) :=
    (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap s)
      (HodgeAtoms.schemeStackMap r) x).symm
  have step3 : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (((HodgeAtoms.schemeStackMap s).vcomp (HodgeAtoms.schemeStackMap r)).vcomp x) x := by
    rw [hcomp]
    exact Pseudofunctor.StrongTrans.leftUnitor x
  exact step1 ≪≫ step2 ≪≫ step3


set_option backward.isDefEq.respectTransparency false in
/-- The fibre of the first projection over a chart base is represented by the curve of
the stable-map family extracted from the chart point, and that curve has genus zero. -/
private theorem spaceRep_tautCurveFamily
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hFull : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (U : NodalSchemeChart (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q)) :
    ∃ (Cξ : Scheme.{0}) (cξ : Cξ ⟶ U.base), GenusZero cξ ∧
      ∃ i : U.curve ≅ Cξ, i.hom ≫ cξ = U.family := by
    letI := degreeStableMapProperty_isClosed Y n β
    obtain ⟨D⟩ := tautCurveData_nonempty Y n β p q h F hFull U
    let ξU := tautCurveChartXi Y n β p q U
    -- The chart representation of the same fibre, giving the other point family.
    have hcart : IsTwoCartesian U.toCurve (HodgeAtoms.schemeStackMap U.family)
        (TauCeti.Stack.twoFiberProduct.fst p q) U.toBase :=
      ⟨U.cartesian.square, U.cartesian.apex_eq, U.cartesian.fst_heq, U.cartesian.snd_heq⟩
    obtain ⟨cellU, hequiv⟩ := hcart.exists_lift_isEquivalence
    let eLift := TauCeti.Stack.twoFiberProduct.lift (TauCeti.Stack.twoFiberProduct.fst p q)
      U.toBase U.toCurve (HodgeAtoms.schemeStackMap U.family) cellU
    let Rc : SpaceRep (TauCeti.Stack.twoFiberProduct.fst p q) U.toBase := {
      space := yoneda.obj U.curve
      isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj U.curve
      equiv := fun b => (eLift.app ⟨b⟩).toFunctor
      isEquivalence := hequiv
      naturality := fun u => Cat.Hom.toNatIso (eLift.naturality u.toLoc) }
    have htoBaseRc : Rc.toBase = yoneda.map U.family := by
      ext b x'
      change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.base) b (Rc.objOf x').snd =
        (yoneda.map U.family).app b x'
      change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.base) b
          (((HodgeAtoms.schemeStackMap U.family).app ⟨b⟩).toFunctor.obj
            (ULift.up (Discrete.mk x'))) = (yoneda.map U.family).app b x'
      rw [HodgeAtoms.schemeStackMap_def]
      rfl
    have hRspace : Rc.space = yoneda.obj U.curve := rfl
    let Ffam : ∀ (b : Scheme.{0}), (b ⟶ U.curve) →
        CategoricalPullback ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor
          ((U.toBase.app ⟨op b⟩).toFunctor) := fun b φ =>
      Rc.objOf (hRspace.symm ▸ φ : Rc.space.obj (op b))
    obtain ⟨hinjF, hsurjF, hnatF⟩ := spaceRep_point_family Rc hRspace
    have hcompatF : ∀ (b : Scheme.{0}) (φ : b ⟶ U.curve),
        (Ffam b φ).snd = schemePt (φ ≫ U.family) := by
      intro b φ
      show (Rc.objOf (hRspace.symm ▸ φ : Rc.space.obj (op b))).snd = schemePt (φ ≫ U.family)
      rw [SpaceRep.objOf_snd, htoBaseRc]
      rfl
    let Gfam : ∀ (b : Scheme.{0}), (b ⟶ ξU.obj.of.obj.curve.total) →
        CategoricalPullback ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor
          ((U.toBase.app ⟨op b⟩).toFunctor) := fun b φ =>
      D.phiObjOf Y n β p q U b (φ ≫ ξU.obj.of.obj.curve.toBase) φ rfl
    have hcompatG : ∀ (b : Scheme.{0}) (φ : b ⟶ ξU.obj.of.obj.curve.total),
        (Gfam b φ).snd = schemePt (φ ≫ ξU.obj.of.obj.curve.toBase) :=
      fun b φ => (schemePt_eq_mk _).symm
    have hinjG : ∀ (b : Scheme.{0}) (φ φ' : b ⟶ ξU.obj.of.obj.curve.total),
        Nonempty (Gfam b φ ≅ Gfam b φ') → φ = φ' := by
      intro b φ φ' he
      obtain ⟨e⟩ := he
      have hbase : φ ≫ ξU.obj.of.obj.curve.toBase = φ' ≫ ξU.obj.of.obj.curve.toBase := by
        have hsnd := e.hom.snd
        rw [hcompatG b φ, hcompatG b φ'] at hsnd
        exact eq_of_hom_schemePt hsnd
      have hφ' : φ' ≫ ξU.obj.of.obj.curve.toBase = φ ≫ ξU.obj.of.obj.curve.toBase :=
        hbase.symm
      have hcong := D.phiObjOf_congr Y n β p q U b φ' rfl hφ' hbase.symm
      exact tautCurvePhiObjOf_inj Y n β p q U D b
        (φ ≫ ξU.obj.of.obj.curve.toBase) φ φ' rfl hφ'
        ⟨e ≪≫ eqToIso hcong⟩
    have hnatAux : ∀ {b b' : Scheme.{0}} (s : b' ⟶ b) (u : b ⟶ U.base)
        (φ : b ⟶ ξU.obj.of.obj.curve.total)
        (hφ : φ ≫ ξU.obj.of.obj.curve.toBase = u),
        Nonempty (D.phiObjOf Y n β p q U b' (s ≫ u) (s ≫ φ) (by rw [Category.assoc, hφ]) ≅
          (TauCeti.Stack.twoFiberProduct.map.{1, 0}
            (TauCeti.Stack.twoFiberProduct.fst p q) U.toBase s.op).obj
            (D.phiObjOf Y n β p q U b u φ hφ)) := by
      intro b b' s u φ hφ
      exact tautCurvePhiObjOf_nat Y n β p q U D s u φ hφ
    have hnatG : ∀ {b b' : Scheme.{0}} (s : b' ⟶ b) (φ : b ⟶ ξU.obj.of.obj.curve.total),
        Nonempty (Gfam b' (s ≫ φ) ≅
          (TauCeti.Stack.twoFiberProduct.map.{1, 0}
            (TauCeti.Stack.twoFiberProduct.fst p q) U.toBase s.op).obj (Gfam b φ)) := by
      intro b b' s φ
      obtain ⟨e⟩ := hnatAux s (φ ≫ ξU.obj.of.obj.curve.toBase) φ rfl
      have hcong := D.phiObjOf_congr Y n β p q U b' (s ≫ φ)
        rfl (Category.assoc s φ ξU.obj.of.obj.curve.toBase)
        (Category.assoc s φ ξU.obj.of.obj.curve.toBase)
      exact ⟨eqToIso hcong ≪≫ e⟩
    have hsurjG : ∀ (b : Scheme.{0})
        (c : CategoricalPullback ((TauCeti.Stack.twoFiberProduct.fst p q).app ⟨op b⟩).toFunctor
          ((U.toBase.app ⟨op b⟩).toFunctor)),
        ∃ φ : b ⟶ ξU.obj.of.obj.curve.total, Nonempty (Gfam b φ ≅ c) := by
      intro b y
      exact tautCurvePhiObjOf_surj Y n β p q U D b y
    obtain ⟨eξ, heξ⟩ := point_family_iso U.family ξU.obj.of.obj.curve.toBase Ffam Gfam
      hinjF hinjG hsurjF hsurjG hnatF hnatG hcompatF hcompatG
    exact ⟨ξU.obj.of.obj.curve.total, ξU.obj.of.obj.curve.toBase, ξU.obj.of.property, eξ, heξ⟩

/-- On a comparison square admitting a full absolute target lift and affine nodal scheme charts
for the first projection `π : U → M_{0,n}(Y,β)`, every geometric fibre of `π` is represented by
a genus-zero prestable curve over the residue field. -/
@[blueprint "universal_stable_map_lift_genus_zero_fibres"]
theorem universalStableMapLift_genusZeroFibres
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (_hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (_hU : IsDeligneMumford (twoFibreProductStack p q))
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (_hFull : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (_hc : hasAffineNodalSchemeCharts (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q)) :
    ∀ (k : Type) [Field k] [IsAlgClosed k]
      (x : StackInGroupoids.Hom (schemeStack (Spec (.of k))) (stableMapDMRealization Y n β).X),
      ∃ (R : SpaceRep (TauCeti.Stack.twoFiberProduct.fst p q) x)
        (D : Scheme.{0}) (d : D ⟶ Spec (.of k)) (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ PrestableFamily d ∧ GenusZero d := by
  intro k _ _ x
  classical
  -- A nodal scheme chart for `π` over the point `x`, with a section of its étale base map.
  obtain ⟨U, r, _haff, het, hpt, hcell⟩ :=
    (hasAffineNodalSchemeCharts_iff _).mp _hc (Spec (.of k)) x ⟨⊥, inferInstance⟩
  obtain ⟨y, hy⟩ := hpt
  obtain ⟨cellx⟩ := hcell
  haveI : Etale r := het
  haveI : Surjective r := ⟨fun z => ⟨y, hy.trans (Subsingleton.elim _ _)⟩⟩
  obtain ⟨s, hs⟩ := Stacks.AlgebraicGeometry.Space.exists_section_of_surjective_etale_spec k r
  -- The chart represents the fibre product over its own base, with the family as projection.
  have hcart : IsTwoCartesian U.toCurve (HodgeAtoms.schemeStackMap U.family)
      (TauCeti.Stack.twoFiberProduct.fst p q) U.toBase :=
    ⟨U.cartesian.square, U.cartesian.apex_eq, U.cartesian.fst_heq, U.cartesian.snd_heq⟩
  obtain ⟨cellU, hequiv⟩ := hcart.exists_lift_isEquivalence
  let eLift := TauCeti.Stack.twoFiberProduct.lift (TauCeti.Stack.twoFiberProduct.fst p q)
    U.toBase U.toCurve (HodgeAtoms.schemeStackMap U.family) cellU
  let Rc : SpaceRep (TauCeti.Stack.twoFiberProduct.fst p q) U.toBase := {
    space := yoneda.obj U.curve
    isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj U.curve
    equiv := fun b => (eLift.app ⟨b⟩).toFunctor
    isEquivalence := hequiv
    naturality := fun u => Cat.Hom.toNatIso (eLift.naturality u.toLoc) }
  have htoBase : Rc.toBase = yoneda.map U.family := by
    ext b x'
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.base) b (Rc.objOf x').snd =
      (yoneda.map U.family).app b x'
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.base) b
        (((HodgeAtoms.schemeStackMap U.family).app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk x'))) = (yoneda.map U.family).app b x'
    rw [HodgeAtoms.schemeStackMap_def]
    rfl
  -- Base change the chart representation along the section `s`.
  obtain ⟨Rc', eRc', heRc'⟩ := spaceRep_comp_schemeStackMap
    (TauCeti.Stack.twoFiberProduct.fst p q) U.toBase Rc s
  let D : Scheme.{0} := pullback U.family s
  let d : D ⟶ Spec (.of k) := pullback.snd U.family s
  have hprest : PrestableFamily d := by
    letI := U.prestable
    exact PrestableFamily.pullback_snd U.family s
  have hPB' : IsPullback (yoneda.map (pullback.fst U.family s)) (yoneda.map d)
      Rc.toBase (yoneda.map s) := by
    rw [htoBase]
    exact (IsPullback.of_hasPullback U.family s).map yoneda
  let epb : pullback Rc.toBase (yoneda.map s) ≅ yoneda.obj D := hPB'.isoPullback.symm
  let eD : Rc'.space ≅ yoneda.obj D := eRc' ≪≫ epb
  have heD : eD.hom ≫ yoneda.map d = Rc'.toBase := by
    have hsnd : epb.hom ≫ yoneda.map d = pullback.snd Rc.toBase (yoneda.map s) :=
      hPB'.isoPullback_inv_snd
    calc eD.hom ≫ yoneda.map d
        = eRc'.hom ≫ epb.hom ≫ yoneda.map d := rfl
      _ = eRc'.hom ≫ pullback.snd Rc.toBase (yoneda.map s) := by rw [hsnd]
      _ = Rc'.toBase := heRc'
  -- Transport along the chart cell composed with `s`.
  have hcell' := chartCellIso Y n β p q k x U r s hs cellx
  obtain ⟨R, e, he⟩ := SpaceRep.iso_congr_point
    (P := fun {Z W} (t : Z ⟶ yoneda.obj W) =>
      ∃ e : Z ≅ yoneda.obj D, HEq t (e.hom ≫ yoneda.map d))
    hcell' Rc' ⟨eD, heD ▸ HEq.rfl⟩
  have heq : e.hom ≫ yoneda.map d = R.toBase := (eq_of_heq he).symm
  have hgenus : GenusZero d := by
    classical
    obtain ⟨Cξ, cξ, hcξ, eξ, heξ⟩ :=
      spaceRep_tautCurveFamily Y n β p q h F _hFull U
    have hPBξ : IsPullback eξ.hom U.family cξ (𝟙 U.base) :=
      IsPullback.of_horiz_isIso (CommSq.mk (by simp [heξ]))
    have hfam : GenusZero U.family := GenusZero.of_isPullback hPBξ hcξ
    exact GenusZero.of_isPullback (IsPullback.of_hasPullback U.family s) hfam
  exact ⟨R, D, d, e, heq, hprest, hgenus⟩

end HodgeAtoms.Stack
