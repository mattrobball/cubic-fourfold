module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.prestable_marked_isom_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal.marked_base
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.faithful_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_fibre_product_atlas_comparison
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.packaging
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.finite_of_atlas_square
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.marked_curve_base_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_algebraic_stack_of_fiberwiseEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.terminal_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.fibres
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.maps
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal_has_separated_unramified_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.cone_isom_descent
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.isom_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.smooth_cover_lfp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bridge_separated
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_relative_diagonal_iso_equiv
import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.isom_action_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_dm.isom_transfer
public import TauCeti.CategoryTheory.Comma.Presheaf.OverYoneda
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.isom_space_affine_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.proper_space_hom_comp_closed_immersion
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
open StacksBridge OverPresheafAux
attribute [local instance] CategoryTheory.uliftCategory

/-- Over the representing scheme the pointwise isomorphisms are the Hom presheaf. -/
theorem isomPointwiseOverIso {G : SchPseudofunctor.{0}} {T : Scheme.{0}}
    (hG : ∀ d : Scheme.{0}, IsGroupoid (G.obj ⟨op d⟩))
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    {x y : G.obj ⟨op T⟩}
    (hx : (a.app ⟨op T⟩).toFunctor.obj (mapObj (𝟙 T)) = x)
    (hy : (b.app ⟨op T⟩).toFunctor.obj (mapObj (𝟙 T)) = y) :
    Nonempty (G.presheafHom x y ≅ (TauCeti.overYonedaEquivPresheafOver T).functor.obj
      (Over.mk (isomPointwiseToBase a b))) := by
  have := hG
  let send {V : Scheme.{0}} (g : V ⟶ T)
      (z : (G.map g.op.toLoc).toFunctor.obj x ⟶ (G.map g.op.toLoc).toFunctor.obj y) :
      OverArrows (isomPointwiseToBase a b) (yoneda.map g) :=
    ⟨⟨g, htIso a hx g ≪≫ asIso z ≪≫ (htIso b hy g).symm⟩,
      ⟨by rw [isomPointwiseToBase_app, yonedaEquiv_yoneda_map]⟩⟩
  have bij : ∀ {V : Scheme.{0}} (g : V ⟶ T), Function.Bijective (send g) := by
    intro V g
    constructor
    · intro z w h
      have he := congrArg Subtype.val h
      have hi : htIso a hx g ≪≫ asIso z ≪≫ (htIso b hy g).symm =
          htIso a hx g ≪≫ asIso w ≪≫ (htIso b hy g).symm :=
        eq_of_heq (Sigma.mk.inj he).2
      have hh := congrArg Iso.hom hi
      simpa only [Iso.trans_hom, asIso_hom, cancel_epi, cancel_mono] using hh
    · rintro ⟨⟨k, i⟩, hk⟩
      have he := hk.app
      rw [isomPointwiseToBase_app, yonedaEquiv_yoneda_map] at he
      change k = g at he
      subst k
      refine ⟨((htIso a hx g).symm ≪≫ i ≪≫ htIso b hy g).hom, Subtype.ext ?_⟩
      apply congrArg (Sigma.mk g)
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc,
        Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨NatIso.ofComponents (fun V => (Equiv.ofBijective _ (bij V.unop.hom)).toIso) ?_⟩
  intro V W f
  refine ConcreteCategory.ext_apply fun z => Subtype.ext ?_
  have aux : ∀ {U U' : Scheme.{0}} (g : U ⟶ T) (φ : U' ⟶ U) (k : U' ⟶ T)
      (hk : φ ≫ g = k)
      (w : (G.map g.op.toLoc).toFunctor.obj x ⟶ (G.map g.op.toLoc).toFunctor.obj y),
      (send k (Pseudofunctor.LocallyDiscreteOpToCat.pullHom w φ k k hk hk)).1 =
        (isomPointwise a b).map φ.op (send g w).1 := by
    intro U U' g φ k hk w
    subst k
    rw [isomPointwise_map_apply]
    apply congrArg (Sigma.mk (φ ≫ g))
    apply Iso.ext
    have hcx := congrArg Iso.hom (htIso_coherence a hx φ g)
    have hcy := congrArg Iso.inv (htIso_coherence b hy φ g)
    simp only [Iso.trans_hom, Iso.trans_inv, asIso_hom, asIso_inv, Functor.mapIso_hom,
      Functor.mapIso_inv] at hcx hcy
    have hinv : ∀ (I : (G.map (φ ≫ g).op.toLoc) ≅ (G.map g.op.toLoc ≫ G.map φ.op.toLoc))
        (ξ : G.obj (.mk (op T))), inv (I.inv.toNatTrans.app ξ) = I.hom.toNatTrans.app ξ := by
      intro I ξ
      apply IsIso.inv_eq_of_hom_inv_id
      rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id]
      rfl
    simp only [transpIso_hom, send, Iso.trans_hom, Iso.symm_hom, asIso_hom, Functor.map_comp]
    erw [Pseudofunctor.LocallyDiscreteOpToCat.map_eq_pullHom w φ (φ ≫ g) (φ ≫ g) rfl rfl,
      hcx, hcy, hinv]
    simp only [Category.assoc]
    rfl
  exact aux V.unop.hom f.unop.left W.unop.hom (Over.w f.unop) z


local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "cell[" e "," T "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e T)

/-- The stack of prestable curves in a curve model is algebraic. -/
theorem PrestableTheory.CurveModel.isAlgebraicStack_base
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel) :
    IsAlgebraicStack T.B := by
  obtain ⟨A⟩ := markedCurveStack_nonempty_smoothAtlas.{0} n
  let M : StackInGroupoids.{0} := ⟨markedCurveStack n,
    (markedCurveStack_absoluteDiagonal n A.U A.map).2.1, markedCurveStack_isStack n⟩
  have hMalg : IsAlgebraicStack M :=
    { diagonal := fun U a => markedCurveStack_absoluteDiagonal n U a
      nonempty_smoothAtlas := ⟨A⟩ }
  let ptS : Scheme.{0} := Spec (CommRingCat.of (ULift.{0} ℤ))
  let fM : StackInGroupoids.Hom M (schemeStack ptS) := toSchemeStackTerminal M
  let fC : StackInGroupoids.Hom (schemeStack (Spec (.of ℂ))) (schemeStack ptS) :=
    toSchemeStackTerminal (schemeStack (Spec (.of ℂ)))
  let Y : StackInGroupoids.{0} := twoFibreProductStack fM fC
  have hYalg : IsAlgebraicStack Y :=
    twoFibreProduct_isAlgebraicStack fM fC hMalg (schemeStack_isAlgebraicStack ptS)
      (schemeStack_isAlgebraicStack (Spec (.of ℂ)))
  obtain ⟨θ⟩ := nonempty_iso_to_schemeStack_terminal (S := T.B) (μ.b ≫ fM)
    (T.theory.b ≫ fC)
  let e : StackInGroupoids.Hom T.B Y :=
    TauCeti.Stack.twoFiberProduct.lift.{1, 0} fM fC μ.b T.theory.b θ
  refine isAlgebraicStack_of_fiberwiseEquiv e ?_ hYalg
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T₀
  have H := squareComparison_isEquivalence_of_prod'
    fib[μ.b,⟨op T₀⟩] fib[T.theory.b,⟨op T₀⟩] fib[fM,⟨op T₀⟩] fib[fC,⟨op T₀⟩]
    cell[θ,⟨op T₀⟩] (fun _ _ => ⟨fun _ _ => hom_schemeFibre_eq _ _⟩) (μ.base_equiv ⟨op T₀⟩)
  show ((TauCeti.Stack.twoFiberProduct.lift.{1, 0} fM fC μ.b T.theory.b θ).app
    ⟨op T₀⟩).toFunctor.IsEquivalence
  rw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor]
  exact Functor.isEquivalence_of_iso
    (F := Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison
      fib[μ.b,⟨op T₀⟩] fib[T.theory.b,⟨op T₀⟩] fib[fM,⟨op T₀⟩] fib[fC,⟨op T₀⟩]
      cell[θ,⟨op T₀⟩])
    (NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso
        (Iso.refl (fib[μ.b,⟨op T₀⟩].obj x)) (Iso.refl (fib[T.theory.b,⟨op T₀⟩].obj x))
        (hom_schemeFibre_eq _ _))
      (fun f => CategoricalPullback.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The isomorphism spaces of the stack of prestable curves in a curve model are separated
and of finite type. -/
theorem PrestableTheory.CurveModel.isSeparatedHom_isomToBase_base
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel) :
    ∀ (T₀ : Scheme.{0})
      (a b : StackInGroupoids.Hom (schemeStack T₀) T.B),
      T.base.str ((a.app (.mk (op T₀))).toFunctor.obj
          (show ULift.{1} (Discrete (T₀ ⟶ T₀)) from ⟨⟨𝟙 T₀⟩⟩)) =
        T.base.str ((b.app (.mk (op T₀))).toFunctor.obj
          (show ULift.{1} (Discrete (T₀ ⟶ T₀)) from ⟨⟨𝟙 T₀⟩⟩)) →
      ∀ R : SpaceRep a b, IsSeparatedHom R.isomToBase ∧
        HoldsViaSome @LocallyOfFiniteType R.isomToBase ∧ IsQuasiCompactHom R.isomToBase := by
  intro T₀ a b hstr R
  let aa : (schemeStack T₀).toSchPseudofunctor.StrongTrans (markedCurveStack n) := a ≫ μ.b
  let bb : (schemeStack T₀).toSchPseudofunctor.StrongTrans (markedCurveStack n) := b ≫ μ.b
  let σa : T₀ ⟶ Spec (.of ℂ) := T.base.str
    ((a.app (.mk (op T₀))).toFunctor.obj (show ULift.{1} (Discrete (T₀ ⟶ T₀)) from ⟨⟨𝟙 T₀⟩⟩))
  let σb : T₀ ⟶ Spec (.of ℂ) := T.base.str
    ((b.app (.mk (op T₀))).toFunctor.obj (show ULift.{1} (Discrete (T₀ ⟶ T₀)) from ⟨⟨𝟙 T₀⟩⟩))
  have hσ : σa = σb := hstr
  let xa : (markedCurveStack n).obj ⟨op T₀⟩ :=
    (aa.app ⟨op T₀⟩).toFunctor.obj (show ULift.{1} (Discrete (T₀ ⟶ T₀)) from ⟨⟨𝟙 T₀⟩⟩)
  let xb : (markedCurveStack n).obj ⟨op T₀⟩ :=
    (bb.app ⟨op T₀⟩).toFunctor.obj (show ULift.{1} (Discrete (T₀ ⟶ T₀)) from ⟨⟨𝟙 T₀⟩⟩)
  obtain ⟨W, p, hWalg, hWsep, hWlft, hWqc, ⟨eL1⟩⟩ :=
    prestableMarkedIsomSeparatedAndFiniteType (Spec (.of ℂ)) n (Over.mk σa) xa xb
  -- The comparison isomorphisms over `T₀`.
  obtain ⟨e1, he1⟩ : ∃ e1 : R.isomSpace ≅ StacksBridge.isomPointwise a b,
      e1.hom ≫ StacksBridge.isomPointwiseToBase a b = R.isomToBase := by
    obtain ⟨iso, h1, -⟩ := StacksBridge.isomSpace_iso_isomPointwise R
    refine ⟨iso, ?_⟩
    apply CategoryTheory.NatTrans.ext
    funext X
    refine ConcreteCategory.ext_apply fun s => ?_
    obtain ⟨i, hi⟩ := h1 X s
    change (StacksBridge.isomPointwiseToBase a b).app X (iso.hom.app X s) =
      R.isomToBase.app X s
    rw [hi, StacksBridge.isomPointwiseToBase_app]
  let mk : ∀ {F : SchemePresheaf.{0}} {d : Scheme.{0}ᵒᵖ}, F.obj d →
      (CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).obj ⟨d⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{1} (Discrete _))
  -- Helper: structure map of `c(w)` equals `w ≫ structure map of c(id_U)`.
  have h_str_map : ∀ {𝒳 : StackOver (Spec (.of ℂ))} {U : Scheme.{0}}
      (c : StackInGroupoids.Hom (schemeStack U) 𝒳.X) {W : Scheme.{0}} (w : W ⟶ U),
      𝒳.str ((c.app (.mk (op W))).toFunctor.obj (mk (F := yoneda.obj U) w)) =
        w ≫ 𝒳.str ((c.app (.mk (op U))).toFunctor.obj (mk (F := yoneda.obj U) (𝟙 U))) := by
    intro 𝒳 U c W w
    have hpt : pt (yoneda.obj U) (T := W) (mk (F := yoneda.obj U) w) =
        pt (yoneda.obj U) (T := W)
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj U)).map w.op.toLoc).toFunctor.obj
            (mk (F := yoneda.obj U) (𝟙 U))) :=
      (Category.comp_id w).symm.trans (pt_map (yoneda.obj U) w (mk (F := yoneda.obj U) (𝟙 U))).symm
    let h1 : mk (F := yoneda.obj U) w ⟶
        ((schemeStack U).toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
          (mk (F := yoneda.obj U) (𝟙 U)) :=
      homOfEq (yoneda.obj U) (T := W) hpt
    let h2 : (c.app (.mk (op W))).toFunctor.obj (mk (F := yoneda.obj U) w) ⟶
        (𝒳.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
          ((c.app (.mk (op U))).toFunctor.obj (mk (F := yoneda.obj U) (𝟙 U))) :=
      (c.app (.mk (op W))).toFunctor.map h1 ≫
        (c.naturality w.op.toLoc).hom.toNatTrans.app (mk (F := yoneda.obj U) (𝟙 U))
    let h3 : (𝒳.toBase.app (.mk (op W))).toFunctor.obj
          ((c.app (.mk (op W))).toFunctor.obj (mk (F := yoneda.obj U) w)) ⟶
        ((schemeStack (Spec (.of ℂ))).toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
          ((𝒳.toBase.app (.mk (op U))).toFunctor.obj
            ((c.app (.mk (op U))).toFunctor.obj (mk (F := yoneda.obj U) (𝟙 U)))) :=
      (𝒳.toBase.app (.mk (op W))).toFunctor.map h2 ≫
        (𝒳.toBase.naturality w.op.toLoc).hom.toNatTrans.app
          ((c.app (.mk (op U))).toFunctor.obj (mk (F := yoneda.obj U) (𝟙 U)))
    exact (hom_eq (yoneda.obj (Spec (.of ℂ))) h3).trans (pt_map (yoneda.obj (Spec (.of ℂ))) w _)

  have hbij : ∀ (U : Scheme.{0}) (p : U ⟶ T₀), Function.Bijective
      (fun i : (a.app (.mk (op U))).toFunctor.obj ⟨⟨p⟩⟩ ≅
          (b.app (.mk (op U))).toFunctor.obj ⟨⟨p⟩⟩ =>
        (μ.b.app (.mk (op U))).toFunctor.mapIso i) := by
    intro U p
    let F := fib[μ.b,⟨op U⟩].prod' fib[T.theory.b,⟨op U⟩]
    have : F.IsEquivalence := μ.base_equiv ⟨op U⟩
    constructor
    · intro i j h
      apply Iso.ext
      apply F.map_injective
      exact Prod.ext (congrArg Iso.hom h) (hom_schemeFibre_eq _ _)
    · intro i
      have he := (h_str_map (𝒳 := T.base) a p).trans
        ((congrArg (p ≫ ·) hstr).trans (h_str_map (𝒳 := T.base) b p).symm)
      let u := (a.app (.mk (op U))).toFunctor.obj ⟨⟨p⟩⟩
      let v := (b.app (.mk (op U))).toFunctor.obj ⟨⟨p⟩⟩
      have h : fib[T.theory.b,⟨op U⟩].obj u = fib[T.theory.b,⟨op U⟩].obj v :=
        ULift.ext (Discrete.ext he)
      let j : F.obj u ≅ F.obj v := Iso.prod i (eqToIso h)
      refine ⟨F.preimageIso j, ?_⟩
      apply Iso.ext
      exact congrArg Prod.fst (F.map_preimage j.hom)
  obtain ⟨e2, he2⟩ : ∃ m : isomPointwise a b ≅ isomPointwise aa bb,
      m.hom ≫ isomPointwiseToBase aa bb = isomPointwiseToBase a b := by
    have hF' : ∀ (U : Scheme.{0}) (p : U ⟶ T₀), Function.Bijective
        (fun i : (a.app (.mk (op U))).toFunctor.obj (mapObj p) ≅
            (b.app (.mk (op U))).toFunctor.obj (mapObj p) =>
          (μ.b.app (.mk (op U))).toFunctor.mapIso i) := by
      intro U p
      rw [mapObj_eq]
      exact hbij U p
    let m : isomPointwise a b ≅ isomPointwise (a.vcomp μ.b) (b.vcomp μ.b) :=
      NatIso.ofComponents
        (fun X => (Equiv.sigmaCongrRight fun p : X.unop ⟶ T₀ =>
          Equiv.ofBijective _ (hF' X.unop p)).toIso)
        (by
          intro X Y f
          refine ConcreteCategory.ext_apply fun ⟨p, i⟩ => ?_
          change (⟨f.unop ≫ p, (μ.b.app (.mk Y)).toFunctor.mapIso (transpIso f.unop i)⟩ :
              isomPointwiseObj (a.vcomp μ.b) (b.vcomp μ.b) Y) =
            ⟨f.unop ≫ p, transpIso f.unop ((μ.b.app (.mk X)).toFunctor.mapIso i)⟩
          exact congrArg (Sigma.mk _) (transpIso_vcomp_mapIso μ.b f.unop p i).symm)
    have hm : m.hom ≫ isomPointwiseToBase (a.vcomp μ.b) (b.vcomp μ.b) = isomPointwiseToBase a b := by
      apply CategoryTheory.NatTrans.ext
      funext X
      refine ConcreteCategory.ext_apply fun s => ?_
      show (isomPointwiseToBase (a.vcomp μ.b) (b.vcomp μ.b)).app X (m.hom.app X s) =
        (isomPointwiseToBase a b).app X s
      rw [isomPointwiseToBase_app, isomPointwiseToBase_app]
      rfl
    exact ⟨m, hm⟩

  obtain ⟨e0⟩ := isomPointwiseOverIso
    (G := markedCurveStack n) (markedCurveStack_absoluteDiagonal n T₀ aa).2.1 aa bb
    (x := xa) (y := xb) (by rw [mapObj_eq]) (by rw [mapObj_eq])
  let E := TauCeti.overYonedaEquivPresheafOver T₀
  let eo : Over.mk (isomPointwiseToBase aa bb) ≅ Over.mk p :=
    E.functor.preimageIso (e0.symm ≪≫ eL1.symm)
  let e3 := (Over.forget (yoneda.obj T₀)).mapIso eo
  have he3 : e3.hom ≫ p = isomPointwiseToBase aa bb := Over.w eo.hom
  let e : R.isomSpace ≅ W := e1 ≪≫ e2 ≪≫ e3
  have he : e.hom ≫ p = R.isomToBase := by
    simp only [e, Iso.trans_hom, Category.assoc, he3, he2, he1]
  refine ⟨?_, ?_, ?_⟩
  · exact IsSeparatedHom.of_iso_over hWsep e he
  · exact holdsViaSome_of_iso_over e.symm
      (by rw [Iso.symm_hom, ← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]) hWlft
  · exact isQuasiCompactHom_of_iso e he hWqc

/-- **The 2-fibre product over the stack of prestable curves is separated Deligne-Mumford
of finite type.** For two separated finite-type Deligne-Mumford stacks over `ℂ` equipped with
maps to the stack of prestable curves of a curve model, their 2-fibre product over that stack
is again separated Deligne-Mumford of finite type over `ℂ`. -/
@[blueprint "HodgeAtoms.Stack.PrestableTheory.CurveModel.isSeparatedDMFiniteType_twoFibreProduct"]
theorem PrestableTheory.CurveModel.isSeparatedDMFiniteType_twoFibreProduct
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel)
    {X X' : StackOver (Spec (.of ℂ))} (hX : IsSeparatedDMFiniteType X)
    (hX' : IsSeparatedDMFiniteType X') (x : StackOver.Hom X T.base)
    (x' : StackOver.Hom X' T.base) :
    IsSeparatedDMFiniteType (StackOver.twoFibreProduct x x') := by
  have hBalg : IsAlgebraicStack T.B := μ.isAlgebraicStack_base
  have hWalg := twoFibreProduct_isAlgebraicStack x.left x'.left hX.1.isAlgebraicStack
    hBalg hX'.1.isAlgebraicStack
  obtain ⟨UppO, uppO, hUppAff, hUppLFT, huppE, huppS⟩ :=
    exists_affine_etale_atlas X hX.1 hX.2.2
  obtain ⟨UqqO, uqqO, hUqqAff, hUqqLFT, huqqE, huqqS⟩ :=
    exists_affine_etale_atlas X' hX'.1 hX'.2.2
  have : IsAffine UppO.left := hUppAff
  have : IsAffine UqqO.left := hUqqAff
  have : LocallyOfFiniteType UppO.hom := hUppLFT
  have : LocallyOfFiniteType UqqO.hom := hUqqLFT
  let upp : StackInGroupoids.Hom (schemeStack UppO.left) X.X := uppO.left
  let uqq : StackInGroupoids.Hom (schemeStack UqqO.left) X'.X := uqqO.left
  have hsm : ∀ {T U Q : Scheme.{0}} (g : T ⟶ U) (w : Q ⟶ T),
      ((HodgeAtoms.schemeStackMap g).app ⟨op Q⟩).toFunctor.obj (StacksBridge.mapObj w) =
        StacksBridge.mapObj (w ≫ g) := by
    intro T U Q g w
    rw [StacksBridge.mapObj_eq, StacksBridge.mapObj_eq, HodgeAtoms.schemeStackMap_def]
    rfl
  have hupp : ∀ (Q : Scheme.{0}) (n : Q ⟶ UppO.left),
      X.str ((upp.app ⟨op Q⟩).toFunctor.obj (StacksBridge.mapObj n)) =
        n ≫ UppO.hom := by
    intro Q n
    refine (uppO.str_app Q (StacksBridge.mapObj n)).trans ?_
    change pt (yoneda.obj (Spec (CommRingCat.of ℂ)))
      (((HodgeAtoms.schemeStackMap UppO.hom).app ⟨op Q⟩).toFunctor.obj
        (StacksBridge.mapObj n)) = n ≫ UppO.hom
    rw [hsm, StacksBridge.mapObj_eq]
    rfl
  have huqq : ∀ (Q : Scheme.{0}) (n : Q ⟶ UqqO.left),
      X'.str ((uqq.app ⟨op Q⟩).toFunctor.obj (StacksBridge.mapObj n)) =
        n ≫ UqqO.hom := by
    intro Q n
    refine (uqqO.str_app Q (StacksBridge.mapObj n)).trans ?_
    change pt (yoneda.obj (Spec (CommRingCat.of ℂ)))
      (((HodgeAtoms.schemeStackMap UqqO.hom).app ⟨op Q⟩).toFunctor.obj
        (StacksBridge.mapObj n)) = n ≫ UqqO.hom
    rw [hsm, StacksBridge.mapObj_eq]
    rfl
  obtain ⟨Rpq, U₀, a₀, hU₀, ha₀e, ha₀s, ha₀lft⟩ :=
    exists_spaceRep_affine_etale_atlas_of_isomSpace T.base hBalg UppO.hom UqqO.hom
      (upp.vcomp x.left) (uqq.vcomp x'.left)
      (fun Q n => (x.str_app Q _).trans (hupp Q n))
      (fun Q n => (x'.str_app Q _).trans (huqq Q n))
      (fun P a b h R => by
        obtain ⟨_, hl, hq⟩ := μ.isSeparatedHom_isomToBase_base P a b h R
        exact ⟨hq, hl⟩)
  obtain ⟨hw₀E, hw₀S⟩ := etalePresentation_representable
    (⟨U₀, a₀, ⟨ha₀e, ha₀s⟩⟩ : EtalePresentation Rpq.space)
  let w₀ := Pseudofunctor.ofPresheafMap.{1} a₀
  obtain ⟨cq, -, hcq_snd, hcE, hcS⟩ := twoFibreProduct_atlasComparison x.left x'.left
    upp uqq huppE huppS huqqE huqqS Rpq
  have hEtRepW : IsRepresentableWith (HoldsViaSome @Etale) (w₀.vcomp cq) :=
    compositionRepresentableEtale w₀ cq hw₀E hcE
  have hSurjRepW : IsRepresentableWith (HoldsViaSome @Surjective) (w₀.vcomp cq) :=
    compositionRepresentableSurjective w₀ cq hw₀E hw₀S hcS
  have hSmoothRepW : IsRepresentableWith (HoldsViaSome @Smooth) (w₀.vcomp cq) :=
    ⟨hEtRepW.1, hEtRepW.2.1, fun T t => by
      obtain ⟨R, π, hπ⟩ := hEtRepW.2.2 T t
      exact ⟨R, π, inferInstance⟩⟩
  refine ⟨⟨hWalg, U₀, w₀.vcomp cq, hEtRepW, hSurjRepW⟩, ?_, ?_⟩
  · refine ⟨hWalg, ?_⟩
    exact product_separated_dm_stack_separated_of_isom_separated x x' hX.2.1 hBalg
      (fun U a b h R => (μ.isSeparatedHom_isomToBase_base U a b h R).1) hX'.2.1
  · rw [dmFiniteTypeProperStacks_isFiniteTypeStack_iff]
    let W := StackOver.twoFibreProduct x x'
    let A : SmoothAtlas W.X.toSchPseudofunctor :=
      { U := U₀
        map := w₀.vcomp cq
        isSmooth := hSmoothRepW
        isSurjective := hSurjRepW }
    have hA : W.atlasStr A = yoneda.preimage (a₀ ≫ Rpq.toBase) ≫ UqqO.hom := by
      let x₀ : (schemeStack U₀).toSchPseudofunctor.obj (.mk (op U₀)) := StacksBridge.mapObj (𝟙 U₀)
      have h0 : W.atlasStr A = W.str (((w₀.vcomp cq).app (.mk (op U₀))).toFunctor.obj x₀) := by
        show W.str (((w₀.vcomp cq).app (.mk (op U₀))).toFunctor.obj ⟨⟨𝟙 U₀⟩⟩) = _
        rw [show x₀ = ⟨⟨𝟙 U₀⟩⟩ from StacksBridge.mapObj_eq _]
      set y := ((w₀.vcomp cq).app (.mk (op U₀))).toFunctor.obj x₀ with hy
      have h1 : W.str y = T.base.str ((x.left.app (.mk (op U₀))).toFunctor.obj y.fst) :=
        (x.str_app U₀ y.fst).symm
      have h2 : T.base.str ((x.left.app (.mk (op U₀))).toFunctor.obj y.fst) =
          T.base.str ((x'.left.app (.mk (op U₀))).toFunctor.obj y.snd) :=
        hom_eq (yoneda.obj (Spec (CommRingCat.of ℂ)))
          ((T.base.toBase.app (.mk (op U₀))).toFunctor.map y.iso.hom)
      obtain ⟨e₂⟩ := hcq_snd
      have h3 : X'.str y.snd =
          X'.str ((uqq.app (.mk (op U₀))).toFunctor.obj
            ((Rpq.equiv (op U₀)).obj ((w₀.app (.mk (op U₀))).toFunctor.obj x₀)).snd) :=
        hom_eq (yoneda.obj (Spec (CommRingCat.of ℂ)))
          ((X'.toBase.app (.mk (op U₀))).toFunctor.map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₂ (.mk (op U₀)))).hom.app
              ((w₀.app (.mk (op U₀))).toFunctor.obj x₀)))
      have h4 : (w₀.app (.mk (op U₀))).toFunctor.obj x₀ =
          ⟨⟨a₀.app (op U₀) (𝟙 U₀)⟩⟩ := by
        rw [show x₀ = ⟨⟨𝟙 U₀⟩⟩ from StacksBridge.mapObj_eq _]
        rfl
      have h5 : ((Rpq.equiv (op U₀)).obj ((w₀.app (.mk (op U₀))).toFunctor.obj x₀)).snd =
          StacksBridge.mapObj (yoneda.preimage (a₀ ≫ Rpq.toBase)) := by
        rw [h4]
        refine (Rpq.objOf_snd (a₀.app (op U₀) (𝟙 U₀))).trans ?_
        rw [StacksBridge.mapObj_eq]
        apply ULift.ext
        apply Discrete.ext
        have hn := ConcreteCategory.congr_hom
          (NatTrans.congr_app (CategoryTheory.yoneda.map_preimage (a₀ ≫ Rpq.toBase)) (op U₀)) (𝟙 U₀)
        have hid : 𝟙 U₀ ≫ CategoryTheory.yoneda.preimage (a₀ ≫ Rpq.toBase) =
            CategoryTheory.yoneda.preimage (a₀ ≫ Rpq.toBase) := Category.id_comp _
        exact (objEquiv_schemePt _).trans (hn.symm.trans hid)
      rw [h0, h1, h2, x'.str_app, h3, h5]
      exact huqq _ _
    have : IsAffine A.U := hU₀
    have : IsAffineHom (W.atlasStr A) := isAffineHom_of_isAffine _
    have : LocallyOfFiniteType (yoneda.preimage (a₀ ≫ Rpq.toBase)) := ha₀lft
    refine ⟨hWalg, A, inferInstance, ?_⟩
    rw [hA]
    infer_instance

/-- **A faithful map to the stack of prestable curves from a separated Deligne-Mumford stack
is representable with separated projections.** -/
@[blueprint "HodgeAtoms.Stack.PrestableTheory.CurveModel.isRepresentableWith_isSeparatedHom_left"]
theorem PrestableTheory.CurveModel.isRepresentableWith_isSeparatedHom_left
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {T : PrestableTheory Y n β} (μ : T.CurveModel)
    {X : StackOver (Spec (.of ℂ))} (hX : IsDeligneMumford X.X)
    (hs : dmFiniteTypeProperStacks.IsSeparatedStack X) (x : StackOver.Hom X T.base)
    (hf : ∀ S : Scheme.{0}, (x.left.app ⟨op S⟩).toFunctor.Faithful) :
    IsRepresentableWith IsSeparatedHom x.left := by
  have hBalg : IsAlgebraicStack T.B := μ.isAlgebraicStack_base
  have hrep : IsRepresentableWith (fun _ _ _ => True) x.left :=
    isRepresentableWith_of_faithful x.left hX hBalg (fun b => hf b.unop)
  refine ⟨X.X.isGroupoid, T.B.isGroupoid, fun T₀ t => ?_⟩
  obtain ⟨R, -⟩ := hrep.2.2 T₀ t
  refine ⟨R, ?_⟩
  have hsep : IsSeparatedHom R.toBase := by
    obtain ⟨eA, eB, hcompat⟩ := relativeStackDiagonal_projectionIsos x
    have hδ : IsProperStack (relativeStackDiagonal.{0, 1} x.left) := by
      refine ⟨X.X.isGroupoid, twoFibreProduct_isGroupoid.{0, 1} x.left x.left
        X.X.isGroupoid X.X.isGroupoid, fun T₀ t => ?_⟩
      obtain ⟨Rδ, S, U, m, s, i, hS, hm, hssec, hpb⟩ :=
        relativeDiagonalTest_isomPullback hX.isAlgebraicStack hBalg x.left
          (relativeStackDiagonal.{0, 1} x.left) eA eB hcompat T₀ t
      let c := (t.app (.mk (op T₀))).toFunctor.obj
        (show ULift.{0 + 1} (Discrete (T₀ ⟶ T₀)) from ⟨⟨𝟙 T₀⟩⟩)
      have hbaseY : T.base.str ((x.left.app (.mk (op T₀))).toFunctor.obj c.fst) =
          T.base.str ((x.left.app (.mk (op T₀))).toFunctor.obj c.snd) :=
        hom_eq (yoneda.obj (Spec (.of ℂ)))
          ((T.base.toBase.app (.mk (op T₀))).toFunctor.map c.iso.hom)
      have hsepU : IsSeparatedHom U.isomToBase :=
        (μ.isSeparatedHom_isomToBase_base T₀ _ _ hbaseY U).1
      let P : MorphismProperty SchemePresheaf.{0} := MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
      have : P.IsStableUnderBaseChange :=
        MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @AlgebraicGeometry.IsClosedImmersion
      have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
      have hgraph := P.of_isPullback (pullback_lift_diagonal_isPullback s U.isomToBase) ((isSeparatedHom_iff _).mp hsepU)
      have : IsIso (s ≫ U.isomToBase) := by rw [hssec]; infer_instance
      have hsection : P s := by
        rw [← pullback.lift_snd (𝟙 _) s (Category.id_comp (s ≫ U.isomToBase)),
          P.cancel_right_of_respectsIso]
        exact hgraph
      have hi : P i := P.of_isPullback hpb.flip hsection
      have hqi : i ≫ S.isomToBase = Rδ.toBase :=
        (congrArg (i ≫ ·) hm.symm).trans
          ((Category.assoc i m U.isomToBase).symm.trans
            ((congrArg (· ≫ U.isomToBase) hpb.w).trans
              ((Category.assoc Rδ.toBase s U.isomToBase).trans
                ((congrArg (Rδ.toBase ≫ ·) hssec).trans (Category.comp_id _)))))
      have hbaseX : X.str c.fst = X.str c.snd := by
        rw [← x.str_app T₀ c.fst, ← x.str_app T₀ c.snd]
        exact hom_eq (yoneda.obj (Spec (.of ℂ)))
          ((T.base.toBase.app (.mk (op T₀))).toFunctor.map c.iso.hom)
      refine ⟨Rδ, hqi ▸ ?_⟩
      exact isProperHom_comp_closedImmersion i S.isomToBase Rδ.isAlgebraicSpace hS hi
        (hs.2 T₀ _ _ hbaseX S)
    exact isSeparatedHom_toBase_of_isProperStack_relativeDiagonal x
      (relativeStackDiagonal.{0, 1} x.left) eA eB hcompat hδ R
  exact hsep

end HodgeAtoms.Stack
