module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.bundle_pullback_map_iso
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible.general.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.scheme_deformation_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.l2Bridge
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.etale_covers
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.section_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartMorphism.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.atlas_cover
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.small_chart_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-!
# Compatible étale charts and universal section comparison

Builds compatible étale closed base-change charts `B₁ ⟶ B ⟶ A` over a smooth Cartesian square,
proves the universal section comparison at the atlas point `schemePointObject cB₁`, and descends
it to all test points of the zero fibre.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Constructs compatible étale closed base-change charts `B` of `w`, `A` (smooth) of `f`, and an
étale surjective chart `B₁` of `w₁` mapping smoothly to `B` over `(q, p)` and compatibly to `A`
over `(pW₁, pZ₁)`. -/
theorem exists_compatible_etale_charts
    {K : Type u} [Field K]
    {W Z W₁ Z₁ : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    (hZ : IsSeparatedDMFiniteType Z)
    (hw : IsClosedImmersion w.left) (hw₁ : IsClosedImmersion w₁.left)
    {F₀ X₀ : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F₀ X₀}
    {pW : StackInGroupoids.Hom W.X F₀} {pZ : StackInGroupoids.Hom Z.X X₀}
    {cell : (show W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW) ≫
        (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ)}
    (hbase : IsTwoCartesian pW w.left f pZ)
    (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ)
    (p : StackOver.Hom Z₁ Z) (q : StackOver.Hom W₁ W)
    {sq : (show W₁.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor from q.left) ≫
        (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≅
      (show W₁.X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor from w₁.left) ≫
        (show Z₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from p.left)}
    (hsq : IsTwoCartesian q.left w₁.left w.left p.left)
    (hps : IsRepresentableWith (HoldsViaSome @Smooth) p.left)
    {pW₁ : StackInGroupoids.Hom W₁.X F₀} {pZ₁ : StackInGroupoids.Hom Z₁.X X₀}
    {cell₁ : (show W₁.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW₁) ≫
        (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f) ≅
      (show W₁.X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor from w₁.left) ≫
        (show Z₁.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ₁)}
    (α : (show W₁.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from (q.left.vcomp pW)) ≅
      (show W₁.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW₁))
    (β : (show Z₁.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from (p.left.vcomp pZ)) ≅
      (show Z₁.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ₁))
    (hcell : cell₁.hom =
      (α.inv ▷ (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f)) ≫
        (α_ _ _ _).hom ≫
        ((show W₁.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor from q.left) ◁ cell.hom) ≫
        (α_ _ _ _).inv ≫
        (sq.hom ▷ (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ)) ≫
        (α_ _ _ _).hom ≫
        ((show W₁.X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor from w₁.left) ◁ β.hom)) :
    ∃ (B : ClosedBaseChangeChart w.left)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) B.t)
      (j : StackInGroupoids.Hom (schemeStack B.u.base) W.X)
      (_ : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber)
      (A : ClosedBaseChangeChart f)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
      (a_BA : (map pW).obj B.u ⟶ A.u)
      (b_BA : (map pZ).obj (schemePointObject B.t) ⟶ schemePointObject A.t)
      (_ : (map f).map a_BA ≫ A.arrow =
        squareCellComponent pW f w.left pZ cell B.u ≫ (map pZ).map B.arrow ≫ b_BA)
      (_ : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a_BA.base)
        (show B.T ⟶ A.T from b_BA.base) A.immersion)
      (B₁ : ClosedBaseChangeChart w₁.left)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) B₁.t)
      (j₁ : StackInGroupoids.Hom (schemeStack B₁.u.base) W₁.X)
      (_ : (j₁.app ⟨op B₁.u.base⟩).toFunctor.obj ⟨⟨𝟙 B₁.u.base⟩⟩ = B₁.u.fiber)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) j₁)
      (_ : IsRepresentableWith (HoldsViaSome @Surjective) j₁)
      (gW : (map q.left).obj B₁.u ⟶ B.u)
      (gZ : (map p.left).obj (schemePointObject B₁.t) ⟶ schemePointObject B.t),
      Flat (show B₁.T ⟶ B.T from gZ.base) ∧
      ((map w.left).map gW ≫ B.arrow =
        squareCellComponent q.left w.left w₁.left p.left sq B₁.u ≫
          (map p.left).map B₁.arrow ≫ gZ) ∧
      ∃ (_ : IsPullback B₁.immersion (show B₁.u.base ⟶ B.u.base from gW.base)
          (show B₁.T ⟶ B.T from gZ.base) B.immersion)
        (a₁ : (map pW₁).obj B₁.u ⟶ A.u)
        (b₁ : (map pZ₁).obj (schemePointObject B₁.t) ⟶ schemePointObject A.t),
        a₁ = (coGrothendieckMapIso α).inv.app B₁.u ≫ (map pW).map gW ≫ a_BA ∧
        (show B₁.T ⟶ A.T from b₁.base) = (show B₁.T ⟶ B.T from gZ.base) ≫ b_BA.base ∧
        (map f).map a₁ ≫ A.arrow =
          squareCellComponent pW₁ f w₁.left pZ₁ cell₁ B₁.u ≫ (map pZ₁).map B₁.arrow ≫ b₁ ∧
        IsPullback B₁.immersion (show B₁.u.base ⟶ A.u.base from a₁.base)
          (show B₁.T ⟶ A.T from b₁.base) A.immersion := by
  -- Step 1: étale atlas of Z giving B and smooth chart A of f
  obtain ⟨T, t₀, ht₀, hs₀⟩ := hZ.1.exists_etale_atlas
  obtain ⟨U, i, j, hi, hT⟩ := exists_scheme_closed_chart w.left hw t₀
  obtain ⟨c₀, hc₀, hc₀t⟩ := hT.exists_terminal_arrow
  have hcl : AlgebraicGeometry.IsClosedImmersion (show U ⟶ T from c₀.base) := hc₀ ▸ hi
  let B : ClosedBaseChangeChart w.left :=
    { T := T, t := t₀, u := schemePointObject j, arrow := c₀, closed := hcl, cartesian := hc₀t }
  have hsmoothB : ∀ (t : StackInGroupoids.Hom (schemeStack B.T) Z.X)
      (m : schemePointObject t₀ ⟶ schemePointObject t),
      m.base = 𝟙 _ → IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp pZ) := by
    intro t m hm
    obtain ⟨m', hm', -⟩ := StackBigFlatSite.factor_over Z.X.toSchPseudofunctor Z.X.isGroupoid
      (𝟙 (schemePointObject t)) m (𝟙 _) ((congrArg (𝟙 _ ≫ ·) hm).trans (Category.id_comp _))
    obtain ⟨e⟩ := nonempty_iso_of_schemePointObject_arrow t t₀ m' (𝟙 T) hm'
    have ht : IsRepresentableWith (HoldsViaSome @Etale) t := by
      let hid : @Iso ((schemeStack T).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory t₀ ((schemeStackMap (𝟙 T)).vcomp t₀) :=
        (Bicategory.leftUnitor
            (show (schemeStack T).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from t₀)).symm ≪≫
          @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack T).toSchPseudofunctor
            (schemeStack T).toSchPseudofunctor Z.X.toSchPseudofunctor
            (𝟙 (schemeStack T).toSchPseudofunctor) (schemeStackMap (𝟙 T))
            (@eqToIso ((schemeStack T).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
              Pseudofunctor.StrongTrans.homCategory
              (𝟙 (schemeStack T).toSchPseudofunctor) (schemeStackMap (𝟙 T))
              schemeStackMap_id_eq.symm) t₀
      exact isRepresentableWith_of_iso (hid ≪≫ e) ht₀
    exact compositionRepresentableEtaleSmooth t pZ ht hpZ
  obtain ⟨A, hA, a_BA, a_BA', b_BA, b_BA', haa', hbb', hb'b, ha'a, hab_BA⟩ :=
    exists_closedBaseChangeChart_of_square cell hbase hw (p := schemePointObject t₀) B.arrow hc₀t
      hsmoothB
  have ha_iso : IsIso (show B.u.base ⟶ A.u.base from a_BA.base) :=
    ⟨a_BA'.base, congrArg (fun k => k.base) haa', congrArg (fun k => k.base) ha'a⟩
  have hb_iso : IsIso (show B.T ⟶ A.T from b_BA.base) :=
    ⟨b_BA'.base, congrArg (fun k => k.base) hbb', congrArg (fun k => k.base) hb'b⟩
  have hcb : B.immersion ≫ (show B.T ⟶ A.T from b_BA.base) =
      (show B.u.base ⟶ A.u.base from a_BA.base) ≫ A.immersion := by
    have h := congrArg (fun k => k.base) hab_BA
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      squareCellComponent_base, Category.id_comp] at h
    exact h.symm
  have sq_BA : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a_BA.base)
      (show B.T ⟶ A.T from b_BA.base) A.immersion :=
    IsPullback.of_vert_isIso ⟨hcb⟩
  -- Step 2: smooth base change of B.t along p.left giving étale surjective t₁ and smooth gZ
  obtain ⟨R, π, hπ⟩ := ((isRepresentableWith_iff _).mp hps).2.2 B.T B.t
  let V : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
  let p₀ : StackInGroupoids.Hom (schemeStack π.U) (ofAlgSpace V) :=
    HodgeAtoms.Stack.ofPresheafHom π.a
  have hp₀ := atlas_isRepresentable_public V π.a π.isEtaleAtlas
  let eR := R.bicategoricalEquivalence
  have hpE := (isRepresentableWith_vcomp_equivalence_hom_iff _ eR p₀).1 hp₀.1
  have hpS := (isRepresentableWith_vcomp_equivalence_hom_iff _ eR p₀).1 hp₀.2
  let pP : StackInGroupoids.Hom (schemeStack π.U) (twoFibreProductStack p.left B.t) := p₀.vcomp eR.hom
  let fst : StackInGroupoids.Hom (twoFibreProductStack p.left B.t) Z₁.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left B.t
  let snd : StackInGroupoids.Hom (twoFibreProductStack p.left B.t) (schemeStack B.T) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left B.t
  let t₁ : StackInGroupoids.Hom (schemeStack π.U) Z₁.X := pP.vcomp fst
  have ht₁_et : IsRepresentableWith (HoldsViaSome @Etale) t₁ :=
    compositionRepresentableEtale pP fst hpE
      (isRepresentableEtale_twoFiberProduct_fst ht₀ Z₁.X.isGroupoid p.left)
  have ht₁_surj : IsRepresentableWith (HoldsViaSome @Surjective) t₁ :=
    compositionRepresentableSurjective pP fst hpE hpS
      (twoFiberProductFst_isRepresentableWith_gen p.left B.t Z₁.X.isGroupoid
        (schemeStack B.T).isGroupoid hs₀)
  obtain ⟨r_sch, hr_sch, -⟩ := schemeStackHom_representation (pP.vcomp snd)
  have hr_smooth : Smooth r_sch := by
    have h1 : homOfStrongTrans (pP.vcomp snd) = π.a ≫ R.toBase := by
      ext d x
      exact (R.toBase_app d (π.a.app d x)).symm
    have h2 : yoneda.map r_sch = π.a ≫ R.toBase := by
      rw [← h1, hr_sch]; ext d x; rfl
    have h3 : yoneda.preimage (π.a ≫ R.toBase) = r_sch := by
      rw [← h2, Functor.preimage_map]
    exact h3 ▸ hπ
  have hr_flat : Flat r_sch := inferInstance
  obtain ⟨θ_PB⟩ := (stackTwoFibreProductCartesianCell_isTwoCartesian p.left B.t).twoCell
  let eZ : @Iso ((schemeStack π.U).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (t₁.vcomp p.left) ((schemeStackMap r_sch).vcomp B.t) :=
    eqToIso (strongTrans_vcomp_assoc pP fst p.left) ≪≫
      @Bicategory.whiskerLeftIso SchPseudofunctor _ (schemeStack π.U).toSchPseudofunctor
        (twoFibreProductStack p.left B.t).toSchPseudofunctor Z.X.toSchPseudofunctor pP _ _ θ_PB ≪≫
      eqToIso (strongTrans_vcomp_assoc pP snd B.t).symm ≪≫
      @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack π.U).toSchPseudofunctor
        (schemeStack B.T).toSchPseudofunctor Z.X.toSchPseudofunctor _ _ (eqToIso hr_sch) B.t
  let pt : ∀ (P : Scheme.{u}), (schemeStack P).toSchPseudofunctor.CoGrothendieck :=
    fun P => ⟨P, show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩⟩
  let gZ : (map p.left).obj (schemePointObject t₁) ⟶ schemePointObject B.t :=
    (coGrothendieckMapIso eZ).hom.app (pt π.U) ≫ evalArrow B.t r_sch
  have hgZ_base : (show π.U ⟶ B.T from gZ.base) = r_sch := by
    simp only [gZ, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      coGrothendieckMapIso_hom_app, Pseudofunctor.CoGrothendieck.ι_map_base, evalArrow_base]
    exact Category.id_comp r_sch
  have hgZ_flat : Flat (show π.U ⟶ B.T from gZ.base) := hgZ_base.symm ▸ hr_flat
  -- Step 3: closed base change B₁ of w₁ along t₁, arrow gW, and Cartesian square sqB
  obtain ⟨U₁, i₁, j₁, hi₁, hT₁⟩ := exists_scheme_closed_chart w₁.left hw₁ t₁
  obtain ⟨c₁, hc₁, hc₁t⟩ := hT₁.exists_terminal_arrow
  have hcl₁ : AlgebraicGeometry.IsClosedImmersion (show U₁ ⟶ π.U from c₁.base) := hc₁ ▸ hi₁
  let B₁ : ClosedBaseChangeChart w₁.left :=
    { T := π.U, t := t₁, u := schemePointObject j₁, arrow := c₁, closed := hcl₁, cartesian := hc₁t }
  have hj₁_et : IsRepresentableWith (HoldsViaSome @Etale) j₁ :=
    isRepresentableWith_fst_of_isTwoCartesian hT₁ ht₁_et
  have hj₁_surj : IsRepresentableWith (HoldsViaSome @Surjective) j₁ :=
    isRepresentableWith_fst_of_isTwoCartesian hT₁ ht₁_surj
  obtain ⟨gW, hg_comm, -⟩ := (terminal_arrow_iff B.arrow).1 B.cartesian ((map q.left).obj B₁.u)
    (squareCellComponent q.left w.left w₁.left p.left sq B₁.u ≫ (map p.left).map B₁.arrow ≫ gZ)
  -- Prove sqB via pasting hsq with hT₁ and applying isPullback_of_terminal_arrows
  have hs_paste := isTwoCartesian_paste_left hsq hT₁ rfl rfl
  obtain ⟨c_p, hc_pb, hc_pt⟩ := hs_paste.exists_terminal_arrow
  let c_mid : (map w.left).obj ((map q.left).obj B₁.u) ⟶ (map p.left).obj (schemePointObject B₁.t) :=
    squareCellComponent q.left w.left w₁.left p.left sq B₁.u ≫ (map p.left).map B₁.arrow
  have hc_mid_base : c_mid.base = B₁.immersion := by
    simp only [c_mid, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      squareCellComponent_base, Category.id_comp]
    rfl
  have : AlgebraicGeometry.IsClosedImmersion c_mid.base :=
    hc_mid_base.symm ▸ B₁.closed
  have : Mono c_mid.base := inferInstance
  have hc_mid_term : Nonempty (IsTerminal (CostructuredArrow.mk c_mid)) :=
    terminal_arrow_of_base_eq (ν := w.left) (a := schemePointObject (j₁.vcomp q.left))
      (d := (map q.left).obj B₁.u) (t := (map p.left).obj (schemePointObject B₁.t))
      c_p hc_pt c_mid (Iso.refl _)
      (((hc_pb.trans hc₁.symm).trans hc_mid_base.symm).trans (Category.id_comp _).symm)
  have sqB_raw : IsPullback gW.base c_mid.base B.immersion gZ.base :=
    isPullback_of_terminal_arrows B.arrow B.cartesian c_mid hc_mid_term gZ gW
      (by simpa [c_mid, Category.assoc] using hg_comm.symm)
  have sqB : IsPullback B₁.immersion (show B₁.u.base ⟶ B.u.base from gW.base)
      (show B₁.T ⟶ B.T from gZ.base) B.immersion := by
    have h := sqB_raw.flip
    rwa [hc_mid_base] at h
  -- Step 4: composite arrows a₁, b₁ into A, commuting equation hab₁, and pullback sq₁
  let a₁ : (map pW₁).obj B₁.u ⟶ A.u :=
    (coGrothendieckMapIso α).inv.app B₁.u ≫ (map pW).map gW ≫ a_BA
  let b₁ : (map pZ₁).obj (schemePointObject B₁.t) ⟶ schemePointObject A.t :=
    (coGrothendieckMapIso β).inv.app (schemePointObject B₁.t) ≫ (map pZ).map gZ ≫ b_BA
  have ha₁_base : (show B₁.u.base ⟶ A.u.base from a₁.base) = gW.base ≫ a_BA.base := by
    have hαb : ((coGrothendieckMapIso α).inv.app B₁.u).base = 𝟙 B₁.u.base := by
      have h1 := congrArg (fun k => k.base) ((coGrothendieckMapIso α).hom_inv_id_app B₁.u)
      rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, coGrothendieckMapIso_hom_app,
        Pseudofunctor.CoGrothendieck.ι_map_base] at h1
      exact (Category.id_comp _).symm.trans h1
    change ((coGrothendieckMapIso α).inv.app B₁.u).base ≫ gW.base ≫ a_BA.base = _
    rw [hαb]
    exact Category.id_comp _
  have hb₁_base : (show B₁.T ⟶ A.T from b₁.base) = gZ.base ≫ b_BA.base := by
    have hβb : ((coGrothendieckMapIso β).inv.app (schemePointObject B₁.t)).base = 𝟙 B₁.T := by
      have h1 := congrArg (fun k => k.base)
        ((coGrothendieckMapIso β).hom_inv_id_app (schemePointObject B₁.t))
      rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, coGrothendieckMapIso_hom_app,
        Pseudofunctor.CoGrothendieck.ι_map_base] at h1
      exact (Category.id_comp _).symm.trans h1
    change ((coGrothendieckMapIso β).inv.app (schemePointObject B₁.t)).base ≫ gZ.base ≫ b_BA.base = _
    rw [hβb]
    exact Category.id_comp _
  have sq₁ : IsPullback B₁.immersion (show B₁.u.base ⟶ A.u.base from a₁.base)
      (show B₁.T ⟶ A.T from b₁.base) A.immersion := by
    rw [ha₁_base, hb₁_base]
    exact sqB.paste_vert sq_BA
  -- Prove hab₁ from hcell, hab_BA, hg_comm and naturality
  have hab₁ : (map f).map a₁ ≫ A.arrow =
      squareCellComponent pW₁ f w₁.left pZ₁ cell₁ B₁.u ≫ (map pZ₁).map B₁.arrow ≫ b₁ := by
    have hsqComp_eq : ∀ {C₁ C₂ C₃ C₄ : StackInGroupoids.{u}}
        (f1 : C₁.toSchPseudofunctor ⟶ C₂.toSchPseudofunctor)
        (f2 : C₂.toSchPseudofunctor ⟶ C₃.toSchPseudofunctor)
        (f3 : C₁.toSchPseudofunctor ⟶ C₄.toSchPseudofunctor)
        (f4 : C₄.toSchPseudofunctor ⟶ C₃.toSchPseudofunctor)
        (c : f1 ≫ f2 ≅ f3 ≫ f4) (x : C₁.toSchPseudofunctor.CoGrothendieck),
        squareCellComponent f1 f2 f3 f4 c x =
          (ι C₃.toSchPseudofunctor x.base).map ((c.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) := by
      intro C₁ C₂ C₃ C₄ f1 f2 f3 f4 c x
      dsimp only [squareCellComponent, totalModificationComponent]
      have hL : (Pseudofunctor.CoGrothendieck.mapCompIso f1 f2).inv.app x = 𝟙 _ := rfl
      have hR : (Pseudofunctor.CoGrothendieck.mapCompIso f3 f4).hom.app x = 𝟙 _ := rfl
      rw [hL, hR]
      erw [Category.id_comp, Category.comp_id]
      rw [Functor.mapIso_hom, Iso.app_hom, Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_hom]
    have hcell_pt : squareCellComponent pW₁ f w₁.left pZ₁ cell₁ B₁.u =
        (map f).map ((coGrothendieckMapIso α).inv.app B₁.u) ≫
        squareCellComponent pW f w.left pZ cell ((map q.left).obj B₁.u) ≫
        (map pZ).map (squareCellComponent q.left w.left w₁.left p.left sq B₁.u) ≫
        (coGrothendieckMapIso β).hom.app ((map w₁.left).obj B₁.u) := by
      rw [hsqComp_eq, hsqComp_eq, hsqComp_eq]
      have hα_inv : (coGrothendieckMapIso α).inv.app B₁.u =
          (ι F₀.toSchPseudofunctor B₁.u.base).map
            ((α.inv.as.app ⟨op B₁.u.base⟩).toNatTrans.app B₁.u.fiber) := by
        have hc : (coGrothendieckMapIso α).hom.app B₁.u ≫
            (ι F₀.toSchPseudofunctor B₁.u.base).map
              ((α.inv.as.app ⟨op B₁.u.base⟩).toNatTrans.app B₁.u.fiber) = 𝟙 _ := by
          rw [coGrothendieckMapIso_hom_app, ← Functor.map_comp]
          have h := congrArg (fun m => (m.as.app ⟨op B₁.u.base⟩).toNatTrans.app B₁.u.fiber)
            α.hom_inv_id
          rw [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
            CategoryTheory.Cat.Hom.toNatTrans_comp] at h
          simp only [CategoryTheory.NatTrans.comp_app] at h
          rw [h, Pseudofunctor.StrongTrans.homCategory_id_as_app,
            CategoryTheory.Cat.Hom₂.id_app, CategoryTheory.Functor.map_id]
          rfl
        have h2 := congrArg ((coGrothendieckMapIso α).inv.app B₁.u ≫ ·) hc
        rw [← Category.assoc, (coGrothendieckMapIso α).inv_hom_id_app B₁.u, Category.id_comp,
          Category.comp_id] at h2
        exact h2.symm
      rw [hα_inv, coGrothendieckMapIso_hom_app,
        Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
      erw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
      change (ι X₀.toSchPseudofunctor B₁.u.base).map _ =
        (ι X₀.toSchPseudofunctor B₁.u.base).map _ ≫
        (ι X₀.toSchPseudofunctor B₁.u.base).map _ ≫
        (ι X₀.toSchPseudofunctor B₁.u.base).map _ ≫
        (ι X₀.toSchPseudofunctor B₁.u.base).map _
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      have hc := congrArg (fun m => (m.as.app ⟨op B₁.u.base⟩).toNatTrans.app B₁.u.fiber) hcell
      refine hc.trans ?_
      change ((f.app ⟨op B₁.u.base⟩).toFunctor.map
          ((α.inv.as.app ⟨op B₁.u.base⟩).toNatTrans.app B₁.u.fiber)) ≫
        𝟙 _ ≫
        ((cell.hom.as.app ⟨op B₁.u.base⟩).toNatTrans.app
          ((q.left.app ⟨op B₁.u.base⟩).toFunctor.obj B₁.u.fiber)) ≫
        𝟙 _ ≫
        ((pZ.app ⟨op B₁.u.base⟩).toFunctor.map
          ((sq.hom.as.app ⟨op B₁.u.base⟩).toNatTrans.app B₁.u.fiber)) ≫
        𝟙 _ ≫
        ((β.hom.as.app ⟨op B₁.u.base⟩).toNatTrans.app
          ((w₁.left.app ⟨op B₁.u.base⟩).toFunctor.obj B₁.u.fiber)) = _
      simp only [Category.id_comp]
      rfl
    -- Now chase both sides!
    dsimp only [a₁, b₁]
    rw [hcell_pt]
    simp only [Functor.map_comp, Category.assoc]
    congr 1
    -- Naturality of β along B₁.arrow cancels β.hom with β.inv
    have hβ_nat : (coGrothendieckMapIso β).hom.app ((map w₁.left).obj B₁.u) ≫
        (map pZ₁).map B₁.arrow =
        (map (p.left.vcomp pZ)).map B₁.arrow ≫
          (coGrothendieckMapIso β).hom.app (schemePointObject B₁.t) :=
      ((coGrothendieckMapIso β).hom.naturality B₁.arrow).symm
    have hβ_comp : (map (p.left.vcomp pZ)).map B₁.arrow =
        (map pZ).map ((map p.left).map B₁.arrow) := by
      have aux : ∀ {F G : Z₁.X.toSchPseudofunctor.CoGrothendieck ⥤ X₀.toSchPseudofunctor.CoGrothendieck}
          (h : F = G), HEq (F.map B₁.arrow) (G.map B₁.arrow) := fun h => by subst h; rfl
      exact eq_of_heq (aux (Pseudofunctor.CoGrothendieck.map_comp_eq p.left pZ))
    rw [← Category.assoc ((coGrothendieckMapIso β).hom.app _), hβ_nat, hβ_comp, Category.assoc,
      ← Category.assoc ((coGrothendieckMapIso β).hom.app (schemePointObject B₁.t)),
      (coGrothendieckMapIso β).hom_inv_id_app (schemePointObject B₁.t), Category.id_comp]
    -- Combine the three (map pZ).map factors via hg_comm, then use cell naturality + hab_BA
    rw [← Category.assoc ((map pZ).map (squareCellComponent q.left w.left w₁.left p.left sq B₁.u)),
      ← Functor.map_comp, ← Category.assoc ((map pZ).map _), ← Functor.map_comp,
      Category.assoc (squareCellComponent q.left w.left w₁.left p.left sq B₁.u),
      ← hg_comm, Functor.map_comp, Category.assoc,
      ← Category.assoc (squareCellComponent pW f w.left pZ cell ((map q.left).obj B₁.u)),
      ← squareCellComponent_naturality pW f w.left pZ cell gW, Category.assoc, hab_BA]
  exact ⟨B, ht₀, j, rfl, A, hA, a_BA, b_BA, hab_BA, sq_BA,
    B₁, ht₁_et, j₁, rfl, hj₁_et, hj₁_surj, gW, gZ, hgZ_flat, hg_comm,
    sqB, a₁, b₁, rfl, hb₁_base, hab₁, sq₁⟩

/-- At the atlas point `y₀ = schemePointObject cB₁` of a compatible pair of étale charts
`B₁ ⟶ B ⟶ A`, the universal section of `G.bundle` at `c ≫ G.embed` equals the pullback along `Θ`
of the universal section at `G₁.embed ≫ u₀`. -/
theorem universal_section_eq_at_chart
    {K : Type u} [Field K]
    {W Z W₁ Z₁ : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    {hW : IsSeparatedDMFiniteType W} {hW₁ : IsSeparatedDMFiniteType W₁}
    (hZ : IsSeparatedDMFiniteType Z)
    {s : ℕ} {F₀ X₀ : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F₀ X₀}
    {N : StackFiniteLocallyFreeModule F₀}
    {pW : StackInGroupoids.Hom W.X F₀} {pZ : StackInGroupoids.Hom Z.X X₀}
    {cell : (show W.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW) ≫
        (show F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ)}
    {q₀ : StackConormalSurjection f N}
    (G : NormalConeEmbeddingInBundle w hW s (stackFiniteLocallyFree_pullback pW N))
    (p : StackOver.Hom Z₁ Z) (q : StackOver.Hom W₁ W)
    {sq : (show W₁.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor from q.left) ≫
        (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≅
      (show W₁.X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor from w₁.left) ≫
        (show Z₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from p.left)}
    {pW₁ : StackInGroupoids.Hom W₁.X F₀} {pZ₁ : StackInGroupoids.Hom Z₁.X X₀}
    (α : (show W₁.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from (q.left.vcomp pW)) ≅
      (show W₁.X.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from pW₁))
    (G₁ : NormalConeEmbeddingInBundle w₁ hW₁ s (stackFiniteLocallyFree_pullback pW₁ N))
    -- Global 2-cells and maps
    (χ : @Iso ((G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor ⟶
        W.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (G.embed.left.vcomp G.bundle.proj) G.deformation.zeroProjection.left)
    (hcomm : @Iso ((G.deformation.zero.toStackOver G.deformation.total).X.toSchPseudofunctor ⟶
        Z.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (G.deformation.zeroProjection.left.vcomp w.left)
      ((G.deformation.zero.inclusionOver G.deformation.total).left.vcomp
        G.deformation.projection.left))
    (χ₁ : @Iso ((G₁.deformation.zero.toStackOver G₁.deformation.total).X.toSchPseudofunctor ⟶
        W₁.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (G₁.embed.left.vcomp G₁.bundle.proj) G₁.deformation.zeroProjection.left)
    (hcomm₁ : @Iso ((G₁.deformation.zero.toStackOver G₁.deformation.total).X.toSchPseudofunctor ⟶
        Z₁.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (G₁.deformation.zeroProjection.left.vcomp w₁.left)
      ((G₁.deformation.zero.inclusionOver G₁.deformation.total).left.vcomp
        G₁.deformation.projection.left))
    (m : StackOver.Hom G₁.deformation.total G.deformation.total)
    (hmpar : m.left.vcomp G.deformation.parameter = G₁.deformation.parameter)
    (μ : @Iso (G₁.deformation.total.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (m.left.vcomp G.deformation.projection.left)
      (G₁.deformation.projection.left.vcomp p.left))
    (c : StackOver.Hom (G₁.deformation.zero.toStackOver G₁.deformation.total)
      (G.deformation.zero.toStackOver G.deformation.total))
    (η : @Iso ((G₁.deformation.zero.toStackOver G₁.deformation.total).X.toSchPseudofunctor ⟶
        G.deformation.total.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (c.left.vcomp (G.deformation.zero.inclusionOver G.deformation.total).left)
      ((G₁.deformation.zero.inclusionOver G₁.deformation.total).left.vcomp m.left))
    (κ : @Iso ((G₁.deformation.zero.toStackOver G₁.deformation.total).X.toSchPseudofunctor ⟶
        W.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (c.left.vcomp G.deformation.zeroProjection.left)
      (G₁.deformation.zeroProjection.left.vcomp q.left))
    (hκ_eq : ∀ y : (G₁.deformation.zero.toStackOver G₁.deformation.total).X.toSchPseudofunctor.CoGrothendieck,
      (map w.left).map ((coGrothendieckMapIso κ).hom.app y) ≫
        squareCellComponent q.left w.left w₁.left p.left sq
          ((map G₁.deformation.zeroProjection.left).obj y) ≫
        (map p.left).map ((coGrothendieckMapIso hcomm₁).hom.app y) =
      (coGrothendieckMapIso hcomm).hom.app ((map c.left).obj y) ≫
        (map G.deformation.projection.left).map ((coGrothendieckMapIso η).hom.app y) ≫
        (coGrothendieckMapIso μ).hom.app
          ((map (G₁.deformation.zero.inclusionOver G₁.deformation.total).left).obj y))
    (u₀ : StackInGroupoids.Hom G₁.bundle.total G.bundle.total)
    (hu₀_proj : u₀.vcomp G.bundle.proj = G₁.bundle.proj.vcomp q.left)
    (hsec_u₀ : ∀ y : G₁.bundle.total.toSchPseudofunctor.CoGrothendieck,
      ∃ h : (map G.bundle.proj).obj ((map u₀).obj y) =
          (map q.left).obj ((map G₁.bundle.proj).obj y),
        G.bundle.universal.1 (op ((map u₀).obj y)) =
          ((stackFiniteLocallyFree_pullback pW N).carrier.val.presheaf ⋙
              CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op
            ((stackFiniteLocallyFree_pullback_presheafIso pW q.left pW₁ α N).hom.app
              (op ((map G₁.bundle.proj).obj y)) (G₁.bundle.universal.1 (op y))))
    -- Compatible charts B₁ ⟶ B ⟶ A and their chart data from hG and hG₁
    (B : ClosedBaseChangeChart w.left) (j : StackInGroupoids.Hom (schemeStack B.u.base) W.X)
    (hj : (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber)
    (A : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    (a_BA : (map pW).obj B.u ⟶ A.u)
    (b_BA : (map pZ).obj (schemePointObject B.t) ⟶ schemePointObject A.t)
    (sq_BA : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a_BA.base)
      (show B.T ⟶ A.T from b_BA.base) A.immersion)
    (B₁ : ClosedBaseChangeChart w₁.left) (j₁ : StackInGroupoids.Hom (schemeStack B₁.u.base) W₁.X)
    (hj₁ : (j₁.app ⟨op B₁.u.base⟩).toFunctor.obj ⟨⟨𝟙 B₁.u.base⟩⟩ = B₁.u.fiber)
    (gW : (map q.left).obj B₁.u ⟶ B.u)
    (gZ : (map p.left).obj (schemePointObject B₁.t) ⟶ schemePointObject B.t)
    [Flat (show B₁.T ⟶ B.T from gZ.base)]
    (hg_comm : (map w.left).map gW ≫ B.arrow =
      squareCellComponent q.left w.left w₁.left p.left sq B₁.u ≫
        (map p.left).map B₁.arrow ≫ gZ)
    (sqB : IsPullback B₁.immersion (show B₁.u.base ⟶ B.u.base from gW.base)
      (show B₁.T ⟶ B.T from gZ.base) B.immersion)
    (a₁ : (map pW₁).obj B₁.u ⟶ A.u) (b₁ : (map pZ₁).obj (schemePointObject B₁.t) ⟶ schemePointObject A.t)
    (ha₁_eq : a₁ = (coGrothendieckMapIso α).inv.app B₁.u ≫ (map pW).map gW ≫ a_BA)
    (hb₁_base : (show B₁.T ⟶ A.T from b₁.base) = (show B₁.T ⟶ B.T from gZ.base) ≫ b_BA.base)
    (sq₁ : IsPullback B₁.immersion (show B₁.u.base ⟶ A.u.base from a₁.base)
      (show B₁.T ⟶ A.T from b₁.base) A.immersion)
    -- Chart clause outputs for G at (B, A)
    (chartComp : @Iso ((schemeStack B.u.base).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap B.immersion).vcomp B.t)
      (j.vcomp w.left))
    (sG : (Over.mk B.immersion.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
    (dB : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
      G.deformation.total.X)
    (cB : StackInGroupoids.Hom (schemeStack (Over.mk B.immersion.normalConeToBase).left)
      (G.deformation.zero.toStackOver G.deformation.total).X)
    (hsG : IsCanonicalDeformationSpecialFibre B.immersion sG)
    (hsg : sG ≫ ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
        (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)) =
      (Over.mk B.immersion.normalConeToBase).hom ≫ B.immersion)
    (hdB_par : dB.vcomp G.deformation.parameter =
      schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
        AffineSpace.map PUnit.{u + 1}
          (show B.T ⟶ Spec (CommRingCat.of K) from
            Z.str ((B.t.app ⟨op B.T⟩).toFunctor.obj ⟨⟨𝟙 B.T⟩⟩))))
    (m_G : (map G.bundle.proj).obj
      (⟨(Over.mk B.immersion.normalConeToBase).left,
        ((cB.vcomp G.embed.left).app ⟨op (Over.mk B.immersion.normalConeToBase).left⟩).toFunctor.obj
          ⟨⟨𝟙 (Over.mk B.immersion.normalConeToBase).left⟩⟩⟩ :
        Pseudofunctor.CoGrothendieck G.bundle.total.toSchPseudofunctor) ⟶ B.u)
    (hm_G : m_G.base = (Over.mk B.immersion.normalConeToBase).hom)
    (hmap_G : (Over.isoMk (Iso.refl (Over.mk B.immersion.normalConeToBase).left)
        ((Category.id_comp m_G.base).trans hm_G) :
        Over.mk B.immersion.normalConeToBase ≅ Over.mk m_G.base).hom ≫
      bundleChartMorphism G.bundle m_G =
      normalConeToTotalSpace B.immersion ((stackFiniteLocallyFree_pullback pW N).pullback B.u)
        ((dualPullbackIsoOfIso a_BA.base (N.pullback A.u)
            ((stackFiniteLocallyFree_pullback pW N).pullback B.u)
            (stackFiniteLocallyFree_trans N a_BA)).inv ≫
          (Scheme.Modules.pullback a_BA.base).map (q₀.map A hA) ≫
          @conormalCartesianMap A.u.base B.u.base A.T B.T A.immersion B.immersion a_BA.base b_BA.base
            A.closed B.closed sq_BA))
    (hcompat_G : ChartClauseCompatible χ hcomm B j hj sG dB cB hsg chartComp m_G hm_G)
    -- Chart clause outputs for G₁ at (B₁, A)
    (chartComp₁ : @Iso ((schemeStack B₁.u.base).toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap B₁.immersion).vcomp B₁.t)
      (j₁.vcomp w₁.left))
    (sG₁ : (Over.mk B₁.immersion.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).left)
    (dB₁ : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).left)
      G₁.deformation.total.X)
    (cB₁ : StackInGroupoids.Hom (schemeStack (Over.mk B₁.immersion.normalConeToBase).left)
      (G₁.deformation.zero.toStackOver G₁.deformation.total).X)
    (hsG₁ : IsCanonicalDeformationSpecialFibre B₁.immersion sG₁)
    (hsg₁ : sG₁ ≫ ((Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).hom ≫
        (𝔸(PUnit.{u + 1}; B₁.T) ↘ B₁.T)) =
      (Over.mk B₁.immersion.normalConeToBase).hom ≫ B₁.immersion)
    (hdB₁_par : dB₁.vcomp G₁.deformation.parameter =
      schemeStackMap ((Scheme.IdealSheafData.deformationSpace B₁.immersion.ker).hom ≫
        AffineSpace.map PUnit.{u + 1}
          (show B₁.T ⟶ Spec (CommRingCat.of K) from
            Z₁.str ((B₁.t.app ⟨op B₁.T⟩).toFunctor.obj ⟨⟨𝟙 B₁.T⟩⟩))))
    (m_G₁ : (map G₁.bundle.proj).obj
      (⟨(Over.mk B₁.immersion.normalConeToBase).left,
        ((cB₁.vcomp G₁.embed.left).app ⟨op (Over.mk B₁.immersion.normalConeToBase).left⟩).toFunctor.obj
          ⟨⟨𝟙 (Over.mk B₁.immersion.normalConeToBase).left⟩⟩⟩ :
        Pseudofunctor.CoGrothendieck G₁.bundle.total.toSchPseudofunctor) ⟶ B₁.u)
    (hm_G₁ : m_G₁.base = (Over.mk B₁.immersion.normalConeToBase).hom)
    (hmap_G₁ : (Over.isoMk (Iso.refl (Over.mk B₁.immersion.normalConeToBase).left)
        ((Category.id_comp m_G₁.base).trans hm_G₁) :
        Over.mk B₁.immersion.normalConeToBase ≅ Over.mk m_G₁.base).hom ≫
      bundleChartMorphism G₁.bundle m_G₁ =
      normalConeToTotalSpace B₁.immersion ((stackFiniteLocallyFree_pullback pW₁ N).pullback B₁.u)
        ((dualPullbackIsoOfIso a₁.base (N.pullback A.u)
            ((stackFiniteLocallyFree_pullback pW₁ N).pullback B₁.u)
            (stackFiniteLocallyFree_trans N a₁)).inv ≫
          (Scheme.Modules.pullback a₁.base).map (q₀.map A hA) ≫
          @conormalCartesianMap A.u.base B₁.u.base A.T B₁.T A.immersion B₁.immersion a₁.base b₁.base
            A.closed B₁.closed sq₁))
    (hcompat_G₁ : ChartClauseCompatible χ₁ hcomm₁ B₁ j₁ hj₁ sG₁ dB₁ cB₁ hsg₁ chartComp₁ m_G₁ hm_G₁)
    -- The comparison 2-cell Θ between (c ≫ G.embed) ≫ V.proj and (G₁.embed ≫ u₀) ≫ V.proj
    (Θ : @Iso ((G₁.deformation.zero.toStackOver G₁.deformation.total).X.toSchPseudofunctor ⟶
        W.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((c.left.vcomp G.embed.left).vcomp G.bundle.proj)
      ((G₁.embed.left.vcomp u₀).vcomp G.bundle.proj))
    (hΘ_app : ∀ (y : (G₁.deformation.zero.toStackOver G₁.deformation.total).X.toSchPseudofunctor.CoGrothendieck)
      (h : (map G.bundle.proj).obj ((map u₀).obj ((map G₁.embed.left).obj y)) =
        (map q.left).obj ((map G₁.bundle.proj).obj ((map G₁.embed.left).obj y))),
      (coGrothendieckMapIso Θ).hom.app y ≫ eqToHom h =
        (coGrothendieckMapIso χ).hom.app ((map c.left).obj y) ≫
          (coGrothendieckMapIso κ).hom.app y ≫
          (map q.left).map ((coGrothendieckMapIso χ₁).inv.app y)) :
    let y₀ := schemePointObject cB₁
    G.bundle.universal.1 (op ((map (c.left.vcomp G.embed.left)).obj y₀)) =
      ((stackFiniteLocallyFree_pullback pW N).carrier.val.presheaf ⋙
          CategoryTheory.forget AddCommGrpCat).map
        ((coGrothendieckMapIso Θ).hom.app y₀).op
        (G.bundle.universal.1 (op ((map (G₁.embed.left.vcomp u₀)).obj y₀))) := by
  intro y₀
  -- Step 1: unpack ChartClauseCompatible for G and G₁
  obtain ⟨σ, θ, δ, cTerm, -, -, hδ, hcTerm, hG_eq⟩ :=
    chartClauseCompatible_exists_arrows χ hcomm B j hj sG dB cB hsg chartComp m_G hm_G hcompat_G
  obtain ⟨σ₁, θ₁, δ₁, cTerm₁, -, -, hδ₁, hcTerm₁, hG₁_eq⟩ :=
    chartClauseCompatible_exists_arrows χ₁ hcomm₁ B₁ j₁ hj₁ sG₁ dB₁ cB₁ hsg₁ chartComp₁ m_G₁ hm_G₁
      hcompat_G₁
  -- Step 2: construct φ_D, m_D and φ_C, m_C
  obtain ⟨φ_D, m_D, hφ_D, hm_D_base, hm_D_eq⟩ :=
    exists_arrow_deformation_baseChange G.deformation G₁.deformation hZ p m hmpar μ B₁ B gZ sqB
      dB₁ hdB₁_par dB hdB_par σ₁ σ cTerm₁ hcTerm₁ cTerm hcTerm
  obtain ⟨φ_C, m_C, hφ_C_base, hφ_C_s, hm_C_base, hm_C_eq⟩ :=
    exists_arrow_normalCone_baseChange G.deformation.zero.isClosedImmersion η B₁ B sqB
      sG₁ hsG₁ sG hsG φ_D hφ_D dB₁ dB m_D hm_D_base cB₁ cB θ₁ θ δ₁ hδ₁ δ hδ
  -- Step 3: compare r_a and r_b into B.u via eq_of_map_comp_chartArrow_eq B
  obtain ⟨h_u₀, hsec_y₀⟩ := hsec_u₀ ((map G₁.embed.left).obj y₀)
  let r_a : (map G.bundle.proj).obj ((map (c.left.vcomp G.embed.left)).obj y₀) ⟶ B.u :=
    (map G.bundle.proj).map ((map G.embed.left).map m_C) ≫ m_G
  let r_b : (map G.bundle.proj).obj ((map (c.left.vcomp G.embed.left)).obj y₀) ⟶ B.u :=
    (coGrothendieckMapIso Θ).hom.app y₀ ≫ eqToHom h_u₀ ≫ (map q.left).map m_G₁ ≫ gW
  have hr_eq : r_a = r_b := by
    apply eq_of_map_comp_chartArrow_eq B
    -- LHS
    have hLHS : (map w.left).map r_a ≫ B.arrow =
        (map w.left).map ((coGrothendieckMapIso χ).hom.app ((map c.left).obj y₀)) ≫
        (coGrothendieckMapIso hcomm).hom.app ((map c.left).obj y₀) ≫
        (map G.deformation.projection.left).map ((coGrothendieckMapIso η).hom.app y₀) ≫
        (coGrothendieckMapIso μ).hom.app
          ((map (G₁.deformation.zero.inclusionOver G₁.deformation.total).left).obj y₀) ≫
        (map p.left).map ((map G₁.deformation.projection.left).map δ₁ ≫ cTerm₁) ≫ gZ := by
      dsimp only [r_a]
      rw [Functor.map_comp, Category.assoc, hG_eq]
      -- Naturality of χ along m_C
      have hcomp_map : ∀ {A' B' C' : StackInGroupoids.{u}}
          (f1 : StackInGroupoids.Hom A' B') (f2 : StackInGroupoids.Hom B' C')
          {x₁ x₂ : Pseudofunctor.CoGrothendieck A'.toSchPseudofunctor} (k : x₁ ⟶ x₂),
          (map (f1.vcomp f2)).map k = (map f2).map ((map f1).map k) := by
        intro A' B' C' f1 f2 x₁ x₂ k
        have aux : ∀ {F G : Pseudofunctor.CoGrothendieck A'.toSchPseudofunctor ⥤
            Pseudofunctor.CoGrothendieck C'.toSchPseudofunctor}
            (h : F = G), HEq (F.map k) (G.map k) := fun h => by subst h; rfl
        exact eq_of_heq (aux (Pseudofunctor.CoGrothendieck.map_comp_eq f1 f2))
      have hχ_nat : (map G.bundle.proj).map ((map G.embed.left).map m_C) ≫
          (coGrothendieckMapIso χ).hom.app (schemePointObject cB) =
          (coGrothendieckMapIso χ).hom.app ((map c.left).obj y₀) ≫
            (map G.deformation.zeroProjection.left).map m_C := by
        rw [← hcomp_map G.embed.left G.bundle.proj m_C]
        exact (coGrothendieckMapIso χ).hom.naturality m_C
      rw [← Category.assoc ((map w.left).map ((map G.bundle.proj).map ((map G.embed.left).map m_C))),
        ← Functor.map_comp, hχ_nat, Functor.map_comp, Category.assoc]
      congr 1
      -- Naturality of hcomm along m_C
      have hhcomm_nat : (map w.left).map ((map G.deformation.zeroProjection.left).map m_C) ≫
          (coGrothendieckMapIso hcomm).hom.app (schemePointObject cB) =
          (coGrothendieckMapIso hcomm).hom.app ((map c.left).obj y₀) ≫
            (map G.deformation.projection.left).map
              ((map (G.deformation.zero.inclusionOver G.deformation.total).left).map m_C) := by
        rw [← hcomp_map G.deformation.zeroProjection.left w.left m_C,
          ← hcomp_map (G.deformation.zero.inclusionOver G.deformation.total).left
            G.deformation.projection.left m_C]
        exact (coGrothendieckMapIso hcomm).hom.naturality m_C
      rw [← Category.assoc ((map w.left).map ((map G.deformation.zeroProjection.left).map m_C)),
        hhcomm_nat, Category.assoc]
      congr 1
      -- Use hm_C_eq and hm_D_eq
      rw [← Category.assoc ((map G.deformation.projection.left).map
            ((map (G.deformation.zero.inclusionOver G.deformation.total).left).map m_C)),
        ← Functor.map_comp]
      erw [hm_C_eq]
      simp only [Functor.map_comp, Category.assoc]
      congr 1
      rw [hm_D_eq]
      -- Naturality of μ along δ₁
      have hμ_nat : (map G.deformation.projection.left).map ((map m.left).map δ₁) ≫
          (coGrothendieckMapIso μ).hom.app (schemePointObject dB₁) =
          (coGrothendieckMapIso μ).hom.app
            ((map (G₁.deformation.zero.inclusionOver G₁.deformation.total).left).obj y₀) ≫
            (map p.left).map ((map G₁.deformation.projection.left).map δ₁) := by
        rw [← hcomp_map m.left G.deformation.projection.left δ₁,
          ← hcomp_map G₁.deformation.projection.left p.left δ₁]
        exact (coGrothendieckMapIso μ).hom.naturality δ₁
      rw [← Category.assoc ((map G.deformation.projection.left).map ((map m.left).map δ₁)),
        hμ_nat, Category.assoc, ← Category.assoc ((map p.left).map _), ← Functor.map_comp]
    -- RHS
    have hRHS : (map w.left).map r_b ≫ B.arrow =
        (map w.left).map ((coGrothendieckMapIso χ).hom.app ((map c.left).obj y₀)) ≫
        (coGrothendieckMapIso hcomm).hom.app ((map c.left).obj y₀) ≫
        (map G.deformation.projection.left).map ((coGrothendieckMapIso η).hom.app y₀) ≫
        (coGrothendieckMapIso μ).hom.app
          ((map (G₁.deformation.zero.inclusionOver G₁.deformation.total).left).obj y₀) ≫
        (map p.left).map ((map G₁.deformation.projection.left).map δ₁ ≫ cTerm₁) ≫ gZ := by
      dsimp only [r_b]
      rw [← Category.assoc ((coGrothendieckMapIso Θ).hom.app y₀), hΘ_app y₀ h_u₀]
      simp only [Functor.map_comp, Category.assoc]
      congr 1
      rw [hg_comm]
      -- Naturality of sq along (coGrothendieckMapIso χ₁).inv.app y₀ ≫ m_G₁
      have hsq_nat := squareCellComponent_naturality q.left w.left w₁.left p.left sq
        ((coGrothendieckMapIso χ₁).inv.app y₀ ≫ m_G₁)
      rw [Functor.map_comp, Functor.map_comp] at hsq_nat
      rw [← Category.assoc ((map w.left).map ((map q.left).map ((coGrothendieckMapIso χ₁).inv.app y₀))),
        ← Category.assoc ((map w.left).map ((map q.left).map ((coGrothendieckMapIso χ₁).inv.app y₀)) ≫ _),
        Category.assoc ((map w.left).map ((map q.left).map ((coGrothendieckMapIso χ₁).inv.app y₀)))
          ((map w.left).map ((map q.left).map m_G₁)),
        ← Category.assoc ((map w.left).map ((map q.left).map ((coGrothendieckMapIso χ₁).inv.app y₀))),
        hsq_nat, Category.assoc]
      -- Combine the (map p.left).map factors and apply hG₁_eq
      rw [← Category.assoc ((map p.left).map _), ← Functor.map_comp,
        Functor.map_comp (map w₁.left), Category.assoc, hG₁_eq,
        ← Category.assoc ((map w₁.left).map ((coGrothendieckMapIso χ₁).inv.app y₀)),
        ← Functor.map_comp, (coGrothendieckMapIso χ₁).inv_hom_id_app y₀,
        CategoryTheory.Functor.map_id, Category.id_comp, Functor.map_comp, Category.assoc]
      rw [← Category.assoc ((map w.left).map ((coGrothendieckMapIso κ).hom.app y₀)),
        ← Category.assoc ((map w.left).map ((coGrothendieckMapIso κ).hom.app y₀) ≫ _),
        Category.assoc ((map w.left).map ((coGrothendieckMapIso κ).hom.app y₀)),
        hκ_eq y₀]
      simp only [Functor.map_comp, Category.assoc]
    exact hLHS.trans hRHS.symm
  -- Step 4: compare the universal sections at y₀ using bundleChartSection_normalCone_base_change
  let E := stackFiniteLocallyFree_pullback pW N
  let E₁ := stackFiniteLocallyFree_pullback pW₁ N
  let FE := E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let FN := N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let qB : (N.pullback ((map pW).obj B.u)).dual.obj ⟶ B.immersion.conormal.obj :=
    (dualPullbackIsoOfIso a_BA.base (N.pullback A.u) (N.pullback ((map pW).obj B.u))
        (stackFiniteLocallyFree_trans N a_BA)).inv ≫
      (Scheme.Modules.pullback a_BA.base).map (q₀.map A hA) ≫
      @conormalCartesianMap A.u.base B.u.base A.T B.T A.immersion B.immersion a_BA.base b_BA.base
        A.closed B.closed sq_BA
  let qB₁ : (N.pullback ((map pW₁).obj B₁.u)).dual.obj ⟶ B₁.immersion.conormal.obj :=
    (dualPullbackIsoOfIso a₁.base (N.pullback A.u) (N.pullback ((map pW₁).obj B₁.u))
        (stackFiniteLocallyFree_trans N a₁)).inv ≫
      (Scheme.Modules.pullback a₁.base).map (q₀.map A hA) ≫
      @conormalCartesianMap A.u.base B₁.u.base A.T B₁.T A.immersion B₁.immersion a₁.base b₁.base
        A.closed B₁.closed sq₁
  -- Express LHS as bundleChartSection N ((map pW).map r_a) ...
  have hG_sec : G.bundle.universal.1 (op ((map G.embed.left).obj (schemePointObject cB))) =
      bundleChartSection E m_G
        ((Over.isoMk (Iso.refl (Over.mk B.immersion.normalConeToBase).left)
            ((Category.id_comp m_G.base).trans hm_G) :
          Over.mk B.immersion.normalConeToBase ≅ Over.mk m_G.base).inv ≫
        normalConeToTotalSpace B.immersion (E.pullback B.u) qB) := by
    refine (bundleChartMorphism_eq_iff G.bundle m_G _).1 ?_
    exact (Iso.eq_inv_comp _).2 hmap_G
  have hLHS_sec : G.bundle.universal.1 (op ((map (c.left.vcomp G.embed.left)).obj y₀)) =
      bundleChartSection N ((map pW).map r_a)
        ((Over.homMk φ_C (by
            change φ_C ≫ B.immersion.normalConeToBase = m_C.base ≫ m_G.base
            rw [hm_C_base, hm_G]; rfl) : Over.mk ((map pW).map r_a).base ⟶ Over.mk B.immersion.normalConeToBase) ≫
          normalConeToTotalSpace B.immersion (N.pullback ((map pW).obj B.u)) qB) := by
    have h1 := G.bundle.universal.2 ((map G.embed.left).map m_C).op
    change G.bundle.universal.1 (op ((map G.embed.left).obj ((map c.left).obj y₀))) = _
    rw [← h1, hG_sec]
    change FE.map ((map G.bundle.proj).map ((map G.embed.left).map m_C)).op
        (bundleChartSection E m_G _) = _
    rw [map_bundleChartSection E ((map G.bundle.proj).map ((map G.embed.left).map m_C))
      m_G _, bundleChartSection_pullback_eq pW N r_a _]
    congr 1
    rw [← Category.assoc]
    congr 1
    apply Over.OverMorphism.ext
    change m_C.base ≫ 𝟙 _ = φ_C
    rw [Category.comp_id, hm_C_base]
  -- Express RHS as bundleChartSection N f_N ...
  have hG₁_sec : G₁.bundle.universal.1 (op ((map G₁.embed.left).obj y₀)) =
      bundleChartSection E₁ m_G₁
        ((Over.isoMk (Iso.refl (Over.mk B₁.immersion.normalConeToBase).left)
            ((Category.id_comp m_G₁.base).trans hm_G₁) :
          Over.mk B₁.immersion.normalConeToBase ≅ Over.mk m_G₁.base).inv ≫
        normalConeToTotalSpace B₁.immersion (E₁.pullback B₁.u) qB₁) := by
    refine (bundleChartMorphism_eq_iff G₁.bundle m_G₁ _).1 ?_
    exact (Iso.eq_inv_comp _).2 hmap_G₁
  let α_comp : map q.left ⋙ map pW ≅ map pW₁ :=
    eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq q.left pW).symm ≪≫ coGrothendieckMapIso α
  have hα_comp_hom : ∀ x, α_comp.hom.app x = (coGrothendieckMapIso α).hom.app x := fun x => by
    have heq : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {F G : C ⥤ D}
        (he : F = G) (z : C),
        (eqToIso he).hom.app z = eqToHom (congrArg (fun K => K.obj z) he) :=
      fun he z => by subst he; simp
    have hL : (eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq q.left pW).symm).hom.app x = 𝟙 _ := by
      rw [heq]; exact eqToHom_refl _ _
    dsimp only [α_comp]
    change (eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq q.left pW).symm).hom.app x ≫
        (coGrothendieckMapIso α).hom.app x = _
    rw [hL]
    erw [Category.id_comp]
  let f_N : (map pW).obj ((map G.bundle.proj).obj ((map (c.left.vcomp G.embed.left)).obj y₀)) ⟶
      (map pW₁).obj B₁.u :=
    (map pW).map ((coGrothendieckMapIso Θ).hom.app y₀ ≫ eqToHom h_u₀) ≫
      α_comp.hom.app ((map G₁.bundle.proj).obj ((map G₁.embed.left).obj y₀)) ≫
      (map pW₁).map m_G₁
  let g_N : (map pW₁).obj B₁.u ⟶ (map pW).obj B.u :=
    (coGrothendieckMapIso α).inv.app B₁.u ≫ (map pW).map gW
  have heq_base : ∀ {S : StackInGroupoids.{u}}
      {x₁ x₂ : Pseudofunctor.CoGrothendieck S.toSchPseudofunctor}
      (h : x₁ = x₂) (hb : x₁.base = x₂.base), (eqToHom h).base = eqToHom hb := by
    intro S x₁ x₂ h hb; subst h; rfl
  have hΘu₀_base : ((coGrothendieckMapIso Θ).hom.app y₀ ≫ eqToHom h_u₀).base = 𝟙 y₀.base := by
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, coGrothendieckMapIso_hom_app,
      Pseudofunctor.CoGrothendieck.ι_map_base, heq_base h_u₀ rfl, eqToHom_refl]
    exact Category.id_comp _
  have hf_N_base : f_N.base = B₁.immersion.normalConeToBase := by
    have h2 : (α_comp.hom.app ((map G₁.bundle.proj).obj ((map G₁.embed.left).obj y₀))).base =
        𝟙 y₀.base := by
      rw [hα_comp_hom, coGrothendieckMapIso_hom_app]
      rfl
    change ((coGrothendieckMapIso Θ).hom.app y₀ ≫ eqToHom h_u₀).base ≫
      (α_comp.hom.app ((map G₁.bundle.proj).obj ((map G₁.embed.left).obj y₀))).base ≫
      m_G₁.base = B₁.immersion.normalConeToBase
    rw [hΘu₀_base, h2, hm_G₁]
    erw [Category.id_comp, Category.id_comp]
    rfl
  have hg_N_base : g_N.base = gW.base := by
    have hαb : ((coGrothendieckMapIso α).inv.app B₁.u).base = 𝟙 B₁.u.base := by
      have h1 := congrArg (fun k => k.base) ((coGrothendieckMapIso α).hom_inv_id_app B₁.u)
      rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, coGrothendieckMapIso_hom_app,
        Pseudofunctor.CoGrothendieck.ι_map_base] at h1
      exact (Category.id_comp _).symm.trans h1
    change ((coGrothendieckMapIso α).inv.app B₁.u).base ≫ gW.base = gW.base
    rw [hαb]
    exact Category.id_comp _
  have hfg_eq : f_N ≫ g_N = (map pW).map r_a := by
    rw [hr_eq]
    dsimp only [f_N, g_N, r_b]
    simp only [Category.assoc]
    have hnat : α_comp.hom.app ((map G₁.bundle.proj).obj ((map G₁.embed.left).obj y₀)) ≫
        (map pW₁).map m_G₁ =
        (map pW).map ((map q.left).map m_G₁) ≫ α_comp.hom.app B₁.u :=
      (α_comp.hom.naturality m_G₁).symm
    rw [← Category.assoc (α_comp.hom.app _), hnat, Category.assoc,
      ← Category.assoc (α_comp.hom.app B₁.u), hα_comp_hom B₁.u,
      (coGrothendieckMapIso α).hom_inv_id_app B₁.u]
    erw [Category.id_comp]
    simp only [Functor.map_comp, Category.assoc]
  have hRHS_sec : FE.map ((coGrothendieckMapIso Θ).hom.app y₀).op
        (G.bundle.universal.1 (op ((map (G₁.embed.left.vcomp u₀)).obj y₀))) =
      bundleChartSection N f_N
        ((Over.homMk (𝟙 (Over.mk B₁.immersion.normalConeToBase).left)
            ((Category.id_comp _).trans hf_N_base.symm) :
          Over.mk f_N.base ⟶ Over.mk B₁.immersion.normalConeToBase) ≫
          normalConeToTotalSpace B₁.immersion (N.pullback ((map pW₁).obj B₁.u)) qB₁) := by
    change FE.map ((coGrothendieckMapIso Θ).hom.app y₀).op
        (G.bundle.universal.1 (op ((map u₀).obj ((map G₁.embed.left).obj y₀)))) = _
    rw [hsec_y₀, hG₁_sec, bundleChartSection_pullback_eq pW₁ N m_G₁ _,
      stackFiniteLocallyFree_pullback_presheafIso_hom_app]
    let k1 : (map pW).obj ((map G.bundle.proj).obj ((map (c.left.vcomp G.embed.left)).obj y₀)) ⟶
        (map pW).obj ((map G.bundle.proj).obj ((map u₀).obj ((map G₁.embed.left).obj y₀))) :=
      (map pW).map ((coGrothendieckMapIso Θ).hom.app y₀)
    let k2 : (map pW).obj ((map G.bundle.proj).obj ((map u₀).obj ((map G₁.embed.left).obj y₀))) ⟶
        (map pW).obj ((map q.left).obj ((map G₁.bundle.proj).obj ((map G₁.embed.left).obj y₀))) :=
      (map pW).map (eqToHom h_u₀)
    let k3 : (map pW).obj ((map q.left).obj ((map G₁.bundle.proj).obj ((map G₁.embed.left).obj y₀))) ⟶
        (map pW₁).obj ((map G₁.bundle.proj).obj ((map G₁.embed.left).obj y₀)) :=
      α_comp.hom.app ((map G₁.bundle.proj).obj ((map G₁.embed.left).obj y₀))
    change FN.map k1.op (FN.map k2.op (FN.map k3.op (bundleChartSection N ((map pW₁).map m_G₁) _))) = _
    have hc1 : ∀ {x₁ x₂ x₃ : F₀.toSchPseudofunctor.CoGrothendieck} (a₁' : x₁ ⟶ x₂) (a₂' : x₂ ⟶ x₃)
        (t : FN.obj (op x₃)), FN.map a₁'.op (FN.map a₂'.op t) = FN.map (a₁' ≫ a₂').op t := by
      intro x₁ x₂ x₃ a₁' a₂' t; rw [op_comp, Functor.map_comp]; rfl
    have hk : k1 ≫ k2 ≫ k3 =
        (map pW).map ((coGrothendieckMapIso Θ).hom.app y₀ ≫ eqToHom h_u₀) ≫ k3 := by
      dsimp only [k1, k2]
      rw [← Category.assoc, ← Functor.map_comp]
    rw [hc1 k2 k3, hc1 k1 (k2 ≫ k3), hk]
    refine (map_bundleChartSection N
      ((map pW).map ((coGrothendieckMapIso Θ).hom.app y₀ ≫ eqToHom h_u₀) ≫ k3)
      ((map pW₁).map m_G₁) _).trans ?_
    have htr : ∀ (a' : (map pW).obj ((map G.bundle.proj).obj ((map (c.left.vcomp G.embed.left)).obj y₀)) ⟶
          (map pW₁).obj B₁.u) (ha' : a' = f_N)
        (φ₁ : Over.mk a'.base ⟶ (MorphismProperty.Over.forget _ _ B₁.u.base).obj
          ((totalSpaceScheme B₁.u.base).obj (N.pullback ((map pW₁).obj B₁.u))))
        (φ₂ : Over.mk f_N.base ⟶ (MorphismProperty.Over.forget _ _ B₁.u.base).obj
          ((totalSpaceScheme B₁.u.base).obj (N.pullback ((map pW₁).obj B₁.u)))),
        φ₁.left = φ₂.left → bundleChartSection N a' φ₁ = bundleChartSection N f_N φ₂ := by
      intro a' ha' φ₁ φ₂ hφ; subst ha'; congr 1; exact Over.OverMorphism.ext hφ
    refine htr _ (Category.assoc _ _ _) _ _ ?_
    have h2 : k3.base = 𝟙 y₀.base := by
      dsimp only [k3]; rw [hα_comp_hom, coGrothendieckMapIso_hom_app]; rfl
    change (((coGrothendieckMapIso Θ).hom.app y₀ ≫ eqToHom h_u₀).base ≫ k3.base) ≫
      𝟙 y₀.base ≫ (normalConeToTotalSpace B₁.immersion (N.pullback ((map pW₁).obj B₁.u)) qB₁).left =
      𝟙 y₀.base ≫ (normalConeToTotalSpace B₁.immersion (N.pullback ((map pW₁).obj B₁.u)) qB₁).left
    rw [hΘu₀_base, h2]
    erw [Category.id_comp, Category.id_comp]
  -- Compare qB₁ with the pullback of qB along g_N using dual_to_conormal_pullback_comp
  have sqB' : IsPullback B₁.immersion g_N.base (show B₁.T ⟶ B.T from gZ.base) B.immersion := by
    rw [hg_N_base]; exact sqB
  have hqB_eq : (dualPullbackIsoOfIso g_N.base (N.pullback ((map pW).obj B.u))
        (N.pullback ((map pW₁).obj B₁.u)) (stackFiniteLocallyFree_trans N g_N)).inv ≫
      (Scheme.Modules.pullback g_N.base).map qB ≫ conormalCartesianMap sqB' = qB₁ := by
    have ha₁_comp : a₁ = g_N ≫ a_BA := by
      rw [ha₁_eq]; dsimp only [g_N]; rw [Category.assoc]
    exact dual_to_conormal_pullback_comp N g_N a_BA sq_BA sqB' a₁ ha₁_comp
      hb₁_base sq₁ (q₀.map A hA)
  -- Apply bundleChartSection_normalCone_base_change!
  rw [hLHS_sec, hRHS_sec, ← hqB_eq]
  have hsp : IsPullback sG (B.immersion.normalConeToBase ≫ B.immersion)
      (Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom
      (AffineSpace.homOfVector (𝟙 B.T) fun _ => 0) :=
    isCanonicalDeformationSpecialFibre_isPullback B.immersion sG hsG
  have hbc := bundleChartSection_normalCone_base_change N f_N g_N sqB' qB φ_D hφ_D sG hsG hsp
    sG₁ hsG₁ φ_C (by
      rw [hφ_C_base, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, hf_N_base, hg_N_base])
    (𝟙 _) (by rw [Category.id_comp, hf_N_base]) (by rw [Category.id_comp, hφ_C_s])
  have htrans : ∀ (k : (map pW).obj ((map G.bundle.proj).obj ((map (c.left.vcomp G.embed.left)).obj y₀)) ⟶
        (map pW).obj B.u) (hk : k = f_N ≫ g_N)
      (hφ : φ_C ≫ B.immersion.normalConeToBase = k.base),
      bundleChartSection N k ((Over.homMk φ_C hφ : Over.mk k.base ⟶ Over.mk B.immersion.normalConeToBase) ≫
          normalConeToTotalSpace B.immersion (N.pullback ((map pW).obj B.u)) qB) =
      bundleChartSection N (f_N ≫ g_N) ((Over.homMk φ_C (hk ▸ hφ) :
          Over.mk (f_N ≫ g_N).base ⟶ Over.mk B.immersion.normalConeToBase) ≫
          normalConeToTotalSpace B.immersion (N.pullback ((map pW).obj B.u)) qB) := by
    intro k hk hφ; subst hk; rfl
  exact (htrans ((map pW).map r_a) hfg_eq.symm _).trans hbc

/-- If two maps from a stack `Y` to a vector bundle total space `V` have universal sections
agreeing (via `Θ`) at the object classified by an étale surjective atlas `cB₁` of `Y`, then they
agree at every test point `y` of `Y`. -/
theorem universal_section_eq_of_atlas {S : Scheme.{u}} {Y : StackOver S}
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) {r : ℕ}
    (E : StackFiniteLocallyFreeModule X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    {C : Scheme.{u}} (cB₁ : StackInGroupoids.Hom (schemeStack C) Y.X)
    (hcEt : IsRepresentableWith (HoldsViaSome @Etale) cB₁)
    (hcSurj : IsRepresentableWith (HoldsViaSome @Surjective) cB₁)
    (a b : StackInGroupoids.Hom Y.X V.total)
    (Θ : @Iso (Y.X.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (a.vcomp V.proj) (b.vcomp V.proj))
    (h0 : V.universal.1 (op ((map a).obj (schemePointObject cB₁))) =
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((coGrothendieckMapIso Θ).hom.app (schemePointObject cB₁)).op
        (V.universal.1 (op ((map b).obj (schemePointObject cB₁)))))
    (y : Y.X.toSchPseudofunctor.CoGrothendieck) :
    V.universal.1 (op ((map a).obj y)) =
      (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((coGrothendieckMapIso Θ).hom.app y).op
        (V.universal.1 (op ((map b).obj y))) := by
  let FE := E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  obtain ⟨y', e, he, hes, ⟨k⟩⟩ := exists_etale_cover_to_atlas cB₁ hcEt hcSurj y
  refine bundle_section_ext_of_etale_surjective (a.vcomp V.proj) E e he hes _ _ ?_
  have hcomp_a : ∀ {u₁ u₂ : Y.X.toSchPseudofunctor.CoGrothendieck} (f : u₁ ⟶ u₂),
      (map (a.vcomp V.proj)).map f = (map V.proj).map ((map a).map f) := fun f => by
    have aux : ∀ {F G : Y.X.toSchPseudofunctor.CoGrothendieck ⥤ X.toSchPseudofunctor.CoGrothendieck}
        (h : F = G), HEq (F.map f) (G.map f) := fun h => by subst h; rfl
    exact eq_of_heq (aux (Pseudofunctor.CoGrothendieck.map_comp_eq a V.proj))
  have hcomp_b : ∀ {u₁ u₂ : Y.X.toSchPseudofunctor.CoGrothendieck} (f : u₁ ⟶ u₂),
      (map (b.vcomp V.proj)).map f = (map V.proj).map ((map b).map f) := fun f => by
    have aux : ∀ {F G : Y.X.toSchPseudofunctor.CoGrothendieck ⥤ X.toSchPseudofunctor.CoGrothendieck}
        (h : F = G), HEq (F.map f) (G.map f) := fun h => by subst h; rfl
    exact eq_of_heq (aux (Pseudofunctor.CoGrothendieck.map_comp_eq b V.proj))
  have hpull : ∀ {u₁ u₂ : Y.X.toSchPseudofunctor.CoGrothendieck} (f : u₁ ⟶ u₂),
      FE.map ((map (a.vcomp V.proj)).map f).op
          (FE.map ((coGrothendieckMapIso Θ).hom.app u₂).op
            (V.universal.1 (op ((map b).obj u₂)))) =
        FE.map ((coGrothendieckMapIso Θ).hom.app u₁).op
          (V.universal.1 (op ((map b).obj u₁))) := by
    intro u₁ u₂ f
    have hc : ∀ {x₁ x₂ x₃ : X.toSchPseudofunctor.CoGrothendieck} (k₁ : x₁ ⟶ x₂) (k₂ : x₂ ⟶ x₃)
        (t : FE.obj (op x₃)), FE.map k₁.op (FE.map k₂.op t) = FE.map (k₁ ≫ k₂).op t := by
      intro x₁ x₂ x₃ k₁ k₂ t; rw [op_comp, Functor.map_comp]; rfl
    rw [hc, (coGrothendieckMapIso Θ).hom.naturality f, ← hc, hcomp_b f]
    congr 1
    exact V.universal.2 ((map b).map f).op
  have hL : FE.map ((map (a.vcomp V.proj)).map e).op (V.universal.1 (op ((map a).obj y))) =
      V.universal.1 (op ((map a).obj y')) := by
    rw [hcomp_a e]; exact V.universal.2 ((map a).map e).op
  have hL' : FE.map ((map (a.vcomp V.proj)).map k).op
      (V.universal.1 (op ((map a).obj (schemePointObject cB₁)))) =
      V.universal.1 (op ((map a).obj y')) := by
    rw [hcomp_a k]; exact V.universal.2 ((map a).map k).op
  rw [hL, hpull e, ← hL', h0, hpull k]

end HodgeAtoms.Stack
