module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopDegreePullbackNaturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalChartRefinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.structure_sheaf_pullback_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent.refinementOfBaseMap
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Unit[" X "]" => Functor.obj (Single[X]) (SheafOfModules.unit (ringCatSheaf (Oet[X])))
local notation "DM[" T "]" => schemeStack_isDeligneMumford T

/-- Given an étale atlas of `S` refined by affine nodal charts of `f` and a global derived map `τ`
which is compatible on those atlas charts, `τ` is compatible on every affine nodal chart. -/
theorem nodalChartMapDescent_affineCharts {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S}
    (hS : IsDeligneMumford S)
    (hf : hasAffineNodalSchemeCharts f)
    (K : DerivedCategory (Mod[S])) (hle : K.IsLE 0)
    (α : ∀ U : NodalSchemeChart f, (L(E[U.toBase,hS,DM[U.base]])).obj K ⟶ Unit[schemeStack U.base])
    (hc : ∀ {U V} (r : NodalChartRefinement U V), IsAffine V.base → IsAffine U.base →
      (dmEtaleDerivedTriangleComparison U.toBase (schemeStackMap r.baseMap) V.toBase
        r.baseCell (DM[U.base]) hS (DM[V.base])).inv.app K ≫
        (L(E[schemeStackMap r.baseMap,DM[U.base],DM[V.base]])).map (α U) ≫
          etaleStructureSheafPullback (schemeStackMap r.baseMap) (DM[U.base]) (DM[V.base]) = α V)
    (A : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack A) S)
    (haEt : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haSurj : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (U : A → NodalSchemeChart f) (r : ∀ x : A, (U x).base ⟶ A)
    (hAff : ∀ x : A, IsAffine (U x).base)
    (hrEt : ∀ x : A, Etale (r x))
    (hry : ∀ x : A, ∃ y : (U x).base, r x y = x)
    (hcell : ∀ x : A, Nonempty (Cell(schemeStack (U x).base, S;
      (schemeStackMap (r x)).vcomp a, (U x).toBase)))
    (τ : K ⟶ Unit[S])
    (hτ_atlas : ∀ x : A,
      (L(E[(U x).toBase, hS, DM[(U x).base]])).map τ ≫
        etaleStructureSheafPullback (U x).toBase hS DM[(U x).base] = α (U x)) :
    ∀ U_arb : NodalSchemeChart f, IsAffine U_arb.base →
      (L(E[U_arb.toBase, hS, DM[U_arb.base]])).map τ ≫
        etaleStructureSheafPullback U_arb.toBase hS DM[U_arb.base] = α U_arb := by
  intro U_arb hU_aff
  let β_lhs : (L(E[U_arb.toBase, hS, DM[U_arb.base]])).obj K ⟶ Unit[schemeStack U_arb.base] :=
    (L(E[U_arb.toBase, hS, DM[U_arb.base]])).map τ ≫
      etaleStructureSheafPullback U_arb.toBase hS DM[U_arb.base]
  -- Cover `U_arb.base` by affine nodal charts `W_s` refining both `U_arb` and some `U (x_s)`.
  have hcov_pt : ∀ s : U_arb.base,
      ∃ (W : NodalSchemeChart f) (x : A) (m_s : W.base ⟶ U_arb.base) (n_s : W.base ⟶ (U x).base),
        IsAffine W.base ∧ Etale m_s ∧ (∃ w : W.base, m_s w = s) ∧
        Nonempty (Cell(schemeStack W.base, S; (schemeStackMap m_s).vcomp U_arb.toBase, W.toBase)) ∧
        Nonempty (Cell(schemeStack W.base, S; (schemeStackMap n_s).vcomp ((U x).toBase), W.toBase)) := by
    intro s
    obtain ⟨V₀, v₀, u₀, -, hv₀, ⟨y₀, hy₀⟩, ⟨eV₀⟩⟩ :=
      HodgeAtoms.Stack.exists_affine_etale_lift_through_atlas a haEt haSurj U_arb.toBase s
    let x : A := u₀ y₀
    obtain ⟨z, hz⟩ := hry x
    obtain ⟨eU⟩ := hcell x
    obtain ⟨w₀, hw₀, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := u₀) (g := r x) y₀ z hz.symm
    obtain ⟨R₀, i₀, hi₀, ⟨y₁, hy₁⟩, -⟩ :=
      Scheme.exists_affine_mem_range_and_range_subset (X := pullback u₀ (r x)) (x := w₀) (U := ⊤)
        (by simp)
    let aR : Spec R₀ ⟶ V₀ := i₀ ≫ pullback.fst u₀ (r x)
    let uR : Spec R₀ ⟶ (U x).base := i₀ ≫ pullback.snd u₀ (r x)
    have haR_et : Etale aR := by
      have : Etale (r x) := hrEt x
      dsimp only [aR]
      infer_instance
    have hcommR : aR ≫ u₀ = uR ≫ r x := by
      dsimp only [aR, uR]
      rw [Category.assoc, Category.assoc, pullback.condition]
    let pR : (schemeStack (Spec R₀)).toSchPseudofunctor ⟶
        (schemeStack V₀).toSchPseudofunctor := schemeStackMap aR
    let pV : (schemeStack V₀).toSchPseudofunctor ⟶
        (schemeStack U_arb.base).toSchPseudofunctor := schemeStackMap v₀
    let pU : (schemeStack U_arb.base).toSchPseudofunctor ⟶ S.toSchPseudofunctor := U_arb.toBase
    let pA : (schemeStack V₀).toSchPseudofunctor ⟶
        (schemeStack A).toSchPseudofunctor := schemeStackMap u₀
    let pa : (schemeStack A).toSchPseudofunctor ⟶ S.toSchPseudofunctor := a
    let pUR : (schemeStack (Spec R₀)).toSchPseudofunctor ⟶
        (schemeStack ((U x).base)).toSchPseudofunctor := schemeStackMap uR
    let pRx : (schemeStack ((U x).base)).toSchPseudofunctor ⟶
        (schemeStack A).toSchPseudofunctor := schemeStackMap (r x)
    let pvx : (schemeStack ((U x).base)).toSchPseudofunctor ⟶ S.toSchPseudofunctor := (U x).toBase
    have eR : Cell(schemeStack (Spec R₀), S;
        (schemeStackMap (aR ≫ v₀)).vcomp U_arb.toBase,
        (schemeStackMap uR).vcomp ((U x).toBase)) := by
      rw [schemeStackMap_comp_eq aR v₀]
      change Cell(schemeStack (Spec R₀), S;
        (pR.vcomp pV).vcomp pU, (schemeStackMap uR).vcomp ((U x).toBase))
      refine (α_ pR pV pU).trans ?_
      refine (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) pR eV₀).trans ?_
      refine (α_ pR pA pa).symm.trans ?_
      have eqR : pR.vcomp pA = pUR.vcomp pRx := by
        dsimp only [pR, pA, pUR, pRx]
        rw [← schemeStackMap_comp_eq, hcommR, schemeStackMap_comp_eq]
      change Cell(schemeStack (Spec R₀), S;
        (pR.vcomp pA).vcomp pa, pUR.vcomp pvx)
      rw [eqR]
      exact (α_ pUR pRx pa).trans
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) pUR eU)
    obtain ⟨W, qW, hW_aff, hqW_et, ⟨w, hw⟩, ⟨eW⟩⟩ :=
      (hasAffineNodalSchemeCharts_iff f).mp hf (Spec R₀)
        ((schemeStackMap (aR ≫ v₀)).vcomp U_arb.toBase) y₁
    have hm_et : Etale (qW ≫ aR ≫ v₀) := by
      have : Etale qW := hqW_et
      have : Etale aR := haR_et
      have : Etale v₀ := hv₀
      infer_instance
    let pqW : (schemeStack W.base).toSchPseudofunctor ⟶
        (schemeStack (Spec R₀)).toSchPseudofunctor := schemeStackMap qW
    let pAV : (schemeStack (Spec R₀)).toSchPseudofunctor ⟶
        (schemeStack U_arb.base).toSchPseudofunctor := schemeStackMap (aR ≫ v₀)
    have hcU : Cell(schemeStack W.base, S;
        (schemeStackMap (qW ≫ aR ≫ v₀)).vcomp U_arb.toBase, W.toBase) := by
      rw [schemeStackMap_comp_eq qW (aR ≫ v₀)]
      change Cell(schemeStack W.base, S;
        (pqW.vcomp pAV).vcomp pU, W.toBase)
      refine (α_ pqW pAV pU).trans ?_
      exact eW
    have hcX : Cell(schemeStack W.base, S;
        (schemeStackMap (qW ≫ uR)).vcomp ((U x).toBase), W.toBase) := by
      rw [schemeStackMap_comp_eq qW uR]
      change Cell(schemeStack W.base, S;
        (pqW.vcomp pUR).vcomp pvx, W.toBase)
      refine (α_ pqW pUR pvx).trans ?_
      refine (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) pqW eR.symm).trans ?_
      exact eW
    refine ⟨W, x, qW ≫ aR ≫ v₀, qW ≫ uR, hW_aff, hm_et, ⟨w, ?_⟩, ⟨hcU⟩, ⟨hcX⟩⟩
    change v₀ (pullback.fst u₀ (r x) (i₀ (qW w))) = s
    rw [hw, hy₁, hw₀, hy₀]
  let W_s : U_arb.base → NodalSchemeChart f := fun s => (hcov_pt s).choose
  let x_s : U_arb.base → A := fun s => (hcov_pt s).choose_spec.choose
  let m_s : ∀ s : U_arb.base, (W_s s).base ⟶ U_arb.base :=
    fun s => (hcov_pt s).choose_spec.choose_spec.choose
  let n_s : ∀ s : U_arb.base, (W_s s).base ⟶ (U (x_s s)).base :=
    fun s => (hcov_pt s).choose_spec.choose_spec.choose_spec.choose
  have hWs_aff (s : U_arb.base) : IsAffine (W_s s).base :=
    (hcov_pt s).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hms_et (s : U_arb.base) : Etale (m_s s) :=
    (hcov_pt s).choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hms_hit (s : U_arb.base) : ∃ w : (W_s s).base, m_s s w = s :=
    (hcov_pt s).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hcU_ex (s : U_arb.base) :=
    (hcov_pt s).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
  have hcX_ex (s : U_arb.base) :=
    (hcov_pt s).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
  -- Step 3a: On every `W_s`, `L(m_s).map β_lhs = L(m_s).map (α U_arb)` by `hc` and pasting.
  have hL_eq : ∀ s : U_arb.base,
      (ringedToposTotalLeftPullback (Oet[schemeStack U_arb.base]) (Oet[schemeStack (W_s s).base])
          E[schemeStackMap (m_s s), DM[U_arb.base], DM[(W_s s).base]]).map β_lhs =
        (ringedToposTotalLeftPullback (Oet[schemeStack U_arb.base]) (Oet[schemeStack (W_s s).base])
          E[schemeStackMap (m_s s), DM[U_arb.base], DM[(W_s s).base]]).map (α U_arb) := by
    intro s
    obtain ⟨cU⟩ := hcU_ex s
    obtain ⟨cX⟩ := hcX_ex s
    obtain ⟨kU, sqU, cCellU, hcohU⟩ :=
      exists_nodalChartRefinement_of_baseMap U_arb (W_s s) (m_s s) cU
    obtain ⟨kX, sqX, cCellX, hcohX⟩ :=
      exists_nodalChartRefinement_of_baseMap (U (x_s s)) (W_s s) (n_s s) cX
    let rU : NodalChartRefinement U_arb (W_s s) := ⟨m_s s, kU, sqU, cU, cCellU, hcohU⟩
    let rX : NodalChartRefinement (U (x_s s)) (W_s s) := ⟨n_s s, kX, sqX, cX, cCellX, hcohX⟩
    have hpaste_tau : ∀ {T₁ T₂ : Scheme.{u}}
        (a₁ : StackInGroupoids.Hom (schemeStack T₁) S)
        (b₁ : T₂ ⟶ T₁)
        (c₁ : StackInGroupoids.Hom (schemeStack T₂) S)
        (γ₁ : Cell(schemeStack T₂, S; (schemeStackMap b₁).vcomp a₁, c₁)),
        (dmEtaleDerivedTriangleComparison a₁ (schemeStackMap b₁) c₁ γ₁
            DM[T₁] hS DM[T₂]).inv.app K ≫
          (ringedToposTotalLeftPullback (Oet[schemeStack T₁]) (Oet[schemeStack T₂])
            E[schemeStackMap b₁, DM[T₁], DM[T₂]]).map
            ((ringedToposTotalLeftPullback (Oet[S]) (Oet[schemeStack T₁])
              E[a₁, hS, DM[T₁]]).map τ ≫ etaleStructureSheafPullback a₁ hS DM[T₁]) ≫
          etaleStructureSheafPullback (schemeStackMap b₁) DM[T₁] DM[T₂] =
        (ringedToposTotalLeftPullback (Oet[S]) (Oet[schemeStack T₂])
          E[c₁, hS, DM[T₂]]).map τ ≫ etaleStructureSheafPullback c₁ hS DM[T₂] := by
      intro T₁ T₂ a₁ b₁ c₁ γ₁
      let χ₁ := dmEtaleDerivedTriangleComparison a₁ (schemeStackMap b₁) c₁ γ₁ DM[T₁] hS DM[T₂]
      rw [Functor.map_comp, Category.assoc,
        ← etaleStructureSheafPullback_paste a₁ (schemeStackMap b₁) c₁ γ₁ DM[T₁] hS DM[T₂]]
      have hnat := χ₁.inv.naturality τ
      change (ringedToposTotalLeftPullback (Oet[S]) (Oet[schemeStack T₂]) E[c₁, hS, DM[T₂]]).map τ ≫
          χ₁.inv.app Unit[S] =
        χ₁.inv.app K ≫
          (ringedToposTotalLeftPullback (Oet[schemeStack T₁]) (Oet[schemeStack T₂])
            E[schemeStackMap b₁, DM[T₁], DM[T₂]]).map
            ((ringedToposTotalLeftPullback (Oet[S]) (Oet[schemeStack T₁])
              E[a₁, hS, DM[T₁]]).map τ) at hnat
      rw [← Category.assoc, ← Category.assoc, ← hnat]
      simp only [Category.assoc]
      rw [Iso.inv_hom_id_app_assoc]
    let χU := dmEtaleDerivedTriangleComparison U_arb.toBase (schemeStackMap (m_s s)) (W_s s).toBase
      cU DM[U_arb.base] hS DM[(W_s s).base]
    have heq_full :
        χU.inv.app K ≫
          (ringedToposTotalLeftPullback (Oet[schemeStack U_arb.base]) (Oet[schemeStack (W_s s).base])
            E[schemeStackMap (m_s s), DM[U_arb.base], DM[(W_s s).base]]).map β_lhs ≫
          etaleStructureSheafPullback (schemeStackMap (m_s s)) DM[U_arb.base] DM[(W_s s).base] =
        χU.inv.app K ≫
          (ringedToposTotalLeftPullback (Oet[schemeStack U_arb.base]) (Oet[schemeStack (W_s s).base])
            E[schemeStackMap (m_s s), DM[U_arb.base], DM[(W_s s).base]]).map (α U_arb) ≫
          etaleStructureSheafPullback (schemeStackMap (m_s s)) DM[U_arb.base] DM[(W_s s).base] := by
      rw [hpaste_tau U_arb.toBase (m_s s) (W_s s).toBase cU,
        ← hpaste_tau ((U (x_s s)).toBase) (n_s s) (W_s s).toBase cX,
        hτ_atlas (x_s s), hc rX (hWs_aff s) (hAff (x_s s)),
        ← hc rU (hWs_aff s) hU_aff]
    have : IsIso (etaleStructureSheafPullback (schemeStackMap (m_s s))
        DM[U_arb.base] DM[(W_s s).base]) :=
      etaleStructureSheafPullback_isIso (schemeStackMap (m_s s)) DM[U_arb.base] DM[(W_s s).base]
    have heq_mid := (cancel_epi (χU.inv.app K)).mp heq_full
    exact (cancel_mono (etaleStructureSheafPullback (schemeStackMap (m_s s))
      DM[U_arb.base] DM[(W_s s).base])).mp heq_mid
  -- Step 3b: Deduce `β_lhs = α U_arb` via `jointEtaleCharts_jointlyReflectIsomorphisms` and `H⁰`.
  have hLE_U : ((L(E[U_arb.toBase, hS, DM[U_arb.base]])).obj K).IsLE 0 :=
    (CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures (Oet[S])
      (Oet[schemeStack U_arb.base]) E[U_arb.toBase, hS, DM[U_arb.base]]).2.1 0 K hle
  refine Stacks.AlgebraicGeometry.TopDegreeBaseChange.hom_ext_singleFunctor_of_isLE
    ((L(E[U_arb.toBase, hS, DM[U_arb.base]])).obj K) 0 hLE_U
    (SheafOfModules.unit (ringCatSheaf (Oet[schemeStack U_arb.base]))) ?_
  let vU : ∀ s : U_arb.base,
      StackInGroupoids.Hom (schemeStack (W_s s).base) (schemeStack U_arb.base) :=
    fun s => schemeStackMap (m_s s)
  have hvU : ∀ s : U_arb.base, IsRepresentableWith (HoldsViaSome @Etale) (vU s) := by
    intro s
    have : Etale (m_s s) := hms_et s
    exact HodgeAtoms.Stack.schemeStackMap_representableEtale (m_s s)
  have hjoint_U : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (schemeStack U_arb.base)) (x : T),
      ∃ (s : U_arb.base) (R : SpaceRep (vU s) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x := by
    intro T t x
    let gT : T ⟶ U_arb.base := yoneda.preimage (homOfStrongTrans t)
    have hgT : yoneda.map gT = homOfStrongTrans t := yoneda.map_preimage _
    let s : U_arb.base := gT x
    obtain ⟨w, hw⟩ := hms_hit s
    obtain ⟨R, _⟩ := (hvU s).2.2 T t
    obtain ⟨q, -, hq₂⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := m_s s) (g := gT) w x hw
    let P : Scheme.{u} := pullback (m_s s) gT
    let k : P ⟶ (W_s s).base := pullback.fst (m_s s) gT
    let l : P ⟶ T := pullback.snd (m_s s) gT
    have he_t : Cell(schemeStack T, schemeStack U_arb.base; schemeStackMap gT, t) := by
      rw [HodgeAtoms.schemeStackMap_def, hgT]
      exact mapNatTransHomOfStrongTransIso t
    let θ₁ : ((vU s).app ⟨Opposite.op P⟩).toFunctor.obj (ULift.up (Discrete.mk k)) ≅
        ((schemeStackMap gT).app ⟨Opposite.op P⟩).toFunctor.obj (ULift.up (Discrete.mk l)) :=
      eqToIso (by
        dsimp only [vU]
        change ((schemeStackMap (m_s s)).app ⟨Opposite.op P⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj ((W_s s).base))
              (Opposite.op P)).symm k) =
          ((schemeStackMap gT).app ⟨Opposite.op P⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T)
              (Opposite.op P)).symm l)
        have h1 := HodgeAtoms.Stack.schemeStackMap_app_obj_point (b := Opposite.op P) (m_s s) k
        have h2 := HodgeAtoms.Stack.schemeStackMap_app_obj_point (b := Opposite.op P) gT l
        have hc : k ≫ m_s s = l ≫ gT := by
          simpa only [k, l] using pullback.condition
        refine h1.trans ?_
        exact (congrArg (fun h : P ⟶ U_arb.base =>
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_arb.base)
            (Opposite.op P)).symm h) hc).trans h2.symm)
    let θ₂ : ((schemeStackMap gT).app ⟨Opposite.op P⟩).toFunctor.obj (ULift.up (Discrete.mk l)) ≅
        (t.app ⟨Opposite.op P⟩).toFunctor.obj (ULift.up (Discrete.mk l)) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp he_t ⟨Opposite.op P⟩)).app
        (ULift.up (Discrete.mk l))
    obtain ⟨mP, -, hmPBase⟩ := R.exists_map_of_iso k l (θ₁ ≪≫ θ₂)
    refine ⟨s, R, Points.map mP (schemePoint P q), ?_⟩
    rw [← pointsMap_comp, hmPBase, schemePoint_map]
    change schemePoint T (pullback.snd (m_s s) gT q) = schemePoint T x
    rw [hq₂]
  let Pmap (s : U_arb.base) :=
    modulePullback.{u + 1} (Oet[schemeStack U_arb.base]) (Oet[schemeStack ((W_s s).base)])
      E[vU s, DM[U_arb.base], DM[(W_s s).base]]
  let Lmap (s : U_arb.base) :=
    ringedToposTotalLeftPullback (Oet[schemeStack U_arb.base]) (Oet[schemeStack ((W_s s).base)])
      E[vU s, DM[U_arb.base], DM[(W_s s).base]]
  have hexact_U (s : U_arb.base) :=
    HodgeAtoms.Stack.etaleModulePullback_exact_and_kInjective (vU s) DM[U_arb.base] DM[(W_s s).base] (hvU s)
  have instLim (s : U_arb.base) : PreservesFiniteLimits (Pmap s) := (hexact_U s).1
  have instColim (s : U_arb.base) : PreservesFiniteColimits (Pmap s) := (hexact_U s).2.1
  have instAdd (s : U_arb.base) : (Pmap s).Additive := by
    have : PreservesFiniteLimits (Pmap s) := instLim s
    exact Functor.additive_of_preserves_binary_products (Pmap s)
  have hReflect : JointlyReflectIsomorphisms Pmap :=
    @jointEtaleCharts_jointlyReflectIsomorphisms (schemeStack U_arb.base) U_arb.base
      DM[U_arb.base] (fun s => (W_s s).base) vU hvU hjoint_U
      (fun s => DM[(W_s s).base]) instLim instColim
  have instPar (s : U_arb.base) : PreservesLimitsOfShape WalkingParallelPair (Pmap s) :=
    (instLim s).preservesFiniteLimits WalkingParallelPair
  have hFaithful : JointlyFaithful Pmap :=
    @JointlyReflectIsomorphisms.jointlyFaithful _ _ _ _ _ Pmap hReflect instPar _
  apply hFaithful.map_injective
  intro s
  have : PreservesFiniteLimits (Pmap s) := instLim s
  have : PreservesFiniteColimits (Pmap s) := instColim s
  have : (Pmap s).Additive := instAdd s
  have hStr := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
    (Oet[schemeStack U_arb.base]) (Oet[schemeStack ((W_s s).base)]) E[vU s, DM[U_arb.base], DM[(W_s s).base]]
  obtain ⟨hIso, -⟩ := hStr.2.2
  let eLift : (Pmap s).mapDerivedCategory ≅ Lmap s := @asIso _ _ _ _ _ hIso
  let e : Lmap s ⋙ H₀[schemeStack ((W_s s).base)] ≅ H₀[schemeStack U_arb.base] ⋙ Pmap s :=
    Functor.isoWhiskerRight eLift.symm _ ≪≫
      (Functor.mapDerivedCategoryCompHomologyFunctorIso (Pmap s)) 0
  have hnat : ∀ φ_arr : (L(E[U_arb.toBase, hS, DM[U_arb.base]])).obj K ⟶
        Unit[schemeStack U_arb.base],
      (Pmap s).map ((H₀[schemeStack U_arb.base]).map φ_arr) =
        e.inv.app ((L(E[U_arb.toBase, hS, DM[U_arb.base]])).obj K) ≫
          (H₀[schemeStack ((W_s s).base)]).map ((Lmap s).map φ_arr) ≫
          e.hom.app (Unit[schemeStack U_arb.base]) := by
    intro φ_arr
    have hf_nat := e.hom.naturality φ_arr
    change (H₀[schemeStack ((W_s s).base)]).map ((Lmap s).map φ_arr) ≫
        e.hom.app (Unit[schemeStack U_arb.base]) =
      e.hom.app ((L(E[U_arb.toBase, hS, DM[U_arb.base]])).obj K) ≫
        (Pmap s).map ((H₀[schemeStack U_arb.base]).map φ_arr) at hf_nat
    rw [hf_nat, Iso.inv_hom_id_app_assoc]
  rw [hnat β_lhs, hnat (α U_arb), hL_eq s]

end HodgeAtoms
