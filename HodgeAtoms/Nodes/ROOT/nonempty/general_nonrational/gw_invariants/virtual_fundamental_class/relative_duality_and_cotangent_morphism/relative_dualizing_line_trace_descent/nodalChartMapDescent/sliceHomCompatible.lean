module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopDegreePullbackNaturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalSchemeChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalChartRefinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent.refinementOfBaseMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent.trianglePullbackCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent.sliceHomCompat
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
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

/-- On the small étale site of `S`, the sieve on any object `Q` generated by morphisms from
affine nodal scheme charts of `f` is a covering sieve. -/
theorem nodalChartMapDescent_sieve_mem {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S}
    (hS : IsDeligneMumford S)
    (hf : hasAffineNodalSchemeCharts f)
    (Q : AlgebraicSpaceEtaleObject S.toSchPseudofunctor) :
    Sieve.generate (fun Z' _ =>
      ∃ (W : NodalSchemeChart f) (_ : IsAffine W.base)
        (hvW : IsRepresentableWith (HoldsViaSome @Etale) W.toBase),
        Z' = ⟨AlgSpace.ofScheme.obj W.base, W.toBase, hvW⟩) ∈
      etaleTopology S.toSchPseudofunctor Q := by
  let R_Q : Presieve Q := fun Z' _ =>
    ∃ (W : NodalSchemeChart f) (_ : IsAffine W.base)
      (hvW : IsRepresentableWith (HoldsViaSome @Etale) W.toBase),
      Z' = ⟨AlgSpace.ofScheme.obj W.base, W.toBase, hvW⟩
  apply HodgeAtoms.Stack.etaleTopology_sieve_mem_of_pointSurj
  · intro Z' g' _
    exact HodgeAtoms.Stack.etaleSiteHom_isEtale S hS g'
  · intro ptQ
    obtain ⟨UQ, aQ, haQ⟩ := Q.V.property.exists_etaleAtlas
    obtain ⟨uQ, huQ⟩ := HodgeAtoms.Stack.etaleAtlas_points_surjective aQ haQ ptQ
    let tQ : StackInGroupoids.Hom (schemeStack UQ) S := (ofPresheafHom aQ).vcomp Q.v
    obtain ⟨W, rW, hW_aff, hrW_et, ⟨w, hw⟩, ⟨eW⟩⟩ :=
      (hasAffineNodalSchemeCharts_iff f).mp hf UQ tQ uQ
    let φQ : yoneda.obj W.base ⟶ Q.V.obj := yoneda.map rW ≫ aQ
    have : (MorphismProperty.presheaf (@Etale :
        MorphismProperty Scheme.{u})).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (P := @Etale) (F := yoneda)
    have hφQ_et : MorphismProperty.presheaf @Etale φQ :=
      MorphismProperty.comp_mem (MorphismProperty.presheaf @Etale) (yoneda.map rW) aQ
        (MorphismProperty.relative_map (P := @Etale) (F := yoneda) hrW_et) haQ.etale
    have hvQ_et : IsRepresentableWith (HoldsViaSome @Etale)
        ((ofPresheafHom φQ).vcomp Q.v) :=
      HodgeAtoms.Stack.compositionRepresentableEtale (ofPresheafHom φQ) Q.v
        (HodgeAtoms.Stack.isRepresentableEtale_of_presheaf φQ hφQ_et) Q.isEtale
    have hφ_comp : ofPresheafHom φQ =
        (schemeStackMap rW).vcomp (ofPresheafHom aQ) := by
      rw [schemeStackMap_def]
      exact HodgeAtoms.Stack.ofPresheafHom_comp_algSpace
        (A := AlgSpace.ofScheme.obj W.base)
        (B := AlgSpace.ofScheme.obj UQ) (C := Q.V)
        (AlgSpace.ofScheme.map rW).hom aQ
    have heQ_eq : (ofPresheafHom φQ).vcomp Q.v =
        (schemeStackMap rW).vcomp tQ := by
      dsimp only [tQ]
      rw [hφ_comp]
      exact HodgeAtoms.Stack.strongTrans_vcomp_assoc
        (schemeStackMap rW) (ofPresheafHom aQ) Q.v
    let eQ : Cell(schemeStack W.base, S; (ofPresheafHom φQ).vcomp Q.v, W.toBase) :=
      eqToIso heQ_eq ≪≫ eW
    have hvW : IsRepresentableWith (HoldsViaSome @Etale) W.toBase :=
      HodgeAtoms.Stack.isRepresentableWith_of_iso eQ hvQ_et
    let ZW : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj W.base, W.toBase, hvW⟩
    let q : ZW ⟶ Q := ⟨⟨φQ⟩, eQ.symm⟩
    refine ⟨ZW, q, Sieve.le_generate R_Q _ q ⟨W, hW_aff, hvW, rfl⟩,
      schemePoint W.base w, ?_⟩
    change Points.map (yoneda.map rW ≫ aQ) (schemePoint W.base w) = ptQ
    rw [pointsMap_comp, schemePoint_map, hw]
    exact huQ

/-- Given an étale covering family of affine nodal charts of `f` over `S` and compatible chart
derived maps `α` out of a nonpositive complex `K`, there is a global derived map `τ : K ⟶ Unit[S]`
inducing `α` on every chart in the family. -/
theorem nodalChartMapDescent_atlasGluing {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S}
    (hS : IsDeligneMumford S)
    (hf : hasAffineNodalSchemeCharts f)
    (K : DerivedCategory (Mod[S])) (hle : K.IsLE 0)
    (α : ∀ U : NodalSchemeChart f, (L(E[U.toBase, hS, DM[U.base]])).obj K ⟶ Unit[schemeStack U.base])
    (hc : ∀ {U V} (r : NodalChartRefinement U V), IsAffine V.base → IsAffine U.base →
      (dmEtaleDerivedTriangleComparison U.toBase (schemeStackMap r.baseMap) V.toBase
        r.baseCell DM[U.base] hS DM[V.base]).inv.app K ≫
        (L(E[schemeStackMap r.baseMap, DM[U.base], DM[V.base]])).map (α U) ≫
          etaleStructureSheafPullback (schemeStackMap r.baseMap) DM[U.base] DM[V.base] = α V)
    {A : Type u}
    (U : A → NodalSchemeChart f)
    (hAff : ∀ x : A, IsAffine (U x).base)
    (hv : ∀ x : A, IsRepresentableWith (HoldsViaSome @Etale) (U x).toBase)
    (hcover : (etaleTopology S.toSchPseudofunctor).CoversTop
      (fun x : A => ⟨AlgSpace.ofScheme.obj (U x).base, (U x).toBase, hv x⟩)) :
    ∃ τ : K ⟶ Unit[S], ∀ x : A,
      (L(E[(U x).toBase, hS, DM[(U x).base]])).map τ ≫
        etaleStructureSheafPullback (U x).toBase hS DM[(U x).base] = α (U x) := by
  let V : A → Scheme.{u} := fun x => (U x).base
  let v : ∀ x : A, StackInGroupoids.Hom (schemeStack (V x)) S := fun x => (U x).toBase
  let Z : A → AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
    fun x => ⟨AlgSpace.ofScheme.obj (V x), v x, hv x⟩
  let M : Mod[S] := (H₀[S]).obj K
  let U₀ : Mod[S] := SheafOfModules.unit (ringCatSheaf (Oet[S]))
  let κ := Stacks.AlgebraicGeometry.TopDegreeBaseChange.topDegreeSingleMap K 0 hle
  have hg_ex (x : A) := etaleChartDerivedMap_existsUnique
    (T := schemeStack (V x)) hS DM[V x] (v x) (hv x) K hle (α (U x))
  let g (x : A) : (modulePullback (Oet[S]) (Oet[schemeStack (V x)]) E[v x, hS, DM[V x]]).obj M ⟶
      (modulePullback (Oet[S]) (Oet[schemeStack (V x)]) E[v x, hS, DM[V x]]).obj U₀ :=
    (hg_ex x).choose
  have hg (x : A) := (hg_ex x).choose_spec.1
  have hc_ex (x : A) :=
    HodgeAtoms.Stack.etalePostcomp_isContinuous (Y := schemeStack (V x)) hS DM[V x] (v x) (hv x)
  have hC_ex (x : A) :=
    HodgeAtoms.Stack.etalePostcompPullbackIso_exists_evalForm
      (Y := schemeStack (V x)) hS DM[V x] (v x) (hv x) (hc_ex x)
  let C (x : A) := (hC_ex x).choose
  have hC (x : A) := (hC_ex x).choose_spec
  let φ (x : A) : M.over (Z x) ⟶ U₀.over (Z x) :=
    sliceHomOfPostcomp hS (v x) (hv x) (hc_ex x) (C x) M U₀ (g x)
  have hcompat :
      (show Presheaf.FamilyOfElementsOnObjects (M.val.linearHom U₀).obj Z from
        fun x => (M.linearHomObjEquiv U₀ (Z x)).symm (φ x)).IsCompatible := by
    intro Q i j fi fj
    let R_Q : Presieve Q := fun Z' _ =>
      ∃ (W : NodalSchemeChart f) (_ : IsAffine W.base)
        (hvW : IsRepresentableWith (HoldsViaSome @Etale) W.toBase),
        Z' = ⟨AlgSpace.ofScheme.obj W.base, W.toBase, hvW⟩
    let S_cov : Sieve Q := Sieve.generate R_Q
    have hS_cov : S_cov ∈ etaleTopology S.toSchPseudofunctor Q :=
      nodalChartMapDescent_sieve_mem hS hf Q
    have hSep : Presieve.IsSeparatedFor (M.val.linearHom U₀).obj S_cov.arrows :=
      ((isSheaf_iff_isSheaf_of_type _ _).mp (M.val.linearHom U₀).property).isSeparated
        S_cov hS_cov
    apply hSep.ext
    intro Z' q hq
    obtain ⟨Z₀, h_arr, q₀, ⟨W, hW_aff, hvW, rfl⟩, rfl⟩ := hq
    let ZW : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj W.base, W.toBase, hvW⟩
    obtain ⟨gW, hgW, _⟩ := etaleChartDerivedMap_existsUnique (T := schemeStack W.base)
      hS DM[W.base] W.toBase hvW K hle (α W)
    have hcW := HodgeAtoms.Stack.etalePostcomp_isContinuous
      (Y := schemeStack W.base) hS DM[W.base] W.toBase hvW
    obtain ⟨CW, hCW⟩ := HodgeAtoms.Stack.etalePostcompPullbackIso_exists_evalForm
      (Y := schemeStack W.base) hS DM[W.base] W.toBase hvW hcW
    let φW : M.over ZW ⟶ U₀.over ZW :=
      sliceHomOfPostcomp hS W.toBase hvW hcW CW M U₀ gW
    have hleg : ∀ (idx : A) (k : ZW ⟶ Z idx),
        (M.val.linearHom U₀).obj.map k.op ((M.linearHomObjEquiv U₀ (Z idx)).symm (φ idx)) =
          (M.linearHomObjEquiv U₀ ZW).symm φW := by
      intro idx k
      let m : W.base ⟶ V idx := yoneda.preimage k.φ.hom
      have hm : yoneda.map m = k.φ.hom := yoneda.map_preimage k.φ.hom
      let γ : Cell(schemeStack W.base, S; (schemeStackMap m).vcomp (v idx), W.toBase) :=
        eqToIso (by rw [HodgeAtoms.schemeStackMap_def, hm]; rfl) ≪≫ k.iso.symm
      obtain ⟨k_c, sq, cCell, hcoh⟩ :=
        exists_nodalChartRefinement_of_baseMap (U idx) W m γ
      let ref : NodalChartRefinement (U idx) W := ⟨m, k_c, sq, γ, cCell, hcoh⟩
      have hhc := hc ref hW_aff (hAff idx)
      have hm_et : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap m) := by
        have hk_et : IsEtaleSpaceHom k.φ := etaleSiteHom_isEtale S hS k
        rw [isEtaleSpaceHom_iff] at hk_et
        rw [HodgeAtoms.schemeStackMap_def, hm]
        exact hk_et
      have hmod := etaleChartDerivedMap_triangle_compat
        (X := schemeStack (V idx)) (T := schemeStack W.base)
        DM[V idx] hS DM[W.base]
        (v idx) (hv idx) (schemeStackMap m) hm_et W.toBase γ K hle (α (U idx)) (α W)
        hhc (g idx) (hg idx) gW hgW
      exact sliceHomOfPostcomp_compat hS (v idx) (hv idx) W.toBase hvW
        k m hm γ rfl (hc_ex idx) (C idx) (hC idx) hcW CW hCW M U₀ (g idx) gW hmod
    have hq0_eq :
        (M.val.linearHom U₀).obj.map q₀.op
            ((M.val.linearHom U₀).obj.map fi.op ((M.linearHomObjEquiv U₀ (Z i)).symm (φ i))) =
          (M.val.linearHom U₀).obj.map q₀.op
            ((M.val.linearHom U₀).obj.map fj.op ((M.linearHomObjEquiv U₀ (Z j)).symm (φ j))) := by
      have hcomp : ∀ {A₁ B₁ C₁ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
          (a₁ : A₁ ⟶ B₁) (b₁ : B₁ ⟶ C₁) (s₁ : (M.val.linearHom U₀).obj.obj (op C₁)),
          (M.val.linearHom U₀).obj.map a₁.op ((M.val.linearHom U₀).obj.map b₁.op s₁) =
            (M.val.linearHom U₀).obj.map (a₁ ≫ b₁).op s₁ := by
        intro A₁ B₁ C₁ a₁ b₁ s₁
        rw [op_comp, Functor.map_comp]
        rfl
      rw [hcomp q₀ fi, hcomp q₀ fj, hleg i (q₀ ≫ fi), hleg j (q₀ ≫ fj)]
    have hcomp_h : ∀ (s₁ : (M.val.linearHom U₀).obj.obj (op Q)),
        (M.val.linearHom U₀).obj.map (h_arr ≫ q₀).op s₁ =
          (M.val.linearHom U₀).obj.map h_arr.op ((M.val.linearHom U₀).obj.map q₀.op s₁) := by
      intro s₁
      rw [op_comp, Functor.map_comp]
      rfl
    rw [hcomp_h, hcomp_h, hq0_eq]
  obtain ⟨sec, hsec, _⟩ := hcompat.existsUnique_section hcover (M.val.linearHom U₀).property
  let t : M ⟶ U₀ := M.linearHomSectionsEquiv U₀ sec
  have ht_over (x : A) : t.over (Z x) = φ x := by
    apply (M.linearHomObjEquiv U₀ (Z x)).symm.injective
    have heq := congrArg (fun u => u.val (op (Z x)))
      ((M.linearHomSectionsEquiv U₀).symm_apply_apply sec)
    exact (SheafOfModules.linearHomSectionsEquiv_symm_apply M U₀ t (op (Z x))).symm.trans
      (heq.trans (hsec x))
  have ht_pull (x : A) :
      (modulePullback (Oet[S]) (Oet[schemeStack (V x)]) E[v x, hS, DM[V x]]).map t = g x :=
    sliceHomOfPostcomp_pullback_eq hS (v x) (hv x) (hc_ex x) (C x) M U₀ (g x) t (ht_over x)
  let τ : K ⟶ Unit[S] := κ ≫ (Single[S]).map t
  refine ⟨τ, fun x => ?_⟩
  let := modulePullbackMonoidal (Oet[S]) (Oet[schemeStack (V x)]) E[v x, hS, DM[V x]]
  dsimp only [τ]
  rw [Functor.map_comp, Category.assoc, etaleStructureSheafPullback_def (v x) hS DM[V x],
    ← Category.assoc _ (ringedToposSinglePullbackComparison E[v x, hS, DM[V x]] 0 U₀)]
  have hnat_t :=
    ringedToposSinglePullbackComparison_naturality E[v x, hS, DM[V x]] 0 t
  rw [hnat_t, Category.assoc, ← Functor.map_comp, ht_pull x]
  exact hg x

end HodgeAtoms
