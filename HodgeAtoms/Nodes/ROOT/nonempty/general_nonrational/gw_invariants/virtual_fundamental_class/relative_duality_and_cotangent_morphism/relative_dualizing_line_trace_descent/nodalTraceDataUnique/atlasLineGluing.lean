module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineCompatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_restrict
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent.refinementOfBaseMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent.sliceHomCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceDataUnique.chartRefinements
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceDataUnique.refinementCompatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceDataUnique.curveOverlapSieve
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => modulePullback _ _ m
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "DMs[" T "]" => schemeStack_isDeligneMumford T

private def chartLineRatioDMs
    {tr : SchemeNodalTraceFamily.{u}}
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    (D D' : NodalTraceData f hX hS tr) (W : NodalSchemeChart f) :
    (P(E[W.toCurve, hX, DMs[W.curve]])).obj D.line ⟶
      (P(E[W.toCurve, hX, DMs[W.curve]])).obj D'.line :=
  cast (by rw [show DM[W.curve] = DMs[W.curve] from Subsingleton.elim _ _])
    ((D.chart W).line.hom ≫ (D'.chart W).line.inv)

private theorem nodalTraceData_refinement_line_ratio_DMs
    (tr : SchemeNodalTraceFamily.{u}) (htr : IsNormalizedSchemeTraceFamily tr)
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    (D D' : NodalTraceData f hX hS tr)
    (hc : ∀ {U V} (r : NodalChartRefinement U V), r.lineCompatibility (D.chart U) (D.chart V))
    {U V : NodalSchemeChart f} (r : NodalChartRefinement U V) :
    let μ := (etaleModuleCompIso U.toCurve (schemeStackMap r.curveMap) hX
        DMs[U.curve] DMs[V.curve]).symm ≪≫
      etaleModuleTwoIso r.curveCell hX DMs[V.curve]
    μ.inv.app D.line ≫
      (P(E[schemeStackMap r.curveMap, DMs[U.curve], DMs[V.curve]])).map
        (chartLineRatioDMs D D' U) ≫
      μ.hom.app D'.line =
    chartLineRatioDMs D D' V := by
  have hraw := nodalTraceData_refinement_line_ratio tr htr D D' hc r
  have htr_mod : ∀ (h₁ : IsDeligneMumford (schemeStack U.curve))
      (h₂ : IsDeligneMumford (schemeStack V.curve))
      (e₁ : DM[U.curve] = h₁) (e₂ : DM[V.curve] = h₂),
      let μ := (etaleModuleCompIso U.toCurve (schemeStackMap r.curveMap) hX h₁ h₂).symm ≪≫
        etaleModuleTwoIso r.curveCell hX h₂
      μ.inv.app D.line ≫
        (P(E[schemeStackMap r.curveMap, h₁, h₂])).map
          (cast (by rw [e₁]) ((D.chart U).line.hom ≫ (D'.chart U).line.inv)) ≫
        μ.hom.app D'.line =
      cast (by rw [e₂]) ((D.chart V).line.hom ≫ (D'.chart V).line.inv) := by
    rintro _ _ rfl rfl
    exact hraw
  exact htr_mod DMs[U.curve] DMs[V.curve] (Subsingleton.elim _ _) (Subsingleton.elim _ _)

private theorem chartLineRatioDMs_pull_eq
    {tr : SchemeNodalTraceFamily.{u}}
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    (D D' : NodalTraceData f hX hS tr) (W : NodalSchemeChart f)
    (t : D.line ⟶ D'.line)
    (h : (P(E[W.toCurve, hX, DMs[W.curve]])).map t = chartLineRatioDMs D D' W) :
    (P(E[W.toCurve, hX, DM[W.curve]])).map t =
      (D.chart W).line.hom ≫ (D'.chart W).line.inv := by
  have htr_pull : ∀ (h₁ : IsDeligneMumford (schemeStack W.curve))
      (e₁ : DM[W.curve] = h₁),
      (P(E[W.toCurve, hX, h₁])).map t =
        cast (by rw [e₁]) ((D.chart W).line.hom ≫ (D'.chart W).line.inv) →
      (P(E[W.toCurve, hX, DM[W.curve]])).map t =
        (D.chart W).line.hom ≫ (D'.chart W).line.inv := by
    rintro _ rfl h0
    exact h0
  exact htr_pull DMs[W.curve] (Subsingleton.elim _ _) h

private theorem functor_iso_conj_map
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (τ : F ⋙ G ≅ H) {X Y : C} (f : X ⟶ Y) :
    τ.inv.app X ≫ G.map (F.map f) ≫ τ.hom.app Y = H.map f := by
  have hn := τ.inv.naturality f
  change H.map f ≫ τ.inv.app Y = τ.inv.app X ≫ G.map (F.map f) at hn
  rw [← Category.assoc, ← hn, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

private theorem cancel_iso_conj_eq
    {C : Type*} [Category* C] {X₁ X₂ Y₁ Y₂ : C}
    (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) {a b : X₁ ⟶ X₂}
    (h : e₁.inv ≫ a ≫ e₂.hom = e₁.inv ≫ b ≫ e₂.hom) : a = b :=
  (cancel_mono e₂.hom).mp ((cancel_epi e₁.inv).mp h)

private theorem nodalTraceData_chart_eq_of_refinement
    (tr : SchemeNodalTraceFamily.{u}) (htr : IsNormalizedSchemeTraceFamily tr)
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    (D D' : NodalTraceData f hX hS tr)
    (hc : ∀ {U V} (r : NodalChartRefinement U V), r.lineCompatibility (D.chart U) (D.chart V))
    (U_arb W U_x : NodalSchemeChart f)
    (rU : NodalChartRefinement U_arb W) (rX : NodalChartRefinement U_x W)
    (b_hom : D.line ⟶ D'.line)
    (hb_x : (P(E[U_x.toCurve, hX, DM[U_x.curve]])).map b_hom =
      (D.chart U_x).line.hom ≫ (D'.chart U_x).line.inv) :
    (P(E[schemeStackMap rU.curveMap, DM[U_arb.curve], DM[W.curve]])).map
        ((P(E[U_arb.toCurve, hX, DM[U_arb.curve]])).map b_hom) =
      (P(E[schemeStackMap rU.curveMap, DM[U_arb.curve], DM[W.curve]])).map
        ((D.chart U_arb).line.hom ≫ (D'.chart U_arb).line.inv) := by
  let τU := (etaleModuleCompIso U_arb.toCurve (schemeStackMap rU.curveMap) hX
      DM[U_arb.curve] DM[W.curve]).symm ≪≫
    etaleModuleTwoIso rU.curveCell hX DM[W.curve]
  let τX := (etaleModuleCompIso U_x.toCurve (schemeStackMap rX.curveMap) hX
      DM[U_x.curve] DM[W.curve]).symm ≪≫
    etaleModuleTwoIso rX.curveCell hX DM[W.curve]
  have hnatU := functor_iso_conj_map τU b_hom
  have hnatX := functor_iso_conj_map τX b_hom
  have hratU := nodalTraceData_refinement_line_ratio tr htr D D' hc rU
  have hratX := nodalTraceData_refinement_line_ratio tr htr D D' hc rX
  have h2 : (P(E[W.toCurve, hX, DM[W.curve]])).map b_hom =
      (D.chart W).line.hom ≫ (D'.chart W).line.inv :=
    hnatX.symm.trans ((congrArg (fun m => τX.inv.app D.line ≫
      (P(E[schemeStackMap rX.curveMap, DM[U_x.curve], DM[W.curve]])).map m ≫
      τX.hom.app D'.line) hb_x).trans hratX)
  have hfull : (τU.app D.line).inv ≫
        (P(E[schemeStackMap rU.curveMap, DM[U_arb.curve], DM[W.curve]])).map
          ((P(E[U_arb.toCurve, hX, DM[U_arb.curve]])).map b_hom) ≫ (τU.app D'.line).hom =
      (τU.app D.line).inv ≫
        (P(E[schemeStackMap rU.curveMap, DM[U_arb.curve], DM[W.curve]])).map
          ((D.chart U_arb).line.hom ≫ (D'.chart U_arb).line.inv) ≫ (τU.app D'.line).hom :=
    hnatU.trans (h2.trans hratU.symm)
  exact cancel_iso_conj_eq (τU.app D.line) (τU.app D'.line) hfull

/-- Glue the chartwise line ratios `(D.chart (U x)).line ≪≫ (D'.chart (U x)).line.symm` across
an étale covering family of nodal charts into a global morphism `D.line ⟶ D'.line`. -/
theorem nodalTraceData_lineHom_atlas
    (tr : SchemeNodalTraceFamily.{u}) (htr : IsNormalizedSchemeTraceFamily tr)
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    (D D' : NodalTraceData f hX hS tr)
    (hc : ∀ {U V} (r : NodalChartRefinement U V), r.lineCompatibility (D.chart U) (D.chart V))
    {A : Type u} (U : A → NodalSchemeChart f)
    (hvBase : ∀ x : A, IsRepresentableWith (HoldsViaSome @Etale) (U x).toBase)
    (hvCurve : ∀ x : A, IsRepresentableWith (HoldsViaSome @Etale) (U x).toCurve)
    (hcover : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun x : A => ⟨AlgSpace.ofScheme.obj (U x).curve, (U x).toCurve, hvCurve x⟩)) :
    ∃ t : D.line ⟶ D'.line, ∀ x : A,
      (P(E[(U x).toCurve, hX, DM[(U x).curve]])).map t =
        (D.chart (U x)).line.hom ≫ (D'.chart (U x)).line.inv := by
  let Z : A → AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    fun x => ⟨AlgSpace.ofScheme.obj (U x).curve, (U x).toCurve, hvCurve x⟩
  have hc_ex (x : A) :=
    HodgeAtoms.Stack.etalePostcomp_isContinuous
      (Y := schemeStack (U x).curve) hX DMs[(U x).curve] (U x).toCurve (hvCurve x)
  have hC_ex (x : A) :=
    HodgeAtoms.Stack.etalePostcompPullbackIso_exists_evalForm
      (Y := schemeStack (U x).curve) hX DMs[(U x).curve] (U x).toCurve (hvCurve x) (hc_ex x)
  let C (x : A) := (hC_ex x).choose
  have hC (x : A) := (hC_ex x).choose_spec
  let φ (x : A) : D.line.over (Z x) ⟶ D'.line.over (Z x) :=
    sliceHomOfPostcomp hX (U x).toCurve (hvCurve x) (hc_ex x) (C x) D.line D'.line
      (chartLineRatioDMs D D' (U x))
  have hcompat :
      (show Presheaf.FamilyOfElementsOnObjects (D.line.val.linearHom D'.line).obj Z from
        fun x => (D.line.linearHomObjEquiv D'.line (Z x)).symm (φ x)).IsCompatible := by
    intro Q i j fi fj
    let R_Q : Presieve Q := fun Z' q =>
      ∃ (W : NodalSchemeChart f)
        (hvW : IsRepresentableWith (HoldsViaSome @Etale) W.toCurve)
        (r_i : NodalChartRefinement (U i) W) (r_j : NodalChartRefinement (U j) W)
        (h : Z' ⟶ ⟨AlgSpace.ofScheme.obj W.curve, W.toCurve, hvW⟩),
        let ZW : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
          ⟨AlgSpace.ofScheme.obj W.curve, W.toCurve, hvW⟩
        let ki : ZW ⟶ Z i :=
          ⟨AlgSpace.ofScheme.map r_i.curveMap,
            r_i.curveCell.symm ≪≫ eqToIso (by rw [HodgeAtoms.schemeStackMap_def]; rfl)⟩
        let kj : ZW ⟶ Z j :=
          ⟨AlgSpace.ofScheme.map r_j.curveMap,
            r_j.curveCell.symm ≪≫ eqToIso (by rw [HodgeAtoms.schemeStackMap_def]; rfl)⟩
        q ≫ fi = h ≫ ki ∧ q ≫ fj = h ≫ kj
    let S_cov : Sieve Q := Sieve.generate R_Q
    have hS_cov : S_cov ∈ etaleTopology X.toSchPseudofunctor Q :=
      nodalAtlas_overlap_sieve_mem hX (U i) (U j) (hvBase i) (hvBase j) (hvCurve i) (hvCurve j)
        Q fi fj
    have hSep : Presieve.IsSeparatedFor (D.line.val.linearHom D'.line).obj S_cov.arrows :=
      ((isSheaf_iff_isSheaf_of_type _ _).mp (D.line.val.linearHom D'.line).property).isSeparated
        S_cov hS_cov
    apply hSep.ext
    intro Z' q hq
    obtain ⟨Z₀, h_arr, q₀, ⟨W, hvW, ri, rj, h_hom, hq_fi, hq_fj⟩, rfl⟩ := hq
    let ZW : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj W.curve, W.toCurve, hvW⟩
    let ki : ZW ⟶ Z i :=
      ⟨AlgSpace.ofScheme.map ri.curveMap,
        ri.curveCell.symm ≪≫ eqToIso (by rw [HodgeAtoms.schemeStackMap_def]; rfl)⟩
    let kj : ZW ⟶ Z j :=
      ⟨AlgSpace.ofScheme.map rj.curveMap,
        rj.curveCell.symm ≪≫ eqToIso (by rw [HodgeAtoms.schemeStackMap_def]; rfl)⟩
    have hcW := HodgeAtoms.Stack.etalePostcomp_isContinuous
      (Y := schemeStack W.curve) hX DMs[W.curve] W.toCurve hvW
    obtain ⟨CW, hCW⟩ := HodgeAtoms.Stack.etalePostcompPullbackIso_exists_evalForm
      (Y := schemeStack W.curve) hX DMs[W.curve] W.toCurve hvW hcW
    let φW : D.line.over ZW ⟶ D'.line.over ZW :=
      sliceHomOfPostcomp hX W.toCurve hvW hcW CW D.line D'.line (chartLineRatioDMs D D' W)
    have hleg : ∀ (idx : A) (ref : NodalChartRefinement (U idx) W)
        (k : ZW ⟶ Z idx)
        (hkφ : k.φ = AlgSpace.ofScheme.map ref.curveMap)
        (hkiso : k.iso = ref.curveCell.symm ≪≫ eqToIso (by rw [HodgeAtoms.schemeStackMap_def, hkφ]; rfl)),
        (D.line.val.linearHom D'.line).obj.map k.op ((D.line.linearHomObjEquiv D'.line (Z idx)).symm (φ idx)) =
          (D.line.linearHomObjEquiv D'.line ZW).symm φW := by
      intro idx ref k hkφ hkiso
      have hk_y : yoneda.map ref.curveMap = k.φ.hom := by
        rw [hkφ]; rfl
      have hγ_eq : ref.curveCell.hom =
          (eqToIso (by rw [HodgeAtoms.schemeStackMap_def, hk_y]; rfl) ≪≫ k.iso.symm).hom := by
        rw [hkiso]
        simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, eqToIso.hom,
          eqToIso.inv, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      have hrat_DMs := nodalTraceData_refinement_line_ratio_DMs tr htr D D' hc ref
      exact sliceHomOfPostcomp_compat hX (U idx).toCurve (hvCurve idx) W.toCurve hvW
        k ref.curveMap hk_y ref.curveCell hγ_eq
        (hc_ex idx) (C idx) (hC idx) hcW CW hCW D.line D'.line
        (chartLineRatioDMs D D' (U idx)) (chartLineRatioDMs D D' W) hrat_DMs
    have hcomp : ∀ {A₁ B₁ C₁ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
        (a₁ : A₁ ⟶ B₁) (b₁ : B₁ ⟶ C₁) (s₁ : (D.line.val.linearHom D'.line).obj.obj (op C₁)),
        (D.line.val.linearHom D'.line).obj.map a₁.op ((D.line.val.linearHom D'.line).obj.map b₁.op s₁) =
          (D.line.val.linearHom D'.line).obj.map (a₁ ≫ b₁).op s₁ := by
      intro A₁ B₁ C₁ a₁ b₁ s₁
      rw [op_comp, CategoryTheory.Functor.map_comp]
      rfl
    have hq0_eq :
        (D.line.val.linearHom D'.line).obj.map q₀.op
            ((D.line.val.linearHom D'.line).obj.map fi.op ((D.line.linearHomObjEquiv D'.line (Z i)).symm (φ i))) =
          (D.line.val.linearHom D'.line).obj.map q₀.op
            ((D.line.val.linearHom D'.line).obj.map fj.op ((D.line.linearHomObjEquiv D'.line (Z j)).symm (φ j))) := by
      rw [hcomp q₀ fi, hcomp q₀ fj, hq_fi, hq_fj, ← hcomp h_hom ki, ← hcomp h_hom kj,
        hleg i ri ki rfl rfl, hleg j rj kj rfl rfl]
    rw [← hcomp h_arr q₀, ← hcomp h_arr q₀, hq0_eq]
  obtain ⟨sec, hsec, _⟩ := hcompat.existsUnique_section hcover (D.line.val.linearHom D'.line).property
  let t : D.line ⟶ D'.line := D.line.linearHomSectionsEquiv D'.line sec
  refine ⟨t, fun x => ?_⟩
  have ht_over : t.over (Z x) = φ x := by
    apply (D.line.linearHomObjEquiv D'.line (Z x)).symm.injective
    have heq := congrArg (fun u => u.val (op (Z x)))
      ((D.line.linearHomSectionsEquiv D'.line).symm_apply_apply sec)
    exact (SheafOfModules.linearHomSectionsEquiv_symm_apply D.line D'.line t (op (Z x))).symm.trans
      (heq.trans (hsec x))
  have ht_pull :
      (P(E[(U x).toCurve, hX, DMs[(U x).curve]])).map t = chartLineRatioDMs D D' (U x) :=
    sliceHomOfPostcomp_pullback_eq hX (U x).toCurve (hvCurve x) (hc_ex x) (C x) D.line D'.line
      (chartLineRatioDMs D D' (U x)) t ht_over
  exact chartLineRatioDMs_pull_eq D D' (U x) t ht_pull

/-- Given two nodal trace data `D`, `D'` for a normalized scheme nodal trace family `tr`, where
`D` satisfies shifted line compatibility across all refinements, there exists a unique isomorphism
`b : D.line ≅ D'.line` matching the chartwise line comparisons on every nodal scheme chart. -/
theorem nodalTraceData_lineIso_existsUnique
    (tr : SchemeNodalTraceFamily.{u}) (htr : IsNormalizedSchemeTraceFamily tr)
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    (hf : hasAffineNodalSchemeCharts f)
    (D D' : NodalTraceData f hX hS tr)
    (hc : ∀ {U V} (r : NodalChartRefinement U V), r.lineCompatibility (D.chart U) (D.chart V)) :
    ∃! b : D.line ≅ D'.line,
      ∀ U : NodalSchemeChart f,
        (P(E[U.toCurve, hX, DM[U.curve]])).mapIso b ≪≫ (D'.chart U).line = (D.chart U).line := by
  classical
  -- Step 1: Build an étale scheme atlas of `S` refined pointwise by affine nodal charts `U x`.
  obtain ⟨A, a, haEt, haSurj⟩ := hS.exists_etale_atlas
  have hchart (x : A) := (hasAffineNodalSchemeCharts_iff f).mp hf A a x
  let U : A → NodalSchemeChart f := fun x => (hchart x).choose
  let r : ∀ x : A, (U x).base ⟶ A := fun x => (hchart x).choose_spec.choose
  have hrEt : ∀ x : A, Etale (r x) := fun x => (hchart x).choose_spec.choose_spec.2.1
  have hry : ∀ x : A, ∃ y : (U x).base, r x y = x :=
    fun x => (hchart x).choose_spec.choose_spec.2.2.1
  have hcell : ∀ x : A,
      Nonempty (Cell(schemeStack (U x).base, S; (schemeStackMap (r x)).vcomp a, (U x).toBase)) :=
    fun x => (hchart x).choose_spec.choose_spec.2.2.2
  have hvBase : ∀ x : A, IsRepresentableWith (HoldsViaSome @Etale) (U x).toBase := by
    intro x
    have : Etale (r x) := hrEt x
    have hcomp : IsRepresentableWith (HoldsViaSome @Etale) ((schemeStackMap (r x)).vcomp a) := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact HodgeAtoms.Stack.isRepresentableWith_etale_ofPresheafHom_vcomp (r x) a haEt
    obtain ⟨e⟩ := hcell x
    exact HodgeAtoms.Stack.isRepresentableWith_of_iso e hcomp
  have hvCurve : ∀ x : A, IsRepresentableWith (HoldsViaSome @Etale) (U x).toCurve :=
    fun x => nodalChart_toCurve_isRepresentableEtale (U x) (hvBase x)
  have hjointX := nodalAtlas_curve_jointCover A a haEt haSurj U r hry hcell hvCurve
  have hcoverX : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun x : A => ⟨AlgSpace.ofScheme.obj (U x).curve, (U x).toCurve, hvCurve x⟩) :=
    jointEtaleCharts_coversTop hX (fun x => (U x).curve) (fun x => (U x).toCurve) hvCurve hjointX
  -- Step 2: Glue `b_hom : D.line ⟶ D'.line` and `b_inv : D'.line ⟶ D.line` over the atlas.
  obtain ⟨b_hom, hb_hom⟩ := nodalTraceData_lineHom_atlas tr htr D D' hc U hvBase hvCurve hcoverX
  have hc' : ∀ {U V} (r : NodalChartRefinement U V), r.lineCompatibility (D'.chart U) (D'.chart V) :=
    fun r => nodalTraceData_lineCompatibility tr htr D' r
  obtain ⟨b_inv, hb_inv⟩ := nodalTraceData_lineHom_atlas tr htr D' D hc' U hvBase hvCurve hcoverX
  -- Joint faithfulness on `X` from the curve atlas.
  let Pmap (x : A) :=
    modulePullback.{u + 1} (Oet[X]) (Oet[schemeStack (U x).curve])
      E[(U x).toCurve, hX, DM[(U x).curve]]
  have hexactX (x : A) :=
    HodgeAtoms.Stack.etaleModulePullback_exact_and_kInjective
      (U x).toCurve hX DM[(U x).curve] (hvCurve x)
  have instLimX (x : A) : PreservesFiniteLimits (Pmap x) := (hexactX x).1
  have instColimX (x : A) : PreservesFiniteColimits (Pmap x) := (hexactX x).2.1
  have hReflectX : JointlyReflectIsomorphisms Pmap :=
    @jointEtaleCharts_jointlyReflectIsomorphisms X A hX (fun x => (U x).curve)
      (fun x => (U x).toCurve) hvCurve hjointX (fun x => DM[(U x).curve]) instLimX instColimX
  have instParX (x : A) : PreservesLimitsOfShape WalkingParallelPair (Pmap x) :=
    (instLimX x).preservesFiniteLimits WalkingParallelPair
  have hFaithfulX : JointlyFaithful Pmap :=
    @JointlyReflectIsomorphisms.jointlyFaithful _ _ _ _ _ Pmap hReflectX instParX _
  have h_hom_inv : b_hom ≫ b_inv = 𝟙 D.line := by
    apply hFaithfulX.map_injective
    intro x
    change (Pmap x).map (b_hom ≫ b_inv) = (Pmap x).map (𝟙 D.line)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hb_hom x, hb_inv x,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  have h_inv_hom : b_inv ≫ b_hom = 𝟙 D'.line := by
    apply hFaithfulX.map_injective
    intro x
    change (Pmap x).map (b_inv ≫ b_hom) = (Pmap x).map (𝟙 D'.line)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hb_inv x, hb_hom x,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  let b : D.line ≅ D'.line := ⟨b_hom, b_inv, h_hom_inv, h_inv_hom⟩
  -- Step 3: Extend agreement of `b` to EVERY nodal scheme chart `U_arb`.
  have hb_all : ∀ U_arb : NodalSchemeChart f,
      (P(E[U_arb.toCurve, hX, DM[U_arb.curve]])).mapIso b ≪≫ (D'.chart U_arb).line =
        (D.chart U_arb).line := by
    intro U_arb
    apply Iso.ext
    change (P(E[U_arb.toCurve, hX, DM[U_arb.curve]])).map b.hom ≫ (D'.chart U_arb).line.hom =
      (D.chart U_arb).line.hom
    apply (cancel_mono (D'.chart U_arb).line.inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    -- Cover `U_arb.base` by affine nodal charts `W_s` refining both `U_arb` and some `U (x_s)`.
    have hcov_pt : ∀ s : U_arb.base,
        ∃ (W : NodalSchemeChart f) (x : A)
          (m_s : W.base ⟶ U_arb.base) (n_s : W.base ⟶ (U x).base),
          Etale m_s ∧ (∃ w : W.base, m_s w = s) ∧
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
      let pR := schemeStackMap aR
      let pV := schemeStackMap v₀
      let pU := U_arb.toBase
      let pA := schemeStackMap u₀
      let pa := a
      let pUR := schemeStackMap uR
      let pRx := schemeStackMap (r x)
      let pvx := (U x).toBase
      have eR : Cell(schemeStack (Spec R₀), S;
          (schemeStackMap (aR ≫ v₀)).vcomp U_arb.toBase,
          (schemeStackMap uR).vcomp ((U x).toBase)) := by
        have eqR : pR.vcomp pA = pUR.vcomp pRx := by
          dsimp only [pR, pA, pUR, pRx]
          rw [← schemeStackMap_comp_eq, hcommR, schemeStackMap_comp_eq]
        exact eqToIso (congrArg (fun m => m.vcomp U_arb.toBase) (schemeStackMap_comp_eq aR v₀)) ≪≫
          Pseudofunctor.StrongTrans.associator pR pV pU ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) pR eV₀ ≪≫
          (Pseudofunctor.StrongTrans.associator pR pA pa).symm ≪≫
          eqToIso (congrArg (fun m => m.vcomp pa) eqR) ≪≫
          Pseudofunctor.StrongTrans.associator pUR pRx pa ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) pUR eU
      obtain ⟨W, qW, -, hqW_et, ⟨w, hw⟩, ⟨eW⟩⟩ :=
        (hasAffineNodalSchemeCharts_iff f).mp hf (Spec R₀)
          ((schemeStackMap (aR ≫ v₀)).vcomp U_arb.toBase) y₁
      have hm_et : Etale (qW ≫ aR ≫ v₀) := by
        have : Etale qW := hqW_et
        have : Etale aR := haR_et
        have : Etale v₀ := hv₀
        infer_instance
      let pqW := schemeStackMap qW
      let pAV := schemeStackMap (aR ≫ v₀)
      have hcU : Cell(schemeStack W.base, S;
          (schemeStackMap (qW ≫ aR ≫ v₀)).vcomp U_arb.toBase, W.toBase) :=
        eqToIso (congrArg (fun m => m.vcomp U_arb.toBase) (schemeStackMap_comp_eq qW (aR ≫ v₀))) ≪≫
          Pseudofunctor.StrongTrans.associator pqW pAV pU ≪≫ eW
      have hcX : Cell(schemeStack W.base, S;
          (schemeStackMap (qW ≫ uR)).vcomp ((U x).toBase), W.toBase) :=
        eqToIso (congrArg (fun m => m.vcomp (U x).toBase) (schemeStackMap_comp_eq qW uR)) ≪≫
          Pseudofunctor.StrongTrans.associator pqW pUR pvx ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) pqW eR.symm ≪≫ eW
      refine ⟨W, x, qW ≫ aR ≫ v₀, qW ≫ uR, hm_et, ⟨w, ?_⟩, ⟨hcU⟩, ⟨hcX⟩⟩
      change v₀ (pullback.fst u₀ (r x) (i₀ (qW w))) = s
      rw [hw, hy₁, hw₀, hy₀]
    let W_s : U_arb.base → NodalSchemeChart f := fun s => (hcov_pt s).choose
    let x_s : U_arb.base → A := fun s => (hcov_pt s).choose_spec.choose
    let m_s : ∀ s : U_arb.base, (W_s s).base ⟶ U_arb.base :=
      fun s => (hcov_pt s).choose_spec.choose_spec.choose
    let n_s : ∀ s : U_arb.base, (W_s s).base ⟶ (U (x_s s)).base :=
      fun s => (hcov_pt s).choose_spec.choose_spec.choose_spec.choose
    have hms_et (s : U_arb.base) : Etale (m_s s) :=
      (hcov_pt s).choose_spec.choose_spec.choose_spec.choose_spec.1
    have hms_hit (s : U_arb.base) : ∃ w : (W_s s).base, m_s s w = s :=
      (hcov_pt s).choose_spec.choose_spec.choose_spec.choose_spec.2.1
    have hcU_ex (s : U_arb.base) :=
      (hcov_pt s).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
    have hcX_ex (s : U_arb.base) :=
      (hcov_pt s).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
    -- Build refinements `rU s : U_arb → W_s s` and `rX s : U (x_s s) → W_s s`.
    have hrU_ex (s : U_arb.base) :=
      exists_nodalChartRefinement_of_baseMap U_arb (W_s s) (m_s s) (hcU_ex s).some
    let rU (s : U_arb.base) : NodalChartRefinement U_arb (W_s s) :=
      ⟨m_s s, (hrU_ex s).choose, (hrU_ex s).choose_spec.choose,
        (hcU_ex s).some, (hrU_ex s).choose_spec.choose_spec.choose,
        (hrU_ex s).choose_spec.choose_spec.choose_spec⟩
    have hrX_ex (s : U_arb.base) :=
      exists_nodalChartRefinement_of_baseMap (U (x_s s)) (W_s s) (n_s s) (hcX_ex s).some
    let rX (s : U_arb.base) : NodalChartRefinement (U (x_s s)) (W_s s) :=
      ⟨n_s s, (hrX_ex s).choose, (hrX_ex s).choose_spec.choose,
        (hcX_ex s).some, (hrX_ex s).choose_spec.choose_spec.choose,
        (hrX_ex s).choose_spec.choose_spec.choose_spec⟩
    -- Each `(rU s).curveMap : (W_s s).curve ⟶ U_arb.curve` is étale, and they cover `U_arb.curve`.
    have hkc_et (s : U_arb.base) : Etale (rU s).curveMap := by
      have : Etale (m_s s) := hms_et s
      exact MorphismProperty.of_isPullback (rU s).cartesian.flip inferInstance
    let vC (s : U_arb.base) : StackInGroupoids.Hom (schemeStack (W_s s).curve) (schemeStack U_arb.curve) :=
      schemeStackMap (rU s).curveMap
    have hvC (s : U_arb.base) : IsRepresentableWith (HoldsViaSome @Etale) (vC s) := by
      have : Etale (rU s).curveMap := hkc_et s
      exact HodgeAtoms.Stack.schemeStackMap_representableEtale (rU s).curveMap
    have hjoint_C : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) (schemeStack U_arb.curve)) (y : T),
        ∃ (s : U_arb.base) (R : SpaceRep (vC s) t) (z : Points R.space),
          Points.map R.toBase z = schemePoint T y := by
      intro T t y
      let gT : T ⟶ U_arb.curve := yoneda.preimage (homOfStrongTrans t)
      have hgT : yoneda.map gT = homOfStrongTrans t := yoneda.map_preimage _
      let c₀ : U_arb.curve := gT y
      let s : U_arb.base := U_arb.family c₀
      obtain ⟨w, hw⟩ := hms_hit s
      obtain ⟨q₀, hq₀1, -⟩ :=
        AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
          (f := U_arb.family) (g := m_s s) c₀ w hw.symm
      let ePb := (rU s).cartesian.isoPullback
      let wC : (W_s s).curve := ePb.inv q₀
      have hwC : (rU s).curveMap wC = c₀ := by
        have hcomp : ePb.inv ≫ (rU s).curveMap = pullback.fst U_arb.family (m_s s) := by
          rw [Iso.inv_comp_eq]
          exact (rU s).cartesian.isoPullback_hom_fst.symm
        have hpt := congrArg (fun m : pullback U_arb.family (m_s s) ⟶ U_arb.curve => m q₀) hcomp
        exact hpt.trans hq₀1
      obtain ⟨R, _⟩ := (hvC s).2.2 T t
      obtain ⟨q, -, hq₂⟩ :=
        AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
          (f := (rU s).curveMap) (g := gT) wC y hwC
      let P : Scheme.{u} := pullback (rU s).curveMap gT
      let k : P ⟶ (W_s s).curve := pullback.fst (rU s).curveMap gT
      let l : P ⟶ T := pullback.snd (rU s).curveMap gT
      have he_t : Cell(schemeStack T, schemeStack U_arb.curve; schemeStackMap gT, t) := by
        rw [HodgeAtoms.schemeStackMap_def, hgT]
        exact mapNatTransHomOfStrongTransIso t
      let θ₁ : ((vC s).app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk k)) ≅
          ((schemeStackMap gT).app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk l)) :=
        eqToIso (by
          dsimp only [vC]
          change ((schemeStackMap (rU s).curveMap).app ⟨op P⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (W_s s).curve) (op P)).symm k) =
            ((schemeStackMap gT).app ⟨op P⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op P)).symm l)
          have h1 := HodgeAtoms.Stack.schemeStackMap_app_obj_point (b := op P) (rU s).curveMap k
          have h2 := HodgeAtoms.Stack.schemeStackMap_app_obj_point (b := op P) gT l
          have hcond : k ≫ (rU s).curveMap = l ≫ gT := by simpa only [k, l] using pullback.condition
          exact h1.trans ((congrArg (fun h : P ⟶ U_arb.curve =>
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_arb.curve) (op P)).symm h)
              hcond).trans h2.symm))
      let θ₂ : ((schemeStackMap gT).app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk l)) ≅
          (t.app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk l)) :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp he_t ⟨op P⟩)).app
          (ULift.up (Discrete.mk l))
      obtain ⟨mP, -, hmPBase⟩ := R.exists_map_of_iso k l (θ₁ ≪≫ θ₂)
      refine ⟨s, R, Points.map mP (schemePoint P q), ?_⟩
      rw [← pointsMap_comp, hmPBase, schemePoint_map]
      change schemePoint T (pullback.snd (rU s).curveMap gT q) = schemePoint T y
      rw [hq₂]
    let PmapC (s : U_arb.base) :=
      modulePullback.{u + 1} (Oet[schemeStack U_arb.curve]) (Oet[schemeStack (W_s s).curve])
        E[vC s, DM[U_arb.curve], DM[(W_s s).curve]]
    have hexactC (s : U_arb.base) :=
      HodgeAtoms.Stack.etaleModulePullback_exact_and_kInjective
        (vC s) DM[U_arb.curve] DM[(W_s s).curve] (hvC s)
    have instLimC (s : U_arb.base) : PreservesFiniteLimits (PmapC s) := (hexactC s).1
    have instColimC (s : U_arb.base) : PreservesFiniteColimits (PmapC s) := (hexactC s).2.1
    have hReflectC : JointlyReflectIsomorphisms PmapC :=
      @jointEtaleCharts_jointlyReflectIsomorphisms (schemeStack U_arb.curve) U_arb.base
        DM[U_arb.curve] (fun s => (W_s s).curve) vC hvC hjoint_C
        (fun s => DM[(W_s s).curve]) instLimC instColimC
    have instParC (s : U_arb.base) : PreservesLimitsOfShape WalkingParallelPair (PmapC s) :=
      (instLimC s).preservesFiniteLimits WalkingParallelPair
    have hFaithfulC : JointlyFaithful PmapC :=
      @JointlyReflectIsomorphisms.jointlyFaithful _ _ _ _ _ PmapC hReflectC instParC _
    change (P(E[U_arb.toCurve, hX, DM[U_arb.curve]])).map b_hom =
      (D.chart U_arb).line.hom ≫ (D'.chart U_arb).line.inv
    apply hFaithfulC.map_injective
    intro s
    exact nodalTraceData_chart_eq_of_refinement tr htr D D' hc U_arb (W_s s) (U (x_s s))
      (rU s) (rX s) b_hom (hb_hom (x_s s))
  -- Step 4: Uniqueness of `b` by joint faithfulness on `X`.
  refine ⟨b, hb_all, fun b' hb' => ?_⟩
  apply Iso.ext
  apply hFaithfulX.map_injective
  intro x
  have h1 := congrArg Iso.hom (hb' (U x))
  have h2 := congrArg Iso.hom (hb_all (U x))
  change (Pmap x).map b'.hom ≫ (D'.chart (U x)).line.hom = (D.chart (U x)).line.hom at h1
  change (Pmap x).map b.hom ≫ (D'.chart (U x)).line.hom = (D.chart (U x)).line.hom at h2
  exact (cancel_mono (D'.chart (U x)).line.hom).mp (h1.trans h2.symm)

end HodgeAtoms
