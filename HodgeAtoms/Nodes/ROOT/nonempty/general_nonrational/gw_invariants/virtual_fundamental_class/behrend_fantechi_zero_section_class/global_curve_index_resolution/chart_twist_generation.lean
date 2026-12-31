module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.chart_h1_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.curve_index_chart_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_square_mate

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.exists_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_mate_equiv_app_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etaleSchemeChartPullbackSliceIsoGeneral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_case
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
import StacksFrontier.AlgebraicGeometry.Spaces.ChartRestrictionReflectsEpi
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import Mathlib.AlgebraicGeometry.Noetherian

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local instance] _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Cell(" A "," B ";" u "," v ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A)
    (G := StackInGroupoids.toSchPseudofunctor B)) u v

local notation "𝒪(" A ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor A)
local notation "dm(" T ")" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
set_option quotPrecheck false in
local notation "Mod(" A ")" => SheafOfModules.{1} (ringCatSheaf 𝒪(A))
set_option quotPrecheck false in
local notation "ZL(" T ")" => (zariskiLiftedCommRingSheaf.{0, 1} T).1

/-- Being an epimorphism of sheaves of modules on a Deligne–Mumford stack is étale-local:
if the module pullbacks along a covering family of étale scheme charts are all epimorphisms,
then the morphism itself is an epimorphism. -/
theorem epi_of_etaleSchemeCover_modulePullback
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {M N : Mod(X)} (g : M ⟶ N) {I : Type*}
    (T : I → Scheme.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (T i)) X)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (T i), t i, ht i⟩))
    (hg : ∀ i, Epi ((Sheaf.modulePullback 𝒪(X) 𝒪(schemeStack (T i))
      (inducedEtaleRingedToposMorphism (t i) hX dm(T i))).map g)) :
    Epi g := by
  refine Stacks.SheafOfModules.EpiMono.epi_of_coversTop_over g hcov (fun i => ?_)
  let V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (T i), t i, ht i⟩
  obtain ⟨eChart⟩ := HodgeAtoms.etaleSchemeChartPullbackSliceIsoGeneral hX (t i) (ht i)
  let Fnorm := normalChartSliceModules hX V
  have : Fnorm.IsEquivalence := normalChartSliceModules_isEquivalence_general hX V
  have : Epi ((Sheaf.modulePullback 𝒪(X) 𝒪(schemeStack (T i))
      (inducedEtaleRingedToposMorphism (t i) hX dm(T i))).map g) := hg i
  have hnat := eChart.hom.naturality g
  have hfac : eChart.inv.app M ≫
      (Sheaf.modulePullback 𝒪(X) 𝒪(schemeStack (T i))
        (inducedEtaleRingedToposMorphism (t i) hX dm(T i))).map g ≫
      eChart.hom.app N = Fnorm.map (g.over V) := by
    rw [hnat]
    simp
    rfl
  have : Epi ((Sheaf.modulePullback 𝒪(X) 𝒪(schemeStack (T i))
        (inducedEtaleRingedToposMorphism (t i) hX dm(T i))).map g ≫
      eChart.hom.app N) := epi_comp _ _
  have hEpiMap : Epi (Fnorm.map (g.over V)) := by
    rw [← hfac]
    exact epi_comp _ _
  exact Functor.epi_of_epi_map Fnorm hEpiMap

/-- If a module `M` on the small étale site of `D` receives an epimorphism from a finite
coproduct of copies of the tensor unit `𝒪_D`, then for any scheme morphism `p : D → T`, the
counit `p^* p_* M ⟶ M` of the small-étale module pullback–direct image adjunction is an
epimorphism. -/
theorem epi_counit_of_finiteCoproduct_unit_epi
    {T D : Scheme.{0}} (p : D ⟶ T) (M : Mod(schemeStack D))
    {m : ℕ} (ψ : (∐ fun _ : Fin m => 𝟙_ Mod(schemeStack D)) ⟶ M) [Epi ψ] :
    Epi ((Sheaf.modulePullbackDirectImageAdjunction 𝒪(schemeStack T) 𝒪(schemeStack D)
      (inducedEtaleRingedToposMorphism (schemeStackMap p) dm(T) dm(D))).counit.app M) := by
  let φp := inducedEtaleRingedToposMorphism (schemeStackMap p) dm(T) dm(D)
  let pullp := Sheaf.modulePullback 𝒪(schemeStack T) 𝒪(schemeStack D) φp
  let adjp := Sheaf.modulePullbackDirectImageAdjunction 𝒪(schemeStack T) 𝒪(schemeStack D) φp
  let : pullp.Monoidal := Sheaf.modulePullbackMonoidal 𝒪(schemeStack T) 𝒪(schemeStack D) φp
  have : PreservesColimitsOfSize.{1, 1} pullp := adjp.leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{0, 0} pullp :=
    preservesColimitsOfSize_shrink.{0, 1, 0, 1} pullp
  let eCop : pullp.obj (∐ fun _ : Fin m => 𝟙_ Mod(schemeStack T)) ≅
      (∐ fun _ : Fin m => 𝟙_ Mod(schemeStack D)) :=
    PreservesCoproduct.iso pullp (fun _ : Fin m => 𝟙_ Mod(schemeStack T)) ≪≫
      Sigma.mapIso (fun _ => (Functor.Monoidal.εIso pullp).symm)
  let ψ' : pullp.obj (∐ fun _ : Fin m => 𝟙_ Mod(schemeStack T)) ⟶ M := eCop.hom ≫ ψ
  have : Epi ψ' := epi_comp eCop.hom ψ
  have htri : pullp.map (adjp.homEquiv _ _ ψ') ≫ adjp.counit.app M = ψ' :=
    (adjp.homEquiv_counit _ _ (adjp.homEquiv _ _ ψ')).symm.trans
      ((adjp.homEquiv _ _).symm_apply_apply ψ')
  exact epi_of_epi_fac htri

/-- Abstract mate transfer of epimorphic counits: if `sq : G ⋙ L₂ ≅ L₁ ⋙ H` is a square
of left adjoints whose mate at `W` is an isomorphism and `adj₂.counit.app (H.obj W)` is an
epimorphism, then `H.map (adj₁.counit.app W)` is an epimorphism. -/
theorem epi_map_counit_of_isIso_mate
    {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (sq : G ⋙ L₂ ≅ L₁ ⋙ H) (W : D)
    (hMate : IsIso ((mateEquiv adj₁ adj₂ sq.hom).app W))
    (hEpi : Epi (adj₂.counit.app (H.obj W))) :
    Epi (H.map (adj₁.counit.app W)) := by
  have : IsIso ((mateEquiv adj₁ adj₂ sq.hom).app W) := hMate
  have : Epi (adj₂.counit.app (H.obj W)) := hEpi
  have : Epi (L₂.map ((mateEquiv adj₁ adj₂ sq.hom).app W) ≫ adj₂.counit.app (H.obj W)) :=
    epi_comp _ _
  have hfac : sq.inv.app (R₁.obj W) ≫
      (L₂.map ((mateEquiv adj₁ adj₂ sq.hom).app W) ≫ adj₂.counit.app (H.obj W)) =
      H.map (adj₁.counit.app W) := by
    rw [mateEquiv_counit adj₁ adj₂ sq.hom W, ← Category.assoc, Iso.inv_hom_id_app,
      Category.id_comp]
  rw [← hfac]
  exact epi_comp _ _

/-- For a commuting square of morphisms of small ringed topoi whose module base-change mate
`modulePullbackSquareMate` is an isomorphism, if the pullback–direct image counit of `q` at
`p^* W` is an epimorphism, then `p^*` of the counit of `f` at `W` is an epimorphism. -/
theorem epi_modulePullback_counit_of_isIso_modulePullbackSquareMate
    {C D E F : Type 1} [SmallCategory C] [SmallCategory D] [SmallCategory E] [SmallCategory F]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {L : GrothendieckTopology E} {M : GrothendieckTopology F}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [L.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify L AddCommGrpCat.{1}] [L.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [M.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify M AddCommGrpCat.{1}] [M.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {R : Sheaf J CommRingCat.{1}} {S : Sheaf K CommRingCat.{1}}
    {T : Sheaf L CommRingCat.{1}} {U : Sheaf M CommRingCat.{1}}
    (f : Sheaf.RingedToposMorphism R S) (p : Sheaf.RingedToposMorphism S U)
    (a : Sheaf.RingedToposMorphism R T) (q : Sheaf.RingedToposMorphism T U)
    {aq fp : Sheaf.RingedToposMorphism R U}
    (c₁ : Sheaf.RingedToposMorphism.Iso aq (Sheaf.RingedToposMorphism.comp a q))
    (c₂ : Sheaf.RingedToposMorphism.Iso fp (Sheaf.RingedToposMorphism.comp f p))
    (d : Sheaf.RingedToposMorphism.Iso fp aq)
    (hm : IsIso (Sheaf.modulePullbackSquareMate f p a q c₁ c₂ d))
    (W : SheafOfModules.{1} (ringCatSheaf S))
    (hEpi : Epi ((Sheaf.modulePullbackDirectImageAdjunction T U q).counit.app
      ((Sheaf.modulePullback S U p).obj W))) :
    Epi ((Sheaf.modulePullback S U p).map
      ((Sheaf.modulePullbackDirectImageAdjunction R S f).counit.app W)) := by
  rw [Sheaf.modulePullbackSquareMate_eq] at hm
  exact epi_map_counit_of_isIso_mate
    (Sheaf.modulePullbackDirectImageAdjunction R S f)
    (Sheaf.modulePullbackDirectImageAdjunction T U q)
    (Sheaf.modulePullbackSquareIso f p a q c₁ c₂ d) W
    (NatIso.isIso_app_of_isIso _ W) hEpi

/-- Étale base change for generation on the canonical 2-fibre product `P = U ×_X T`: if the
counit `snd^* snd_* (fst^* W) ⟶ fst^* W` is an epimorphism, then `fst^* (f^* f_* W ⟶ W)` is
an epimorphism. -/
theorem epi_modulePullback_counit_twoFibreProduct
    {U X : StackInGroupoids.{0}} (f : StackInGroupoids.Hom U X)
    (hU : IsDeligneMumford U) (hX : IsDeligneMumford X)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    {T : Scheme.{0}}
    (t : StackInGroupoids.Hom (schemeStack T) X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (W : Mod(U))
    (hP : IsDeligneMumford (twoFibreProductStack f t))
    (hEpiSnd : Epi ((Sheaf.modulePullbackDirectImageAdjunction 𝒪(schemeStack T)
      𝒪(twoFibreProductStack f t)
      (inducedEtaleRingedToposMorphism (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f t)
        dm(T) hP)).counit.app
        ((Sheaf.modulePullback 𝒪(U) 𝒪(twoFibreProductStack f t)
          (inducedEtaleRingedToposMorphism (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f t)
            hU hP)).obj W))) :
    Epi ((Sheaf.modulePullback 𝒪(U) 𝒪(twoFibreProductStack f t)
      (inducedEtaleRingedToposMorphism (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f t)
        hU hP)).map
        ((Sheaf.modulePullbackDirectImageAdjunction 𝒪(X) 𝒪(U)
          (inducedEtaleRingedToposMorphism f hX hU)).counit.app W)) := by
  have hm := isIso_etaleModuleMate f t hU hX dm(T) hP _ _ rfl rfl hf ht
    (twoFibreProductComm.{0, 1} f t) HEq.rfl
  rw [etaleSquareMate_eq] at hm
  exact epi_modulePullback_counit_of_isIso_modulePullbackSquareMate _ _ _ _ _ _ _ hm W hEpiSnd

/-- Étale base change for generation: on a chart `(D, p, q, α)` presenting `U ×_X T` with
`f : U → X` representable by algebraic spaces and `t : T → X` étale, if the adjunction counit
`p^* p_* (q^* W) ⟶ q^* W` is an epimorphism, then `q^* (f^* f_* W ⟶ W)` is an epimorphism. -/
theorem epi_modulePullback_counit_of_chart
    {U X : StackInGroupoids.{0}} (f : StackInGroupoids.Hom U X)
    (hU : IsDeligneMumford U) (hX : IsDeligneMumford X)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    {T D : Scheme.{0}}
    (t : StackInGroupoids.Hom (schemeStack T) X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (p : D ⟶ T)
    (q : StackInGroupoids.Hom (schemeStack D) U)
    (α : Cell(schemeStack D, X; q.vcomp f, (schemeStackMap p).vcomp t))
    (hpres : curveChartPresents f t p q α)
    (W : Mod(U))
    (hEpiP : Epi ((Sheaf.modulePullbackDirectImageAdjunction 𝒪(schemeStack T) 𝒪(schemeStack D)
      (inducedEtaleRingedToposMorphism (schemeStackMap p) dm(T) dm(D))).counit.app
        ((Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D)
          (inducedEtaleRingedToposMorphism q hU dm(D))).obj W))) :
    Epi ((Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D)
      (inducedEtaleRingedToposMorphism q hU dm(D))).map
        ((Sheaf.modulePullbackDirectImageAdjunction 𝒪(X) 𝒪(U)
          (inducedEtaleRingedToposMorphism f hX hU)).counit.app W)) := by
  let P := twoFibreProductStack f t
  have hP : IsDeligneMumford P := dmStackFibreProduct_isDeligneMumford f t hU hX dm(T)
  let fst : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst.{1, 0} f t
  let snd : StackInGroupoids.Hom P (schemeStack T) := TauCeti.Stack.twoFiberProduct.snd.{1, 0} f t
  let φf := inducedEtaleRingedToposMorphism f hX hU
  let φq := inducedEtaleRingedToposMorphism q hU dm(D)
  let φp := inducedEtaleRingedToposMorphism (schemeStackMap p) dm(T) dm(D)
  let φfst := inducedEtaleRingedToposMorphism fst hU hP
  let φsnd := inducedEtaleRingedToposMorphism snd dm(T) hP
  let adjf := Sheaf.modulePullbackDirectImageAdjunction 𝒪(X) 𝒪(U) φf
  let adjsnd := Sheaf.modulePullbackDirectImageAdjunction 𝒪(schemeStack T) 𝒪(P) φsnd
  let adjp := Sheaf.modulePullbackDirectImageAdjunction 𝒪(schemeStack T) 𝒪(schemeStack D) φp
  let pullfst := Sheaf.modulePullback 𝒪(U) 𝒪(P) φfst
  let pullsnd := Sheaf.modulePullback 𝒪(schemeStack T) 𝒪(P) φsnd
  let pullp := Sheaf.modulePullback 𝒪(schemeStack T) 𝒪(schemeStack D) φp
  let pullq := Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D) φq
  -- Transport along the bicategorical equivalence `e : schemeStack D ≃ P`.
  obtain ⟨e, he_eq⟩ := curveChartPresents_exists_bicatEquiv f t p q α hpres
  let φe := inducedEtaleRingedToposMorphism e.hom hP dm(D)
  let φeInv := inducedEtaleRingedToposMorphism e.inv dm(D) hP
  let pulle := Sheaf.modulePullback 𝒪(P) 𝒪(schemeStack D) φe
  have hEqMod : pulle.IsEquivalence :=
    CategoryTheory.Equivalence.isEquivalence_functor
      (CategoryTheory.Equivalence.mk
        pulle
        (Sheaf.modulePullback 𝒪(schemeStack D) 𝒪(P) φeInv)
        ((HodgeAtoms.etaleModuleIdIso P hP).symm ≪≫
          (etaleModuleTwoIso e.counit hP hP).symm ≪≫
          etaleModuleCompIso e.hom e.inv hP dm(D) hP)
        ((etaleModuleCompIso e.inv e.hom dm(D) hP dm(D)).symm ≪≫
          etaleModuleTwoIso e.unit.symm dm(D) dm(D) ≪≫
          HodgeAtoms.etaleModuleIdIso (schemeStack D) dm(D)))
  have : pulle.IsEquivalence := hEqMod
  let θfst : Cell(schemeStack D, U; e.hom.vcomp fst, q) := by
    rw [he_eq]
    exact twoFibreProductLift_fstIso.{0, 1, 0, 1} f t q (schemeStackMap p) α
  let θsnd : Cell(schemeStack D, schemeStack T; e.hom.vcomp snd, schemeStackMap p) := by
    rw [he_eq]
    exact twoFibreProductLift_sndIso.{0, 1, 0, 1} f t q (schemeStackMap p) α
  let sq2Iso : pullp ≅ pullsnd ⋙ pulle :=
    (etaleModuleTwoIso θsnd dm(T) dm(D)).symm ≪≫ etaleModuleCompIso snd e.hom dm(T) hP dm(D)
  let sq2 : TwoSquare (𝟭 _) pullsnd pullp pulle := (Functor.leftUnitor pullp).hom ≫ sq2Iso.hom
  have : IsIso sq2 := by
    dsimp only [sq2]
    infer_instance
  have hMate2Iso : IsIso ((mateEquiv adjsnd adjp sq2).app (pullfst.obj W)) :=
    mateEquivAppIsIsoOfIsEquivalence adjsnd adjp sq2 (pullfst.obj W)
  have hCounit2 := mateEquiv_counit adjsnd adjp sq2 (pullfst.obj W)
  let σ : pullfst ⋙ pulle ≅ pullq :=
    (etaleModuleCompIso fst e.hom hU hP dm(D)).symm ≪≫ etaleModuleTwoIso θfst hU dm(D)
  have hEpiP' : Epi (adjp.counit.app (pulle.obj (pullfst.obj W))) := by
    have hnat := adjp.counit.naturality (σ.hom.app W)
    dsimp only [Functor.id_map] at hnat
    have hfac : (Sheaf.moduleDirectImage φp ⋙ pullp).map (σ.hom.app W) ≫
        adjp.counit.app (pullq.obj W) ≫ σ.inv.app W =
        adjp.counit.app (pulle.obj (pullfst.obj W)) := by
      rw [← Category.assoc, hnat, Category.assoc]
      simp
    have : Epi (adjp.counit.app (pullq.obj W)) := hEpiP
    have : Epi (adjp.counit.app (pullq.obj W) ≫ σ.inv.app W) := epi_comp _ _
    rw [← hfac]
    exact epi_comp _ _
  have hEpiSndMap : Epi (pulle.map (adjsnd.counit.app (pullfst.obj W))) := by
    have : IsIso ((mateEquiv adjsnd adjp sq2).app (pullfst.obj W)) := hMate2Iso
    have : Epi (adjp.counit.app (pulle.obj (pullfst.obj W))) := hEpiP'
    have : Epi (pullp.map ((mateEquiv adjsnd adjp sq2).app (pullfst.obj W)) ≫
        adjp.counit.app (pulle.obj (pullfst.obj W))) := epi_comp _ _
    have : IsIso (sq2.app ((Sheaf.moduleDirectImage φsnd).obj (pullfst.obj W))) :=
      NatIso.isIso_app_of_isIso (asIso sq2).hom _
    have hfac : inv (sq2.app ((Sheaf.moduleDirectImage φsnd).obj (pullfst.obj W))) ≫
        (pullp.map ((mateEquiv adjsnd adjp sq2).app (pullfst.obj W)) ≫
          adjp.counit.app (pulle.obj (pullfst.obj W))) =
        pulle.map (adjsnd.counit.app (pullfst.obj W)) := by
      rw [hCounit2, IsIso.inv_hom_id_assoc]
    rw [← hfac]
    exact epi_comp _ _
  have hEpiSnd : Epi (adjsnd.counit.app (pullfst.obj W)) :=
    Functor.epi_of_epi_map pulle hEpiSndMap
  have hEpiFst : Epi (pullfst.map (adjf.counit.app W)) :=
    epi_modulePullback_counit_twoFibreProduct f hU hX hf t ht W hP hEpiSnd
  have hEpiComp : Epi ((pullfst ⋙ pulle).map (adjf.counit.app W)) :=
    Functor.map_epi pulle (pullfst.map (adjf.counit.app W))
  have hnatσ := σ.hom.naturality (adjf.counit.app W)
  dsimp only [Functor.id_obj] at hnatσ
  have hfacσ : σ.inv.app _ ≫ (pullfst ⋙ pulle).map (adjf.counit.app W) ≫ σ.hom.app W =
      pullq.map (adjf.counit.app W) := by
    rw [hnatσ]
    simp
  have : Epi ((pullfst ⋙ pulle).map (adjf.counit.app W)) := hEpiComp
  have : Epi ((pullfst ⋙ pulle).map (adjf.counit.app W) ≫ σ.hom.app W) := epi_comp _ _
  rw [← hfacσ]
  exact epi_comp _ _

/-- On one Noetherian affine étale prestable chart `(D, p, q, α)` of `f : U → X` where `L`
restricts to an ample invertible sheaf `M` on `D`, there is `N ≥ 1` such that for all `n ≥ N`,
the pullback `q^*` of the adjunction counit `f^* f_* (V ⊗ L^{⊗ n}) ⟶ V ⊗ L^{⊗ n}` is an
epimorphism. -/
theorem exists_twist_chart_generation
    {U X : StackInGroupoids.{0}} (f : StackInGroupoids.Hom U X)
    (hU : IsDeligneMumford U) (hX : IsDeligneMumford X)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    {T D : Scheme.{0}} [IsAffine T] [IsLocallyNoetherian T]
    (t : StackInGroupoids.Hom (schemeStack T) X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (p : D ⟶ T) [PrestableFamily p]
    (q : StackInGroupoids.Hom (schemeStack D) U)
    (α : Cell(schemeStack D, X; q.vcomp f, (schemeStackMap p).vcomp t))
    (hpres : curveChartPresents f t p q α)
    (L V : Mod(U))
    (hL : TauCeti.SheafOfModules.IsInvertible.{1} L)
    (hV : SheafOfModules.isFiniteLocallyFree.{1} _ V)
    (M : InvertibleSheaf D) (hM : HodgeAtoms.IsAmple D M)
    (hLM :
      let Lₑ := (Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D)
        (inducedEtaleRingedToposMorphism q hU dm(D))).obj L
      let Lᵣ := (SheafOfModules.restrictScalars.{1}
        (structureSheafComparison (schemeStack D)).inv).obj Lₑ
      let chart := ((schemeEtaleComparisonFunctor D).obj (Scheme.Etale.mk (𝟙 D))).object
      let Lz := (zariskiRestriction (schemeStack D).toSchPseudofunctor
        D chart.v chart.isEtale).obj Lᵣ
      Nonempty (Lz.val ≅ uliftModulePresheaf.{1} _
        ((Scheme.Modules.toPresheafOfModules D).obj M.obj))) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      Epi ((Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D)
        (inducedEtaleRingedToposMorphism q hU dm(D))).map
          ((Sheaf.modulePullbackDirectImageAdjunction 𝒪(X) 𝒪(U)
            (inducedEtaleRingedToposMorphism f hX hU)).counit.app
              (V ⊗ TauCeti.tensorPow L n))) := by
  classical
  have : IsNoetherianRing Γ(T, ⊤) := by
    have h := (AlgebraicGeometry.isLocallyNoetherian_iff_of_iSup_eq_top
      (S := fun _ : Unit => (⟨⊤, isAffineOpen_top T⟩ : T.affineOpens))
      (by simp)).mp inferInstance
    exact h ()
  let p' : D ⟶ Spec Γ(T, ⊤) := p ≫ T.isoSpec.hom
  have : PrestableFamily p' :=
    MorphismProperty.RespectsIso.postcomp (@PrestableFamily) T.isoSpec.hom p inferInstance
  -- Native finite locally free model `VD` of `q^* V`.
  let φq := inducedEtaleRingedToposMorphism q hU dm(D)
  have hVqFin : SheafOfModules.isFiniteLocallyFree (ringCatSheaf 𝒪(schemeStack D))
      ((Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D) φq).obj V) := by
    have hD : dm(D) = schemeStack_isDeligneMumford D := Subsingleton.elim _ _
    change SheafOfModules.isFiniteLocallyFree (ringCatSheaf 𝒪(schemeStack D))
      ((Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D) (inducedEtaleRingedToposMorphism q hU dm(D))).obj V)
    rw [hD]
    exact etalePullback_isFiniteLocallyFree hU V hV D q
  obtain ⟨VD, hVDfin, ⟨eVD⟩⟩ := exists_nativeModel_of_etaleFiniteLocallyFree
    ((Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D) φq).obj V) hVqFin
  -- Apply `exists_twist_prestable_generation`.
  obtain ⟨N, hN1, hNgen⟩ := exists_twist_prestable_generation p' M hM VD hVDfin
  -- Identify étale realization of `M.obj` with `q^* L`.
  have hLq_qc : ((Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D) φq).obj L).IsQuasicoherent := by
    have : L.IsLocallyFree := hL.isLocallyFree
    have : L.IsFinitePresentation := hL.isFinitePresentation
    have hLF : SheafOfModules.isFiniteLocallyFree (ringCatSheaf 𝒪(U)) L := ⟨inferInstance, inferInstance⟩
    have hLqFin : SheafOfModules.isFiniteLocallyFree (ringCatSheaf 𝒪(schemeStack D))
        ((Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D) φq).obj L) := by
      have hD : dm(D) = schemeStack_isDeligneMumford D := Subsingleton.elim _ _
      change SheafOfModules.isFiniteLocallyFree (ringCatSheaf 𝒪(schemeStack D))
        ((Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D) (inducedEtaleRingedToposMorphism q hU dm(D))).obj L)
      rw [hD]
      exact etalePullback_isFiniteLocallyFree hU L hLF D q
    have := hLqFin.1
    infer_instance
  obtain ⟨eLD⟩ := etaleRealization_iso_of_zariskiRestriction
    ((Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D) φq).obj L) hLq_qc M.obj hLM
  -- Monoidal & exactness properties of `realD := nativeZariskiModuleLift D ⋙ pull_εD`.
  obtain ⟨mLift, -, -⟩ := HodgeAtoms.nativeZariskiModuleLift_monoidal_exists D
  let := mLift
  let : (Sheaf.modulePullback ZL(D) 𝒪(schemeStack D)
      (etaleZariskiRingedToposMorphism D)).Monoidal :=
    Sheaf.modulePullbackMonoidal ZL(D) 𝒪(schemeStack D) (etaleZariskiRingedToposMorphism D)
  let : (Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D) φq).Monoidal :=
    Sheaf.modulePullbackMonoidal 𝒪(U) 𝒪(schemeStack D) φq
  let realD := nativeZariskiModuleLift D ⋙
    Sheaf.modulePullback ZL(D) 𝒪(schemeStack D) (etaleZariskiRingedToposMorphism D)
  have hLiftExact := nativeZariskiModuleLift_exact D
  have : PreservesFiniteColimits (nativeZariskiModuleLift D) := hLiftExact.2.2
  have : PreservesColimitsOfSize.{1, 1}
      (Sheaf.modulePullback ZL(D) 𝒪(schemeStack D) (etaleZariskiRingedToposMorphism D)) :=
    (Sheaf.modulePullbackDirectImageAdjunction ZL(D) 𝒪(schemeStack D)
      (etaleZariskiRingedToposMorphism D)).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{0, 0}
      (Sheaf.modulePullback ZL(D) 𝒪(schemeStack D) (etaleZariskiRingedToposMorphism D)) :=
    preservesColimitsOfSize_shrink.{0, 1, 0, 1} _
  have : PreservesFiniteColimits
      (Sheaf.modulePullback ZL(D) 𝒪(schemeStack D) (etaleZariskiRingedToposMorphism D)) :=
    inferInstance
  have : PreservesFiniteColimits realD := inferInstance
  have hPowReal : ∀ n : ℕ,
      Nonempty (realD.obj (TauCeti.tensorPow M.obj n) ≅
        (Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D) φq).obj (TauCeti.tensorPow L n)) := by
    intro n
    induction n with
    | zero =>
      rw [TauCeti.tensorPow_zero, TauCeti.tensorPow_zero]
      exact ⟨(Functor.Monoidal.εIso realD).symm ≪≫
        Functor.Monoidal.εIso (Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D) φq)⟩
    | succ k ih =>
      obtain ⟨eK⟩ := ih
      rw [TauCeti.tensorPow_succ, TauCeti.tensorPow_succ]
      exact ⟨(Functor.Monoidal.μIso realD M.obj (TauCeti.tensorPow M.obj k)).symm ≪≫
        (eLD ⊗ᵢ eK) ≪≫
        Functor.Monoidal.μIso (Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D) φq) L
          (TauCeti.tensorPow L k)⟩
  refine ⟨N, hN1, fun n hn => ?_⟩
  obtain ⟨G, hGfin⟩ := hNgen n hn
  have : Finite G.I := hGfin.finite
  let : Fintype G.I := Fintype.ofFinite G.I
  let m := Fintype.card G.I
  let eI : G.I ≃ Fin m := Fintype.equivFin G.I
  let eUnit : 𝟙_ D.Modules ≅ SheafOfModules.unit D.ringCatSheaf :=
    eqToIso (TauCeti.SheafOfModules.tensorUnit_eq (R := D.sheaf))
  let eFree : (∐ fun _ : Fin m => 𝟙_ D.Modules) ≅ SheafOfModules.free (R := D.ringCatSheaf) G.I :=
    Sigma.reindex eI.symm (fun _ : G.I => 𝟙_ D.Modules) ≪≫
    Sigma.mapIso (fun _ => eUnit) ≪≫
    (coproductIsCoproduct _).coconePointUniqueUpToIso (SheafOfModules.isColimitFreeCofan G.I)
  let eTens : TauCeti.SheafOfModules.tensorProduct D.sheaf VD (TauCeti.tensorPow M n).obj ≅
      VD ⊗ TauCeti.tensorPow M.obj n :=
    TauCeti.SheafOfModules.tensorProductIso D.sheaf VD (TauCeti.tensorPow M n).obj ≪≫
    (_root_.SheafOfModules.tensorUnderlyingIso VD (TauCeti.tensorPow M n).obj).symm ≪≫
    (Iso.refl VD ⊗ᵢ eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj M n))
  obtain ⟨ePn⟩ := hPowReal n
  let eReal : realD.obj (VD ⊗ TauCeti.tensorPow M.obj n) ≅
      (Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D) φq).obj (V ⊗ TauCeti.tensorPow L n) :=
    (Functor.Monoidal.μIso realD VD (TauCeti.tensorPow M.obj n)).symm ≪≫
    (eVD ⊗ᵢ ePn) ≪≫
    Functor.Monoidal.μIso (Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D) φq) V
      (TauCeti.tensorPow L n)
  let ψ0 : (∐ fun _ : Fin m => 𝟙_ D.Modules) ⟶ VD ⊗ TauCeti.tensorPow M.obj n :=
    eFree.hom ≫ G.π ≫ eTens.hom
  have : Epi G.π := G.epi
  have : Epi (G.π ≫ eTens.hom) := epi_comp G.π eTens.hom
  have : Epi ψ0 := epi_comp eFree.hom (G.π ≫ eTens.hom)
  have : Epi (realD.map ψ0) := Functor.map_epi realD ψ0
  let eCopD : (∐ fun _ : Fin m => 𝟙_ Mod(schemeStack D)) ≅
      realD.obj (∐ fun _ : Fin m => 𝟙_ D.Modules) :=
    Sigma.mapIso (fun _ => Functor.Monoidal.εIso realD) ≪≫
    (PreservesCoproduct.iso realD (fun _ : Fin m => 𝟙_ D.Modules)).symm
  let ψD : (∐ fun _ : Fin m => 𝟙_ Mod(schemeStack D)) ⟶
      (Sheaf.modulePullback 𝒪(U) 𝒪(schemeStack D) φq).obj (V ⊗ TauCeti.tensorPow L n) :=
    eCopD.hom ≫ realD.map ψ0 ≫ eReal.hom
  have : Epi (realD.map ψ0 ≫ eReal.hom) := epi_comp (realD.map ψ0) eReal.hom
  have : Epi ψD := epi_comp eCopD.hom (realD.map ψ0 ≫ eReal.hom)
  have hEpiP := epi_counit_of_finiteCoproduct_unit_epi p _ ψD
  exact epi_modulePullback_counit_of_chart f hU hX hf t ht p q α hpres
    (V ⊗ TauCeti.tensorPow L n) hEpiP

end HodgeAtoms.Stack
