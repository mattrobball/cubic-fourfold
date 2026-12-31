module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictEtaleCohomologyToSchemeCharts
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictEtaleCohomologyToSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.moduleSheafCohomologyComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.moduleSheafCohomologyComparisonExt.bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.restrictEtaleCohomologyToSchemeCharts_bijective.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_pullback_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.derived_pullback_unit_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.exact_pullback_cochain_comparison
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.flat_projection

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option linter.style.haveILetI false
set_option synthInstance.maxSize 512

/-- Pointwise unfolding of `dmCohomGroupToSchemeCharts` in terms of its factors. -/
theorem dmCohomGroupToSchemeCharts_apply
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T) (n : ℕ)
    (x : dmCohomGroup hY hT hP f π A J n) :
    dmCohomGroupToSchemeCharts hY hT hP f π X v A J n x =
      let hX := algebraicSpace_isDeligneMumford X
      let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
      let RP := structureSheafCommRing P.toSchPseudofunctor
      let t := inducedEtaleRingedToposMorphism v hP hX
      let L := dmStackDerivedPullback v hP hX
      let M := dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J
      let u := (pullback_symmetric_monoidal RP RX t).toLaxMonoidal.ε
      let y := (etaleDerivedTensorUnitIso (ofAlgSpace X)).inv ≫ u ≫ L.map x ≫
        ringedToposSinglePullbackComparison t (-(n : ℤ)) M
      let N := (modulePullback RP RX t).obj M
      restrictEtaleCohomologyToSchemeCharts X _ n
        (moduleSheafCohomologyComparison (ringCatSheaf RX) N n y) := by
  dsimp only [dmCohomGroupToSchemeCharts]

/-- For a fiberwise equivalence `v` from the algebraic space `X` to the stack `P`, the
class-to-scheme-chart comparison `dmCohomGroupToSchemeCharts` is bijective. -/
theorem dmCohomGroupToSchemeCharts_bijective
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (hv : v.IsFiberwiseEquiv)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T) (n : ℕ) :
    Function.Bijective (dmCohomGroupToSchemeCharts hY hT hP f π X v A J n) := by
  let hX := algebraicSpace_isDeligneMumford X
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
  let t := inducedEtaleRingedToposMorphism v hP hX
  let L : DerivedCategory (DifferentialStackModules P) ⥤
      DerivedCategory (DifferentialStackModules (ofAlgSpace X)) :=
    dmStackDerivedPullback v hP hX
  let M : DifferentialStackModules P :=
    dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J
  let F : SheafOfModules.{u + 1} (ringCatSheaf RP) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf RX) :=
    modulePullback RP RX t
  let N := F.obj M
  let singleP := DerivedCategory.singleFunctor (DifferentialStackModules P)
  let singleX := DerivedCategory.singleFunctor (DifferentialStackModules (ofAlgSpace X))
  let uMap : 𝟙_ (DerivedCategory (DifferentialStackModules (ofAlgSpace X))) ⟶
      L.obj (𝟙_ (DerivedCategory (DifferentialStackModules P))) :=
    (pullback_symmetric_monoidal RP RX t).toLaxMonoidal.ε
  let pre : (singleX 0).obj (SheafOfModules.unit (ringCatSheaf RX)) ⟶
      L.obj (𝟙_ (DerivedCategory (DifferentialStackModules P))) :=
    (etaleDerivedTensorUnitIso (ofAlgSpace X)).inv ≫ uMap
  let post : L.obj ((singleP (-(n : ℤ))).obj M) ⟶ (singleX (-(n : ℤ))).obj N :=
    ringedToposSinglePullbackComparison t (-(n : ℤ)) M
  let φ : dmCohomGroup hY hT hP f π A J n →
      ((singleX 0).obj (SheafOfModules.unit (ringCatSheaf RX)) ⟶
        (singleX (-(n : ℤ))).obj N) :=
    fun x => (pre ≫ L.map x) ≫ post
  -- The derived pullback along the fiberwise equivalence is an equivalence.
  haveI hv' : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (v.app a).toFunctor.IsEquivalence := by
    intro a
    rcases a with ⟨T⟩
    cases T with
    | op T =>
      exact (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff v).1 hv T
  let E : Bicategory.Equivalence (ofAlgSpace X).toSchPseudofunctor P.toSchPseudofunctor :=
    v.equivalenceOfIsEquivalence
  have hL : L.IsEquivalence := by
    change (dmStackDerivedPullback E.hom hP hX).IsEquivalence
    exact dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence E hP hX
  -- The inverse stack map and its induced ringed-topos pullback.
  let w : StackInGroupoids.Hom P (ofAlgSpace X) := E.inv
  let t' := inducedEtaleRingedToposMorphism w hX hP
  let F' : SheafOfModules.{u + 1} (ringCatSheaf RX) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf RP) :=
    modulePullback RX RP t'
  -- The module pullbacks along `v` and `w` are inverse equivalences.
  have hcomp_P : Sheaf.RingedToposMorphism.Iso
      (RingedToposMorphism.comp t t') (RingedToposMorphism.id RP) :=
    (ringedToposIsoSymm (etaleRingedToposCompositionIso v w hP hX hP)).trans
      ((etaleRingedToposTwoCellIso hP hP E.counit).trans
        (etaleRingedToposIdentityIso P hP))
  have hcomp_X : Sheaf.RingedToposMorphism.Iso
      (RingedToposMorphism.comp t' t) (RingedToposMorphism.id RX) :=
    (ringedToposIsoSymm (etaleRingedToposCompositionIso w v hX hP hX)).trans
      ((etaleRingedToposTwoCellIso hX hX E.unit.symm).trans
        (etaleRingedToposIdentityIso (ofAlgSpace X) hX))
  let iso1 : F ⋙ F' ≅ 𝟭 _ :=
    (modulePullbackCompIso t t').symm.trans
      ((modulePullbackTwoIso hcomp_P).trans (modulePullbackIdIso RP))
  let iso2 : F' ⋙ F ≅ 𝟭 _ :=
    (modulePullbackCompIso t' t).symm.trans
      ((modulePullbackTwoIso hcomp_X).trans (modulePullbackIdIso RX))
  let eF : CategoryTheory.Equivalence
      (SheafOfModules.{u + 1} (ringCatSheaf RP))
      (SheafOfModules.{u + 1} (ringCatSheaf RX)) :=
    CategoryTheory.Equivalence.mk F F' iso1.symm iso2
  haveI hF : F.IsEquivalence := CategoryTheory.Equivalence.isEquivalence_functor eF
  haveI hFL : PreservesFiniteLimits (Sheaf.modulePullback RP RX t) :=
    Limits.PreservesLimitsOfSize0.preservesFiniteLimits (Sheaf.modulePullback RP RX t)
  haveI hFC : PreservesFiniteColimits (Sheaf.modulePullback RP RX t) :=
    Limits.PreservesColimitsOfSize0.preservesFiniteColimits (Sheaf.modulePullback RP RX t)
  -- Exactness gives that every single-pullback comparison is an isomorphism.
  haveI hAddF : (Sheaf.modulePullback RP RX t).Additive :=
    Classical.choose (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RP RX t)
  haveI hDerF : Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback RP RX t).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf RP))
        (ComplexShape.up ℤ)) :=
    (Classical.choose_spec
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RP RX t)).2
  let W := HomotopyCategory.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf RP))
    (ComplexShape.up ℤ)
  let QhP := DerivedCategory.Qh (C := SheafOfModules.{u + 1} (ringCatSheaf RP))
  let QhX := DerivedCategory.Qh (C := SheafOfModules.{u + 1} (ringCatSheaf RX))
  let FH := (Sheaf.modulePullback RP RX t).mapHomotopyCategory (ComplexShape.up ℤ)
  let LF := Functor.totalLeftDerived (FH ⋙ QhX) QhP W
  let αL := Functor.totalLeftDerivedCounit (FH ⋙ QhX) QhP W
  obtain ⟨hLiftIso, _⟩ :=
    (Sheaf.ringedToposTotalLeftPullback_structures RP RX t).2.2
  set_option backward.isDefEq.respectTransparency false in
  haveI hLiftIso' : IsIso (Functor.leftDerivedLift LF αL W
      (Sheaf.modulePullback RP RX t).mapDerivedCategory
      (Sheaf.modulePullback RP RX t).mapDerivedCategoryFactorsh.hom) := hLiftIso
  set_option backward.isDefEq.respectTransparency false in
  let eLift : (Sheaf.modulePullback RP RX t).mapDerivedCategory ≅
      Sheaf.ringedToposTotalLeftPullback RP RX t :=
    asIso (Functor.leftDerivedLift LF αL W
      (Sheaf.modulePullback RP RX t).mapDerivedCategory
      (Sheaf.modulePullback RP RX t).mapDerivedCategoryFactorsh.hom)
  set_option backward.isDefEq.respectTransparency false in
  have heLift : eLift.hom = Functor.leftDerivedLift LF αL W
      (Sheaf.modulePullback RP RX t).mapDerivedCategory
      (Sheaf.modulePullback RP RX t).mapDerivedCategoryFactorsh.hom := rfl
  have hcompIso : ∀ Xc : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf RP)) ℤ,
      IsIso ((Sheaf.ringedToposPullbackCochainComparison RP RX t).app Xc) := by
    intro Xc
    have h := ringedToposPullbackCochainComparison_exact
      (R := RP) (S := RX) (φ := t) eLift heLift Xc
    let r : _ ⟶ _ := (Sheaf.modulePullback RP RX t).mapDerivedCategoryFactors.inv.app Xc ≫
      eLift.hom.app (DerivedCategory.Q.obj Xc)
    haveI hr : IsIso r := inferInstance
    have hfac : (Sheaf.ringedToposPullbackCochainComparison RP RX t).app Xc ≫ r =
        𝟙 ((Sheaf.ringedToposTotalLeftPullback RP RX t).obj
          (DerivedCategory.Q.obj Xc)) := h
    have hcr : IsIso ((Sheaf.ringedToposPullbackCochainComparison RP RX t).app Xc ≫ r) := by
      rw [hfac]
      exact CategoryTheory.IsIso.id _
    exact IsIso.of_isIso_comp_right _ r
  have hsingle : ∀ (k : ℤ) (N' : SheafOfModules.{u + 1} (ringCatSheaf RP)),
      IsIso (ringedToposSinglePullbackComparison t k N') := by
    intro k N'
    dsimp only [ringedToposSinglePullbackComparison, HodgeAtoms.derivedSingleCochainComparison]
    infer_instance
  -- The unit comparison of the derived pullback is an isomorphism.
  have hu : IsIso (pullback_symmetric_monoidal RP RX t).toLaxMonoidal.ε := by
    letI : (Sheaf.ringedToposTotalLeftPullback RP RX t).LaxMonoidal :=
      (pullback_symmetric_monoidal RP RX t).toLaxMonoidal
    letI : (Sheaf.modulePullback RP RX t).Monoidal :=
      Sheaf.modulePullbackMonoidal RP RX t
    have heq := CategoryTheory.Sheaf.totalPullback_unit_singleComparison
      (R := RP) (S := RX) t
    let θR : 𝟙_ (DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf RP))) ⟶
        (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf RP)) 0).obj
          (SheafOfModules.unit (ringCatSheaf RP)) :=
      (DerivedCategory.quotientCompQhIso
        (SheafOfModules.{u + 1} (ringCatSheaf RP))).hom.app
          (HomologicalComplex.tensorUnit (SheafOfModules.{u + 1} (ringCatSheaf RP))
            (ComplexShape.up ℤ))
    let θX : 𝟙_ (DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf RX))) ⟶
        (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf RX)) 0).obj
          (SheafOfModules.unit (ringCatSheaf RX)) :=
      (DerivedCategory.quotientCompQhIso
        (SheafOfModules.{u + 1} (ringCatSheaf RX))).hom.app
          (HomologicalComplex.tensorUnit (SheafOfModules.{u + 1} (ringCatSheaf RX))
            (ComplexShape.up ℤ))
    haveI hθR : IsIso θR := inferInstance
    haveI hθX : IsIso θX := inferInstance
    haveI hεF : IsIso (Functor.LaxMonoidal.ε (Sheaf.modulePullback RP RX t)) :=
      ⟨⟨Functor.OplaxMonoidal.η (Sheaf.modulePullback RP RX t),
        Functor.Monoidal.ε_η _, Functor.Monoidal.η_ε _⟩⟩
    haveI hηF : IsIso (Functor.OplaxMonoidal.η (Sheaf.modulePullback RP RX t)) :=
      ⟨⟨Functor.LaxMonoidal.ε (Sheaf.modulePullback RP RX t),
        Functor.Monoidal.η_ε _, Functor.Monoidal.ε_η _⟩⟩
    haveI hs0 : IsIso (ringedToposSinglePullbackComparison t 0
        (SheafOfModules.unit (ringCatSheaf RP))) :=
      HodgeAtoms.isIso_singlePullbackComparison_of_exact (φ := t)
        (M := SheafOfModules.unit (ringCatSheaf RP))
    let rest : L.obj (𝟙_ (DerivedCategory (DifferentialStackModules P))) ⟶
        (singleX 0).obj (SheafOfModules.unit (ringCatSheaf RX)) :=
      (Sheaf.ringedToposTotalLeftPullback RP RX t).map θR ≫
        ringedToposSinglePullbackComparison t 0 (SheafOfModules.unit (ringCatSheaf RP)) ≫
        (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf RX)) 0).map
          (Functor.OplaxMonoidal.η (Sheaf.modulePullback RP RX t))
    have hrest : IsIso rest := by
      dsimp only [rest]
      infer_instance
    have heq_rest : Functor.LaxMonoidal.ε
        (Sheaf.ringedToposTotalLeftPullback RP RX t) ≫ rest = θX := by
      dsimp only [rest]
      exact heq
    have hcomp_iso : IsIso (Functor.LaxMonoidal.ε
        (Sheaf.ringedToposTotalLeftPullback RP RX t) ≫ rest) := by
      rw [heq_rest]
      exact hθX
    exact IsIso.of_isIso_comp_right _ rest
  -- The pre- and post-composition arrows are isomorphisms.
  have hpre : IsIso pre := by
    change IsIso ((etaleDerivedTensorUnitIso (ofAlgSpace X)).inv ≫
      (pullback_symmetric_monoidal RP RX t).toLaxMonoidal.ε)
    infer_instance
  have hpost : IsIso post := hsingle (-(n : ℤ)) M
  -- `L.map` is bijective on morphisms.
  have hLbij : Function.Bijective
      (fun x : dmCohomGroup hY hT hP f π A J n => L.map x) := by
    haveI hLfull : L.Full := hL.full
    haveI hLfaith : L.Faithful := hL.faithful
    exact ⟨Functor.map_injective L, Functor.map_surjective L⟩
  -- Precomposition and postcomposition with isomorphisms are bijective.
  have hpre_bij : Function.Bijective
      (fun y : L.obj (𝟙_ (DerivedCategory (DifferentialStackModules P))) ⟶
          L.obj ((singleP (-(n : ℤ))).obj M) => pre ≫ y) := by
    haveI := hpre
    refine ⟨fun a b h => (cancel_epi pre).1 h,
      fun c => ⟨CategoryTheory.inv pre ≫ c, ?_⟩⟩
    calc pre ≫ (CategoryTheory.inv pre ≫ c) =
        (pre ≫ CategoryTheory.inv pre) ≫ c := (Category.assoc _ _ _).symm
      _ = 𝟙 _ ≫ c := by rw [IsIso.hom_inv_id pre]
      _ = c := Category.id_comp _
  have hpost_bij : Function.Bijective
      (fun y : (singleX 0).obj (SheafOfModules.unit (ringCatSheaf RX)) ⟶
          L.obj ((singleP (-(n : ℤ))).obj M) => y ≫ post) := by
    haveI := hpost
    refine ⟨fun a b h => (cancel_mono post).1 h,
      fun c => ⟨c ≫ CategoryTheory.inv post, ?_⟩⟩
    calc (c ≫ CategoryTheory.inv post) ≫ post =
        c ≫ (CategoryTheory.inv post ≫ post) := Category.assoc _ _ _
      _ = c ≫ 𝟙 _ := by rw [IsIso.inv_hom_id post]
      _ = c := Category.comp_id _
  have hφ1 : Function.Bijective
      (fun x : dmCohomGroup hY hT hP f π A J n => pre ≫ L.map x) :=
    hpre_bij.comp hLbij
  have hφ : Function.Bijective φ := hpost_bij.comp hφ1
  -- Assemble with the module-to-abelian comparison and the restriction to scheme charts.
  have hcmp_bij : Function.Bijective
      (moduleSheafCohomologyComparison (ringCatSheaf RX) N n) :=
    moduleSheafCohomologyComparison_bijective (ringCatSheaf RX) N n
  have hres_bij : Function.Bijective
      (restrictEtaleCohomologyToSchemeCharts X
        ((SheafOfModules.toSheaf (ringCatSheaf RX)).obj N) n) :=
    restrictEtaleCohomologyToSchemeCharts_bijective X
      ((SheafOfModules.toSheaf (ringCatSheaf RX)).obj N) n
  have hfun : (fun x : dmCohomGroup hY hT hP f π A J n =>
      dmCohomGroupToSchemeCharts hY hT hP f π X v A J n x) =
      (fun x : dmCohomGroup hY hT hP f π A J n =>
        restrictEtaleCohomologyToSchemeCharts X
          ((SheafOfModules.toSheaf (ringCatSheaf RX)).obj N) n
          (moduleSheafCohomologyComparison (ringCatSheaf RX) N n (φ x))) := by
    funext x
    rw [dmCohomGroupToSchemeCharts_apply]
    have hy : φ x = (etaleDerivedTensorUnitIso (ofAlgSpace X)).inv ≫
        uMap ≫ L.map x ≫ post := by
      dsimp only [φ, pre]
      simp only [Category.assoc]
    rw [hy]
  change Function.Bijective (fun x : dmCohomGroup hY hT hP f π A J n =>
    dmCohomGroupToSchemeCharts hY hT hP f π X v A J n x)
  rw [hfun]
  exact hres_bij.comp (hcmp_bij.comp hφ)

end HodgeAtoms.Stack
