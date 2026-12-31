module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.conormal_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.double_zariski
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_point.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_point_ext
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.conormal_end
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_projection_ordinary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.kernel_derivation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.conormal_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api
public noncomputable section
open scoped AlgebraicGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

/-- A map from differentials into a restricted module induces the map from the conormal module on classes of kernel sections. -/
theorem chartTower_generator
    {D : Type (u+1)} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {T A B : Sheaf K CommRingCat.{u+1}} (α : T ⟶ A) (φ : A ⟶ B)
    (M : SheafOfModules.{u+1} (ringCatSheaf B))
    (l : (sheafDifferentialPair α).1 ⟶ (SheafOfModules.restrictScalars.{u+1}
        ((sheafCompose K (forget₂ CommRingCat RingCat.{u+1})).map φ)).obj M) :
    ∃ f : cotangentKernelInQuotientRing φ ⟶ M,
      ∀ (V : D) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
        (f.val.app (op V)).hom (cotangentKernelSectionClass φ s) =
          (l.val.app (op V)).hom ((sheafDifferentialPair α).2.d (cotangentKernelSectionValue φ s)) := by
  exact cotangentKernelDerivation α φ M ((sheafDifferentialPair α).2.postcomp l.val)

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
/-- The normalized conormal endpoint after base change is determined by its values on ambient ideal sections. -/
theorem chartTower_normalized {U P : Scheme.{0}} (i : U ⟶ P) [IsClosedImmersion i]
    {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {A' B' : Sheaf K CommRingCat.{1}} (φ' : A' ⟶ B')
    (g : RingedToposMorphism (EtaleRing U) B')
    [loc : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing U)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf B'))] :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let η := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let A := (Sheaf.ringedInverseImage η.geometric).obj (EtaleRing P)
    let B := EtaleRing U
    let φ := η.structureMap
    ∀ (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (_comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [IsIso (ringedToposCotangentMap φ φ' g a _comm)]
    (_hs : Sheaf.IsLocallySurjective φ')
    {M : SheafOfModules.{1} (ringCatSheaf B)}
    (rU : uliftModulePresheaf.{1} U.ringCatSheaf.obj
      ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap i))
    (closed : ((DerivedCategory.TStructure.t (C := SheafOfModules.{1} (ringCatSheaf B))).truncGE (-1)).obj
        (@RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I loc) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧),
    isChartConormalEnd i I M rU closed →
    ∃ (e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ')) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ'))⟦(1 : ℤ)⟧)
      (k : cotangentKernelInQuotientRing φ' ≅ (modulePullback B B' g).obj M),
      isCotangentConormalTruncation φ' e' ∧
      (ringedToposTotalLeftPullback B B' g).map (@schemeCotangentPresentationIso U P i I loc).inv ≫
        ringedToposCotangentMap φ φ' g a _comm ≫ conormalTruncationMap e' ≫
        (DerivedCategory.singleFunctor _ (-1)).map k.hom =
      (ringedToposTotalLeftPullback B B' g).map (conormalTruncationMap closed) ≫
        ringedToposSinglePullbackComparison g (-1) M ∧
    ∀ {N : SheafOfModules.{1} (ringCatSheaf B)}
    (f : cotangentKernelInQuotientRing φ' ⟶ (modulePullback B B' g).obj N)
    (w : ∀ U : D, A'.obj.obj (op U) → ((modulePullback B B' g).obj N).val.obj (op U))
    (_hf : ∀ (U : D) (s' : (cotangentKernelInSourceRing φ').val.obj (op U)),
      (f.val.app (op U)).hom (cotangentKernelSectionClass φ' s') =
        w U (cotangentKernelSectionValue φ' s'))
    (d : M ⟶ N),
    (∀ (W : P.Opens) (x : i.ker.sheaf.val.obj (op W)),
      let Y := OpenAt U (i ⁻¹ᵁ W)
      let p := (exists_chartPullbackPoint i W).choose
      ∀ (Z : D)
      (q : (g.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack U).toSchPseudofunctor) (Type 1)).obj
        (yoneda.obj Y))).obj.obj (op Z)),
      w Z (cotangentPulledBackRingSections g.geometric a q
        (cotangentPulledBackRingSections η.geometric (𝟙 A) p
          (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
            (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (i.ker.sheafι.val.app (op W) x))))) =
        modulePullbackPointValue g N q ((d.val.app (op Y)).hom
          (cast (etaleZariskiDirectImage_obj_eq_top U M (i ⁻¹ᵁ W))
            (rU.hom.app (op (i ⁻¹ᵁ W)) (ULift.up (i.pullbackSections i.ker.sheaf W x)))))) →
    f = k.hom ≫ (modulePullback B B' g).map d := by
  intro hP hU η A B φ a comm hi hs M rU I closed hc
  obtain ⟨rP, b, l, m, e, hr, hb, hl, hm, he, hcmp⟩ :=
    (isChartConormalEnd_iff i I M rU closed).mp hc
  obtain ⟨l', hl'⟩ := exists_chartConormalModuleIso i b
  have eq := isChartConormalModuleMap.unique i b l l'.hom hl hl'
  rw [eq] at hm
  let eM := e ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso m)
  obtain ⟨e', k, he', hk, hsquare⟩ :=
    exists_normalizedClosedEndpoint φ φ' g a comm he hs m eM rfl
  refine ⟨e', k, he', ?_, ?_⟩
  · have hclosed : conormalTruncationMap closed =
        (@schemeCotangentPresentationIso U P i I loc).inv ≫ conormalTruncationMap eM := by
      rw [conormalTruncationMap_of_iso e closed _ m.hom hcmp]
      have ht := conormalTruncationMap_of_iso e eM (𝟙 _) m.hom (by rw [CategoryTheory.Functor.map_id, Category.id_comp]; rfl)
      rw [ht, Category.id_comp]
    have hn := ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.naturality k.hom
    dsimp only [Functor.comp_map] at hn
    erw [hn] at hsquare
    rw [conormalTruncationMap_def, hclosed, Functor.map_comp]
    simp only [Category.assoc] at hsquare ⊢
    exact congrArg (fun z => (ringedToposTotalLeftPullback B B' g).map (@schemeCotangentPresentationIso U P i I loc).inv ≫ z) hsquare
  · intro N f w hf d hw
    exact chartConormalProjection_ext i φ' g rP b hr hb l' hl' a comm m k hk f w hf rU hm d hw

end HodgeAtoms.Stack
