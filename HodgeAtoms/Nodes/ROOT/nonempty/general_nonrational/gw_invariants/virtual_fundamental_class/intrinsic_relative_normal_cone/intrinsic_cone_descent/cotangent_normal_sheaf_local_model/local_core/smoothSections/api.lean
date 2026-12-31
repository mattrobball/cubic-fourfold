module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.smoothExact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.pullback_naturality.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
public import StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.LeftDualPerfectLocal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.chosen_sections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.section_mate
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.pullback_mate
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.pullback_naturality.mate
public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack.CotangentLocal

universe u
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TopologicalSpace TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
set_option quotPrecheck false in
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
set_option quotPrecheck false in
local notation "ε" X:arg => etaleZariskiRingedToposMorphism X

set_option cleanup.letToHave false
attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism etaleZariskiRingedToposMorphism
open scoped AlgebraicGeometry
private theorem smoothDegreeZero_map
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (R : Sheaf J CommRingCat.{u + 1}) (S : Sheaf K CommRingCat.{u + 1})
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf S))]
    (hLim : PreservesFiniteLimits (Sheaf.modulePullback R S φ))
    (hColim : PreservesFiniteColimits (Sheaf.modulePullback R S φ))
    (K₀ : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf R)))
    (L : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf S)))
    (μ : (Sheaf.ringedToposTotalLeftPullback _ _ φ).obj K₀ ⟶ L)
    (d : K₀ ≅ (DerivedCategory.singleFunctor _ 0).obj ((H₀).obj K₀))
    (d' : L ≅ (DerivedCategory.singleFunctor _ 0).obj ((H₀).obj L))
    (hd : (H₀).map d.hom ≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app _ = 𝟙 _)
    (hd' : (H₀).map d'.hom ≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app _ = 𝟙 _) :
    letI := hLim
    letI := hColim
    ∀ (Q : (((H₀).obj K₀) ⟶ (Sheaf.moduleDirectImage φ).obj ((H₀).obj L)) → Prop),
    Q (leftPullbackMate R S φ K₀ L μ) →
    let LF := Sheaf.ringedToposTotalLeftPullback R S φ
    ∃ z : (Sheaf.modulePullback R S φ).obj ((H₀).obj K₀) ⟶ (H₀).obj L,
      LF.map d.hom ≫ ringedToposSinglePullbackComparison φ 0 _ ≫
        (DerivedCategory.singleFunctor _ 0).map z = μ ≫ d'.hom ∧
      Q ((Sheaf.modulePullbackDirectImageAdjunction _ _ φ).homEquiv _ _ z) := by
  intro Q hQ LF
  let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ φ
  refine ⟨(adj.homEquiv _ _).symm (leftPullbackMate R S φ K₀ L μ), ?_, ?_⟩
  case refine_2 =>
    rw [Equiv.apply_symm_apply]
    exact hQ
  unfold leftPullbackMate
  rw [Equiv.symm_apply_apply]
  let θK := leftPullbackHomologyIso R S φ K₀
  have hk := Stacks.DerivedCategory.isLE_of_iso' d.symm 0 (by infer_instance)
  have hl : (LF.obj K₀).IsLE 0 :=
    (Sheaf.ringedToposTotalLeftPullback_structures _ _ φ).2.1 0 K₀ hk
  apply (homologyToSingleAddEquiv _ 0 hl _).injective
  rw [← Category.assoc, homologyToSingleAddEquiv_comp_single, homologyToSingleAddEquiv_apply,
    smoothDegreeZero_exact _ _ φ hLim hColim K₀ d.hom hd, homologyToSingleAddEquiv_apply,
    CategoryTheory.Functor.map_comp, Category.assoc, hd', Category.comp_id]
  exact θK.hom_inv_id_assoc _

attribute [local irreducible] Sheaf.modulePullback Sheaf.modulePullbackDirectImageAdjunction
private theorem flatDegreeZero_mate_sections {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))) (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L)
    (e : (Scheme.Modules.pullback r).obj A ⟶ B)
    (he : FlatSchemeDegreeZeroMapCondition r K L A B a b μ e) :
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hY := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)
    let η := inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY
    let F := Sheaf.modulePullback (SmallRing X) (SmallRing Y) η
    ∀ (hLim : PreservesFiniteLimits F) (hColim : PreservesFiniteColimits F),
      ∀ (W : X.Opens) (x : Γ(A, W)),
        b.hom.app (op (r ⁻¹ᵁ W)) (ULift.up (e.app _ (r.pullbackSections A W x))) =
          mateSection r (@degreeZeroMate X Y r _ _ _ K L μ hLim hColim)
            W (a.hom.app (op W) (ULift.up x)) := by
  dsimp only
  intro hLim hColim W x
  rw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply]
  have hs := @chosen_sections X Y r _ _ _ K L A B a b μ hLim hColim W x
  refine (FlatSchemeDegreeZeroMapCondition.chosen r K L A B a b μ).elim fun e₀ hc => ?_
  have heq := (FlatSchemeDegreeZeroMapCondition.unique r K L A B a b μ he hc.2).trans hc.1
  rw [← heq] at hs
  have hh := congrArg (b.hom.app (op (r ⁻¹ᵁ W))) hs
  have hb (s : (schemeEtaleZariskiModulePresheaf Y ((H₀).obj L)).obj (op (r ⁻¹ᵁ W))) :
        b.hom.app (op (r ⁻¹ᵁ W)) (b.inv.app (op (r ⁻¹ᵁ W)) s) = s := by
      rw [← CategoryTheory.ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app,
        b.inv_hom_id, PresheafOfModules.id_app, CategoryTheory.ConcreteCategory.id_apply]
  exact hh.trans (hb _)

private theorem mateSection_eq_chartMateSection {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    {P : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))}
    {Q : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))}
    (m : P ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).obj Q) (U : X.Opens)
    (x : (schemeEtaleZariskiModulePresheaf X P).obj (op U)) :
    mateSection r m U x = chartMateSection r m U x := by
  rfl

/-- An ambient differential satisfying the flat degree-zero model condition is
realized by a map on étale modules compatible with both smooth augmentations. -/
theorem smoothDegreeZero_sections {X Y : Scheme.{u}} (r : Y ⟶ X) [Flat r]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))) (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Y))))
    (A : X.Modules) (B : Y.Modules)
    (a : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj A.val) ≅
      schemeEtaleZariskiModulePresheaf X ((H₀).obj K))
    (b : (uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj B.val) ≅
      schemeEtaleZariskiModulePresheaf Y ((H₀).obj L))
    (μ : (dmStackDerivedPullback (schemeStackMap r)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))).obj K ⟶ L)
    (e : (Scheme.Modules.pullback r).obj A ⟶ B)
    (he : FlatSchemeDegreeZeroMapCondition r K L A B a b μ e)
    (d : K ≅ (DerivedCategory.singleFunctor _ 0).obj ((H₀).obj K))
    (d' : L ≅ (DerivedCategory.singleFunctor _ 0).obj ((H₀).obj L))
    (hd : (H₀).map d.hom ≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app _ = 𝟙 _)
    (hd' : (H₀).map d'.hom ≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app _ = 𝟙 _) :
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hY := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)
    let η := inducedEtaleRingedToposMorphism (schemeStackMap r) hX hY
    let F := Sheaf.modulePullback (SmallRing X) (SmallRing Y) η
    let D := Sheaf.ringedToposTotalLeftPullback (SmallRing X) (SmallRing Y) η
    ∃ z : F.obj ((H₀).obj K) ⟶ (H₀).obj L,
      D.map d.hom ≫ ringedToposSinglePullbackComparison η 0 _ ≫ (DerivedCategory.singleFunctor _ 0).map z =
        μ ≫ d'.hom ∧
      ∀ (W : X.Opens) (x : Γ(A, W)),
        b.hom.app (op (r ⁻¹ᵁ W)) (ULift.up (e.app _ (r.pullbackSections A W x))) =
          chartMateSection r ((Sheaf.modulePullbackDirectImageAdjunction _ _ η).homEquiv _ _ z)
            W (a.hom.app (op W) (ULift.up x)) := by
  dsimp only
  let η := inducedEtaleRingedToposMorphism (schemeStackMap r)
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))
  let F := Sheaf.modulePullback (SmallRing X) (SmallRing Y) η
  let D := Sheaf.ringedToposTotalLeftPullback (SmallRing X) (SmallRing Y) η
  let hLim := (flatSchemeDegreeZeroComparison r K L A B a b).choose
  let hColim := (flatSchemeDegreeZeroComparison r K L A B a b).choose_spec.choose
  let : PreservesFiniteLimits F := hLim
  let : PreservesFiniteColimits F := hColim
  refine smoothDegreeZero_map _ _ η hLim hColim K L μ d d' hd hd'
    (fun m => ∀ (W : X.Opens) (x : Γ(A, W)),
        b.hom.app (op (r ⁻¹ᵁ W)) (ULift.up (e.app _ (r.pullbackSections A W x))) =
          chartMateSection r m W (a.hom.app (op W) (ULift.up x))) ?_
  rw [← @degreeZeroMate_def X Y r _ _ _ K L μ hLim hColim]
  intro W x
  exact (flatDegreeZero_mate_sections r K L A B a b μ e he hLim hColim W x).trans
    (mateSection_eq_chartMateSection r (degreeZeroMate r K L μ) W (a.hom.app (op W) (ULift.up x)))

end HodgeAtoms.Stack.CotangentLocal
