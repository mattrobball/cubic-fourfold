module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_components
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_rank
import HodgeAtoms.Nodes.Concepts.etale_module_pullback_has_rank
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api.smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.smooth_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonAugmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (St X)))
local notation "Rk(" X "," M "," r ")" => EtaleModuleHasRank
  ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv).obj M) r

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent complex of a smooth scheme over a scheme, of relative dimension r, is a vector
bundle of rank r in degree zero. -/
theorem Stack.bigJFixed_ranked_cotangent {S Y : Scheme.{0}} (y : Y ⟶ S) (r : ℕ)
    [SmoothOfRelativeDimension r y] (hS : IsAlgebraicStack (schemeStack S)) :
    ∃ (A : RelativeDmCotangentPresentation (sm y)) (Ω : DifferentialStackModules (schemeStack Y)),
      Vec[schemeStack Y] Ω ∧ Rk(schemeStack Y,Ω,r) ∧
      Nonempty ((singleFunctor (DifferentialStackModules (schemeStack Y)) 0).obj Ω ≅
        A.cotangentObject (dm Y) hS) := by
  have : Smooth y := SmoothOfRelativeDimension.smooth r y
  obtain ⟨aS⟩ := hS.nonempty_smoothAtlas
  have hAug := smoothEtaleCotangentComparisonAugmentation y (dm Y) (dm S)
  have hR := bigJFixed_target_rank y r (dm Y) (dm S)
  let : HasPullbacks (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) :=
    etaleSite_hasPullbacks (schemeStack Y).toSchPseudofunctor
  obtain ⟨qGen, hqLF, hqFin⟩ :=
    smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree y (dm Y) (dm S)
  have hqFinite : qGen.IsFiniteType := by
    constructor
    intro i
    let : Finite (qGen.generators i).I := hqFin i
    exact {}
  refine ⟨RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap y) (dm Y) hS aS,
    (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (dm S) (dm Y)).structureMap).1,
    (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
      (M := (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism (schemeStackMap y) (dm S) (dm Y)).structureMap).1)).2
      ⟨qGen, hqLF, hqFinite⟩, hR, ⟨?_⟩⟩
  exact (DerivedCategory.singleFunctorIsoCompQ _ 0).app _ ≪≫ (@asIso _ _ _ _ _ hAug).symm ≪≫
    dmCotangentPresentationIso (dm Y) (dm S) (schemeStackMap y) _

/-- The relative dimension of a power of a smooth projective variety is its topological dimension. -/
theorem Stack.bigJFixed_power_dimension (F : SmoothProjectiveComplexVariety) (n : ℕ) :
    letI : AlgebraicGeometry.IsIntegral (schemePower F.over n).left := (schemePower_projective_integral F n).1
    SmoothOfRelativeDimension (TopologicalSpace.dim (schemePower F.over n).left)
      (schemePower F.over n).hom := by
  have key : ∀ X : SmoothProjectiveComplexVariety,
      SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom := fun _ => inferInstance
  let Z : SmoothProjectiveComplexVariety :=
    @SmoothProjectiveComplexVariety.mk (schemePower F.over n).left
      (schemePower_projective_integral F n).1 (schemePower F.over n).hom
      (by
        have := schemePower_smoothOfRelativeDimension F.over (TopologicalSpace.dim F.over.left) n
        exact SmoothOfRelativeDimension.smooth (n * TopologicalSpace.dim F.over.left) _)
      (schemePower_projective_integral F n).2.2.1
  exact key Z

/-- The target side of the comparison on a power: for a map of smooth projective varieties, the
map of the powers with its projections, presentations of the cotangent complexes of both powers
that are vector bundles in degree zero, and the constant rank of the pulled back cotangent bundle
of the source power along every test map. -/
theorem Stack.bigJFixed_power_target (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
    (n : ℕ) :
    letI : AlgebraicGeometry.IsIntegral (schemePower F.over n).left := (schemePower_projective_integral F n).1
    ∃ (J : schemePower F.over n ⟶ schemePower Y.over n)
      (_ : ∀ k : Fin n, (sm pr(F.over,n,k) ≫ sm i.left :
          rep (schemePower F.over n).left ⟶ rep Y.over.left) = sm J.left ≫ sm pr(Y.over,n,k))
      (_ : (sm J.left ≫ sm (schemePower Y.over n).hom :
          rep (schemePower F.over n).left ⟶ rep SC) ≅ sm (schemePower F.over n).hom ≫ 𝟙 (rep SC))
      (LY : RelativeDmCotangentPresentation (sm (schemePower Y.over n).hom))
      (_ : IsBundleComplex (LY.cotangentObject (dm (schemePower Y.over n).left) bas))
      (LF : RelativeDmCotangentPresentation (sm (schemePower F.over n).hom))
      (Ω : DifferentialStackModules (schemeStack (schemePower F.over n).left))
      (_ : (singleFunctor (DifferentialStackModules (schemeStack (schemePower F.over n).left)) 0).obj Ω ≅
        LF.cotangentObject (dm (schemePower F.over n).left) bas),
      Vec[schemeStack (schemePower F.over n).left] Ω ∧
      ∀ {B : StackInGroupoids.{0}} (hB : IsDeligneMumford B)
        (u : St B ⟶ rep (schemePower F.over n).left),
        Rk(B,dmModulePullbackObj (dm (schemePower F.over n).left) hB u Ω,
          TopologicalSpace.dim (schemePower F.over n).left) := by
  let : AlgebraicGeometry.IsIntegral (schemePower F.over n).left := (schemePower_projective_integral F n).1
  let : AlgebraicGeometry.IsIntegral (schemePower Y.over n).left := (schemePower_projective_integral Y n).1
  have hF := Stack.bigJFixed_power_dimension F n
  have hY := Stack.bigJFixed_power_dimension Y n
  obtain ⟨LF,Ω,hΩ,hr,⟨φ⟩⟩ := Stack.bigJFixed_ranked_cotangent (schemePower F.over n).hom
    (TopologicalSpace.dim (schemePower F.over n).left) bas
  obtain ⟨LY,ΩY,hΩY,-,⟨φY⟩⟩ := Stack.bigJFixed_ranked_cotangent (schemePower Y.over n).hom
    (TopologicalSpace.dim (schemePower Y.over n).left) bas
  have hw : ∀ k : Fin n, (pr(F.over,n,k) ≫ i.left) ≫ Y.over.hom = (schemePower F.over n).hom := fun k => by
    rw [Category.assoc,Over.w i]
    exact WidePullback.π_arrow _ _
  let j : (schemePower F.over n).left ⟶ (schemePower Y.over n).left :=
    WidePullback.lift (arrows := fun _ : Fin n => Y.over.hom) (schemePower F.over n).hom
      (fun k => pr(F.over,n,k) ≫ i.left) hw
  have hj : j ≫ (schemePower Y.over n).hom = (schemePower F.over n).hom :=
    WidePullback.lift_base _ _ _ _
  have hk : ∀ k, pr(F.over,n,k) ≫ i.left = j ≫ pr(Y.over,n,k) := fun k =>
    (WidePullback.lift_π _ _ _ hw k).symm
  obtain ⟨cJ⟩ := bigJFixed_cotan_cell j (schemePower Y.over n).hom (schemePower F.over n).hom hj
  refine ⟨Over.homMk j hj,fun k => ?_,cJ,LY,⟨ΩY,hΩY,⟨φY.symm⟩⟩,LF,Ω,φ,hΩ,fun hB u => ?_⟩
  · exact (schemeStackMap_comp_eq _ _).symm.trans ((congrArg (fun f => schemeStackMap f) (hk k)).trans
      (schemeStackMap_comp_eq _ _))
  · exact etaleModuleHasRank_modulePullback (dm (schemePower F.over n).left) hB u Ω _ hr

end HodgeAtoms
