module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_retract.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.bundle_splitting
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.rank_partition
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_rank
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.unique.weight_complex
import HodgeAtoms.Nodes.«def».stack_layer.relative_obstruction_theory_of_two_term_morphism.api

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory



local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] smallEtaleHasDerivedCategory

/-- For a torus-equivariant two-term presentation on a nonempty fixed stack, the alternating rank of the weight-zero subcomplex equals that of the obstruction theory presented by the derived invariant summand. -/
theorem fixedWeightZeroRankDifference
    (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    [Nonempty (StackPoints (Base(G)).X)]
    (K : DerivedCategory (DifferentialStackModules (Base(G)).X)) (desc : _)
    (Pr : EquivariantVectorBundlePresentation
      (hDerivedProd := smallEtaleHasDerivedCategory _)
      (hDerivedTriple := smallEtaleHasDerivedCategory _) hG.1
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{0} (Fin 1))) G)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver S (ULift.{0} (Fin 1))) (Base(G)) hG.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver S (ULift.{0} (Fin 1))) (Base(G)) hG.1) K desc)
    (hv : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → Limits.IsZero (Pr.complex.X i))
    (W : SplitTorusWeightSummandsObjData 1 G hG.1 K desc)
    (P : GlobalTwoTermPresentation (Base(G)).X hG.1 (W.summand 1))
    {Y : StackInGroupoids} {q : StackInGroupoids.Hom (Base(G)).X Y}
    (hY : IsAlgebraicStack Y) (C : RelativeDmCotangentPresentation q)
    (ψ : W.summand 1 ⟶ C.cotangentObject hG.1 hY)
    (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map ψ))
    (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map ψ))
    (a₁ a₀ : ℕ) (ha : (@relativeObstructionTheoryOfTwoTermMorphism _ _ _ hG.1 hY C _ P ψ h₀ h₁).HasRanks a₁ a₀)
    (φ₁ φ₀ : ℕ)
    (hφ₁ : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison (Base(G)).X).inv).obj
        ((Pr.weightSubbundleComplex 1).X (-1))) φ₁)
    (hφ₀ : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison (Base(G)).X).inv).obj
        ((Pr.weightSubbundleComplex 1).X 0)) φ₀) :
    (φ₀ : ℤ) - φ₁ = (a₀ : ℤ) - a₁ := by
  have hpt : Nonempty (GeometricPoint (Base(G)).X) := by
    by_contra h
    exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint _ h).false (Classical.arbitrary _)
  have hGE : (Pr.weightSubbundleComplex 1).IsStrictlyGE (-1) := (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi =>
    weightSubbundleComplex_isZero Pr 1 i (hv i (by omega) (by omega))
  have hLE : (Pr.weightSubbundleComplex 1).IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi =>
    weightSubbundleComplex_isZero Pr 1 i (hv i (by omega) (by omega))
  obtain ⟨e, -⟩ := Pr.exists_weightSubbundleIso 1 (W.summand 1) (W.split 1).i (W.split 1).r
    (W.split 1).retract (W.split_r_i 1)
  obtain ⟨u⟩ : Nonempty (DerivedCategory.Q.obj
      (@relativeObstructionTheoryOfTwoTermMorphism _ _ _ hG.1 hY C _ P ψ h₀ h₁).resolution ≅
        W.summand 1) :=
    @relativeObstructionTheoryOfTwoTermMorphism_induction _ _ _ hG.1 hY C _ P ψ h₀ h₁
      (fun _ M _ => Nonempty (M ≅ W.summand 1)) fun _ e => ⟨e⟩
  have := (@relativeObstructionTheoryOfTwoTermMorphism _ _ _ hG.1 hY C _ P ψ h₀ h₁).boundedBelow
  have := (@relativeObstructionTheoryOfTwoTermMorphism _ _ _ hG.1 hY C _ P ψ h₀ h₁).boundedAbove
  exact rank_sub_eq_of_bundleComplex_iso hG.1 hpt (Pr.weightSubbundleComplex 1) _ hφ₁ hφ₀
    ha.1 ha.2 (e ≪≫ u.symm)

end HodgeAtoms
