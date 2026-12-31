module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
public import HodgeAtoms.Nodes.Concepts.is_presented_cochain_pullback_iso
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import Mathlib.CategoryTheory.Monoidal.Mod
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass

public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory
import HodgeAtoms.Nodes.Concepts.stable_map_mixed_obstruction_theory_descent
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_dimension.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.absolute_pot_ranks_empty
import all HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- One natural equivariant theory supplies cones of the expected virtual rank
at every standard approximation to a coordinate torus. -/
theorem exists_standardMixedStableMapCone
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (r : ℕ) (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (rank : ∀ {M : StackOver S}
      (hM : IsDeligneMumford M.X) (hS : IsAlgebraicStack (schemeStack S))
      (E : RelativePerfectObstructionTheory M.toBase hM hS),
      IsStableMapAbsoluteObstructionArrow Y n β hM hS E →
      ∀ i j : ℕ, E.HasRanks i j → Nonempty (GeometricPoint M.X) →
        (j : ℤ) - i = gwVirtualDimension Y n β) :
    let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let hT' : IsSplitTorusOver T' := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    let M := X.toStackOver
    let act : DmStackGroupAction (G := T'.X) M.X M.toBase :=
      (torusStableMapPostcompositionAction Y T' hT' n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T' M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T' base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T' X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    ∃ (actS : DmStackGroupAction (G := T'.X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor T'.X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat T'.X.hom))
      (r₁ r₀ : ℕ)
      (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons (M.chowDimension + 1)) 0 r₁ r₀)
      (H : EdidinGrahamVirtualConeHypotheses A),
      IsNaturalStableMapObstructionTheory Y T hT ρ n β E ∧
      E.underlying.HasRanks r₁ r₀ ∧ (r₀ : ℤ) - r₁ = gwVirtualDimension Y n β ∧
      IsAbsoluteMixedObstructionDescent X E A ∧
      ∀ s : ℕ,
        let a := mkStandardStablePair (k := ℂ) (r := r) (M.chowDimension + 1)
          M.chowDimension (s + 1) (by omega)
        ∃ (hB : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) ((r * s : ℕ) : ℤ))
          (H' : BehrendFantechiConeWitness ((X.comparisons (M.chowDimension + 1)).mixedDM a)
            hB (A.diagram.stage a) (A.stage a) r₁ r₀), HEq H' (H.stage a) := by
  intro T' hT' X M act base hS hGX hGS q D
  obtain ⟨actS, ht, m, E, i, j, hr, hn⟩ := (stableMapAbsoluteEquivariantPOT Y T hT n β
    (torusStableMapPostcompositionAction Y T hT n β) hS).2 r ρ
  have ranks : ∃ r₁ r₀ : ℕ, E.underlying.HasRanks r₁ r₀ ∧
      (r₀ : ℤ) - r₁ = gwVirtualDimension Y n β := by
    by_cases h : Nonempty (GeometricPoint M.X)
    · exact ⟨i, j, hr, rank (M := M) X.isDM.1 _ E.underlying hn.1 i j hr h⟩
    · exact exists_hasRanks_difference_of_not_nonempty_geometricPoint E.underlying h _
  obtain ⟨r₁, r₀, hrank, hdim⟩ := ranks
  obtain ⟨A, H, hdesc, -⟩ := stableMapMixedObstructionTheoryDescent Y T hT r ρ n β
    actS ht m E r₁ r₀ hrank (M.chowDimension + 1)
  refine ⟨actS, ht, m, E, r₁, r₀, A, H, hn, hrank, hdim, hdesc, ?_⟩
  intro s a
  have resize {X B : StackOver S} {b b' : ℤ} (hX : IsSeparatedDMFiniteType X)
      (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
      (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
      (H : BehrendFantechiConeWitness hX hB p E r₁ r₀) (he : b = b') :
      ∃ (hB' : SmoothAlgebraicStackOfDimension B b')
        (H' : BehrendFantechiConeWitness hX hB' p E r₁ r₀), HEq H' H := by
    subst b'
    exact ⟨hB, H, HEq.rfl⟩
  have ha : a.pair.dimension = r * s + r := by
    dsimp only [a]
    rw [mkStandardStablePair_dimension, max_eq_left (by omega), Nat.mul_succ]
  have hb : (0 : ℤ) + a.pair.dimension - (r : ℤ) = ((r * s : ℕ) : ℤ) := by omega
  exact resize ((X.comparisons (M.chowDimension + 1)).mixedDM a) (A.stageBase a)
    (A.diagram.stage a) (A.stage a) (H.stage a) hb

end HodgeAtoms
