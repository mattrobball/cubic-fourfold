module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import all HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory
import HodgeAtoms.Nodes.Concepts.stable_map_mixed_obstruction_theory_descent
import HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage.construction.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.assembly.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.absolute_pot_ranks_empty
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The rank formula on nonempty stable-map stacks suffices to construct the
marked stages simultaneously for an arbitrary family of homology classes. -/
theorem exists_rankOne_geometricStage_of_ranks
    (Y : SmoothProjectiveComplexVariety) [actY : ModObj (T₁).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : IsRankOneTorusAction Y) (n s : ℕ) {C : Type*}
    (β : C → AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (rank : ∀ c : C, ∀ {M : StackOver S}
      (hM : IsDeligneMumford M.X) (hS : IsAlgebraicStack (schemeStack S))
      (E : RelativePerfectObstructionTheory M.toBase hM hS),
      IsStableMapAbsoluteObstructionArrow Y n (β c) hM hS E →
      ∀ r₁ r₀ : ℕ, E.HasRanks r₁ r₀ → Nonempty (GeometricPoint M.X) →
        (r₀ : ℤ) - r₁ = gwVirtualDimension Y n (β c)) :
    ∃ F : FiniteBorelDescendantStage C n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s),
      ∀ c : C, IsGeometricStableMapBorelStage Y n (β c) s (F.reindex (fun _ : PUnit.{1} => c)) := by
  let hT : IsSplitTorusOver T₁ := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  have : Smooth (T₁).X.hom := splitTorus_smooth 1
  have hid : CategoryTheory.Mod.scalarRestriction (𝟙 T₁ : T₁ ⟶ T₁).hom.hom Y.over = actY := by
    apply ModObj.ext
    change ((𝟙 T₁ : T₁ ⟶ T₁).hom.hom ▷ Y.over) ≫ ModObj.smul (M := (T₁).X) (X := Y.over) = _
    rw [Grp.id_hom_hom, MonoidalCategory.id_whiskerRight, Category.id_comp]
  have pot := fun b => (stableMapAbsoluteEquivariantPOT Y T₁ hT n b
    (torusStableMapPostcompositionAction Y T₁ hT n b)
    (schemeStack_isDeligneMumford S).isAlgebraicStack).2 1 (𝟙 T₁)
  have descend := fun b => stableMapMixedObstructionTheoryDescent Y T₁ hT 1 (𝟙 T₁) n b
  -- Eliminate the identity restriction inside the instance argument of the
  -- descended action before choosing either equivariant morphism.
  dsimp only at pot descend
  rw [hid] at pot descend
  have bundle :
      let a := mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) (by omega)
      ∃ (Z : Over a.pair.quotient.left)
        (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z),
        IsAlgebraicAssociatedBundle
          (ModObj.smul (M := (T₁).X) (X := a.pair.torsorObject.E))
          (((𝟙 T₁ : T₁ ⟶ T₁).hom.hom ▷ Y.over) ≫ ModObj.smul (M := (T₁).X) (X := Y.over))
          a.pair.torsorObject.π Z cover := by
    let X := stableMapEquivariantChowStack Y T₁ hT n 0 (𝟙 T₁)
    let d := X.toStackOver.chowDimension
    obtain ⟨_, _, _, E, r₁, r₀, hr, hn⟩ := pot 0
    obtain ⟨A, hA⟩ := (hn.2.2 (d + 1) r₁ r₀ hr).1
    exact ((hn.2.2 (d + 1) r₁ r₀ hr).2 A hA
      (mkStandardStablePair (k := ℂ) (r := 1) (d + 1) d (s + 1) (by omega))).1
  obtain ⟨Z, cover, hz⟩ := bundle
  obtain ⟨D, build⟩ := exists_stableMapAssociatedBorelStage Y hT action n s Z cover hz
  have resize {X B : StackOver S} {b b' : ℤ} (hX : IsSeparatedDMFiniteType X)
      (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
      (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
      (H : BehrendFantechiConeWitness hX hB p E r₁ r₀) (he : b = b') :
      ∃ (hB' : SmoothAlgebraicStackOfDimension B b')
        (H' : BehrendFantechiConeWitness hX hB' p E r₁ r₀), HEq H' H := by
    subst b'
    exact ⟨hB, H, HEq.rfl⟩
  have single (c : C) :
      ∃ A : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s),
        (A.charts = D.charts ∧ HEq A.orientation D.orientation ∧
          A.P = D.P ∧ HEq A.p D.p ∧ HEq A.pr D.pr) ∧
        IsGeometricStableMapBorelStage Y n (β c) s A := by
    let X := stableMapEquivariantChowStack Y T₁ hT n (β c) (𝟙 T₁)
    let d := X.toStackOver.chowDimension
    have hc : d - (d + 1) < ((s + 1 : ℕ) : ℤ) := by omega
    let a := mkStandardStablePair (k := ℂ) (r := 1) (d + 1) d (s + 1) hc
    obtain ⟨actS, ht, m, E, i, j, hr, hn⟩ := pot (β c)
    have ranks : ∃ r₁ r₀ : ℕ, E.underlying.HasRanks r₁ r₀ ∧
        (r₀ : ℤ) - r₁ = gwVirtualDimension Y n (β c) := by
      by_cases h : Nonempty (GeometricPoint X.toStackOver.X)
      · exact ⟨i, j, hr, rank c (M := X.toStackOver) X.isDM.1 _ E.underlying hn.1 i j hr h⟩
      · exact exists_hasRanks_difference_of_not_nonempty_geometricPoint E.underlying h _
    obtain ⟨r₁, r₀, hrank, hdim⟩ := ranks
    obtain ⟨A, H, hdesc, -⟩ := descend (β c) actS ht m E r₁ r₀ hrank (d + 1)
    have ha : a.pair.dimension = s + 1 := mkStandardStablePair_rankOne_dimension (d + 1) d s hc
    have hb : (0 : ℤ) + a.pair.dimension - (1 : ℕ) = (s : ℤ) := by omega
    obtain ⟨hB, H', he⟩ := resize ((X.comparisons (d + 1)).mixedDM a) (A.stageBase a)
      (A.diagram.stage a) (A.stage a) (H.stage a) hb
    obtain ⟨stage, shared, mark⟩ := build (β c) (d + 1) d hc
      ((X.comparisons (d + 1)).mixedDM a) _ hB (A.diagram.stage a) (A.stage a) r₁ r₀ H'
    exact ⟨stage, shared, actS, ht, m, E, r₁, r₀, A, H, hn, hrank, hdim, hdesc, ha, hB, H', he, mark⟩
  choose A shared mark using single
  obtain ⟨F, hF⟩ := FiniteBorelDescendantStage.exists_of_singletons D A shared
  refine ⟨F, fun c => ?_⟩
  rw [hF c]
  exact mark c

end HodgeAtoms
