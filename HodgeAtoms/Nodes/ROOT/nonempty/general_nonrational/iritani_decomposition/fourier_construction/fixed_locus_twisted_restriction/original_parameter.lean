module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.parameter_cycle.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

/-- A uniform one-cap law on homogeneous cycles in range extends to
arbitrary powers on every fixed element of the direct sum. -/
theorem bigJFixed_parameter_total
    (Y : SmoothProjectiveComplexVariety) [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (X₀ : AffineEquivariantDMStack ℂ 1) (hX : Nonempty (GeometricPoint X₀.toStackOver.X))
    (good : ∀ s : ℕ, FiniteBorelDescendantStage PUnit.{1} n s (2*s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s) → Prop) :
    let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
    (∀ (s : ℕ) (D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s)),
      good s D → ∀ (i : ℤ) (w : EquivariantChowGroup X₀ i),
      X₀.toStackOver.chowDimension - (i-1) < ((s+1 : ℕ) : ℤ) → 0 ≤ i-1+(s : ℤ) →
      ∀ Φ, bigJFixed_stage_law D (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) X₀ hX Φ →
      Φ (equivariantOpCap X₀ (equivariantChowCoefficientMap X₀ g)
        (DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X₀ l) i w)) =
        borelStageRestriction PUnit.{1} s (borelLambda PUnit.{1} ℂ) *
          Φ (DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X₀ l) i w)) →
    ∀ (m : ℕ) (x : equivariantChowTotalModule X₀),
    ∃ N, ∀ s : ℕ, N ≤ s →
      ∀ D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
      good s D → ∀ Φ, bigJFixed_stage_law D
        (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) X₀ hX Φ →
      Φ ((equivariantOpCap X₀ (equivariantChowCoefficientMap X₀ g) ^ m) x) =
        borelStageRestriction PUnit.{1} s
          (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (Polynomial.X ^ m)) * Φ x := by
  classical
  intro g hom m x
  let A := equivariantOpCap X₀ (equivariantChowCoefficientMap X₀ g)
  have step (u : equivariantChowTotalModule X₀) :
      ∃ N, ∀ s : ℕ, N ≤ s →
        ∀ D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
          (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
        good s D → ∀ Φ, bigJFixed_stage_law D
          (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) X₀ hX Φ →
        Φ (A u) = borelStageRestriction PUnit.{1} s (borelLambda PUnit.{1} ℂ) * Φ u := by
    induction u using DirectSum.induction_on with
    | zero =>
      refine ⟨0, ?_⟩
      intro s hs D hD Φ hΦ
      rw [map_zero, map_zero, mul_zero]
    | add u v hu hv =>
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      refine ⟨max a b, ?_⟩
      intro s hs D hD Φ hΦ
      rw [map_add, map_add, map_add, mul_add, ha s (le_of_max_le_left hs) D hD Φ hΦ,
        hb s (le_of_max_le_right hs) D hD Φ hΦ]
    | of i w =>
      refine ⟨max (X₀.toStackOver.chowDimension - (i-1)).toNat (1-i).toNat, ?_⟩
      intro s hs D hD Φ hΦ
      have hc : X₀.toStackOver.chowDimension - (i-1) < ((s+1 : ℕ) : ℤ) := by omega
      have hn : 0 ≤ i-1+(s : ℤ) := by omega
      exact hom s D hD i w hc hn Φ hΦ
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    intro s hs D hD Φ hΦ
    have hunit := congrFun (borelStageRestriction_cons_unit PUnit.{1} s
      (fun _ : Fin 0 => (0 : BorelCohomologyRing PUnit.{1} ℂ))) 0
    simp only [Fin.cons_zero] at hunit
    rw [pow_zero, one_apply_eq_self, pow_zero, map_one, hunit, one_mul]
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := step ((A ^ m) x)
    refine ⟨max a b, ?_⟩
    intro s hs D hD Φ hΦ
    rw [pow_succ', mul_apply_eq_comp, hb s (le_of_max_le_right hs) D hD Φ hΦ,
      ha s (le_of_max_le_left hs) D hD Φ hΦ, ← mul_assoc,
      pow_succ' Polynomial.X, map_mul, Polynomial.aeval_X, borelStageRestriction_mul]

/-- The original coordinate acts by the finite-stage parameter on every
fixed total Chow class once the stage is large enough for that class. -/
theorem bigJFixed_original_parameter (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y.over] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (hd : d ≠ 0 ∨ 3 ≤ n)
    (j : representedStableMapNumericalFiber Y d) [orig : ModObj (T).X Y.over] :
    letI : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
    orig = liftedTorusModObj Y.over →
    ∀ (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ),
    let β := j.val.2
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let good := fun (s : ℕ) (stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)) =>
      IsGeometricStableMapBorelStage Y n β s stage
    ∀ (hX : Nonempty (GeometricPoint X₀.toStackOver.X)),
    let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
    ∀ (m : ℕ) (x : equivariantChowTotalModule X₀),
    ∃ N, ∀ s : ℕ, N ≤ s →
      ∀ D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
      good s D → ∀ Φ, bigJFixed_stage_law D
        (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) X₀ hX Φ →
      Φ ((equivariantOpCap X₀ (equivariantChowCoefficientMap X₀ g) ^ m) x) =
        borelStageRestriction PUnit.{1} s
          (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (Polynomial.X ^ m)) * Φ x := by
  classical
  let _ : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  intro _ ins β hT X₀ good hX g m x
  refine bigJFixed_parameter_total Y n ins X₀ hX good ?_ m x
  intro s D hD
  exact @bigJFixed_parameter_cycle Y orig _ _ n β s D hD
    (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) hX

end HodgeAtoms
