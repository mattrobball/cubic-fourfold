module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The `IsActualConeBulkStructure` component of `IsBlowupTargetStructure`: the actual
bigrading, parity grading and filtration carried by the target identification
`e = (eqToIso (blowupTargetCompletion_eq ...)).toAlgEquiv`. -/
theorem isBlowupTargetStructure_isActualConeBulkStructure
    {K : Type} [Field K] [IsAlgClosed K]
    (R : Type) [CommRing R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (φX : ((oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)) →+ ℝ)
    (hφX : ∀ x ∈ (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.2.1,
      x ≠ 0 → 0 < φX x)
    (φXt : ((oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)) →+ ℝ)
    (hφXt : ∀ x ∈ (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.2.2,
      x ≠ 0 → 0 < φXt x)
    (d : {a : ℕ // 0 < a} → ℕ)
    (grading : ℤ × ZMod 2 → Submodule R
      (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω φX hφX φXt hφXt d).2.2.2.1)
    (𝒜 : ZMod 2 → Submodule R
      (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω φX hφX φXt hφXt d).2.2.2.1)
    (F : ℕ → Ideal
      (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω φX hφX φXt hφXt d).2.2.2.1)
    {ι : Type*}
    (u : ι → (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω
      φX hφX φXt hφXt d).2.2.2.1)
    (h : IsBlowupTargetStructure (K := K) R X I r hr hcodim model g ω φX hφX φXt hφXt d
      grading 𝒜 F u) :
    IsActualConeBulkStructure (blowupTargetCompletion (K := K) R X I r hr hcodim model g ω d).2.2.2
      ((fun {A B : AlgCat R} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[R] B))
        (eqToIso (blowupTargetCompletion_eq (K := K) R X I r hr hcodim model g ω
          φX hφX φXt hφXt d))) grading 𝒜 F :=
  ((isBlowupTargetStructure_iff R X I r hr hcodim model g ω φX hφX φXt hφXt d grading 𝒜 F u).mp h).1

/-- The `z`-free component of `IsBlowupTargetStructure`: every coordinate of `u` is an
`IsConeBulkCoefficientLimit` for the `z`-free subalgebra of the blowup Laurent algebra,
under the target identification
`e = (eqToIso (blowupTargetCompletion_eq ...)).toAlgEquiv`. -/
theorem isBlowupTargetStructure_zfree_coord
    {K : Type} [Field K] [IsAlgClosed K]
    (R : Type) [CommRing R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass C[X,I].blowUp)
    (φX : ((oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)) →+ ℝ)
    (hφX : ∀ x ∈ (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.2.1,
      x ≠ 0 → 0 < φX x)
    (φXt : ((oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)) × (Fin 3 → ℤ)) →+ ℝ)
    (hφXt : ∀ x ∈ (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.2.2,
      x ≠ 0 → 0 < φXt x)
    (d : {a : ℕ // 0 < a} → ℕ)
    (grading : ℤ × ZMod 2 → Submodule R
      (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω φX hφX φXt hφXt d).2.2.2.1)
    (𝒜 : ZMod 2 → Submodule R
      (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω φX hφX φXt hφXt d).2.2.2.1)
    (F : ℕ → Ideal
      (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω φX hφX φXt hφXt d).2.2.2.1)
    {ι : Type*}
    (u : ι → (blowupCoefficientRings (K := K) R X I r hr hcodim model g ω
      φX hφX φXt hφXt d).2.2.2.1)
    (h : IsBlowupTargetStructure (K := K) R X I r hr hcodim model g ω φX hφX φXt hφXt d
      grading 𝒜 F u) (l : ι) :
    IsConeBulkCoefficientLimit (blowupTargetCompletion (K := K) R X I r hr hcodim model g ω d).2.2.2
      ((fun {A B : AlgCat R} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[R] B))
        (eqToIso (blowupTargetCompletion_eq (K := K) R X I r hr hcodim model g ω
          φX hφX φXt hφXt d))) (blowupLaurentZFree R (r : ℤ)) (u l) :=
  ((isBlowupTargetStructure_iff R X I r hr hcodim model g ω φX hφX φXt hφXt d grading 𝒜 F u).mp h).2 l

end HodgeAtoms.BlowupCoefficientRings
