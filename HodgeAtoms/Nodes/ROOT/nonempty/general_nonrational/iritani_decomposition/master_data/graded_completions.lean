module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.GradedCompletions

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.CurveEnergyAndConeFiltrations
open HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

-- Retain the dependent lets in the quotient and algebra packages.
set_option cleanup.letToHave false in
/-- The graded completion package for the degeneration blowup `W = Bl_{Z × {0}}(X × ℙ¹_K)` over
an algebraically closed field `K` and a commutative coefficient ring `R`, built from the actual
curve lattice and cones of `equivariantCurveLattice`:
1. the ample-curve-energy filtration on `M_W`, interior-dual linear functional filtrations on
   `C_X` and `C_{X̃}`, their integer gradings, and their degreewise homogeneous module completions
   `⊕_w lim_n K_w / (F_n ∩ K_w)` (`curveEnergyAndConeFiltrations`);
2. the graded completion of the countable bulk-coordinate superalgebra with coordinates `b_a` of
   degree `2 - d_a` and parity `d_a mod 2`, Koszul multiplication, and filtration
   `(b_1^n, …, b_n^n, b_{n+1}, …)` (`bulkCoordinateCompletion`);
3. the Laurent graded completion `L = R[z]((𝔮^{-1/𝔰}))`, the blowup coefficient rings
   `R_X(b) = R[z][[C_X, b]]`, `R_{X̃}(b) = R[z][[C_{X̃}, b]]`, and
   `A(b) = R[z]((𝔮^{-1/𝔰}))[[Q_W, b]]`, the distinguished monomial `𝔮 = y S⁻¹`, the ramification
   index `𝔰`, the injective coefficient embeddings `R_X(b) → A(b)` and `R_{X̃}(b) → A(b)` induced
   by `S = y / 𝔮`, and the even-parity scalar bidegree (`blowupCoefficientRings`). -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions"]
noncomputable def gradedCompletions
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
    (ω : AmpleRealDivisorClass C[X,I].blowUp) :
    let XP1 : Over S[K] := X ⊗ Pline[S[K]]
    let pr1 := (fst X Pline[S[K]]).left
    let hpr1 : IsProper pr1 := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X Pline[S[K]])]
      infer_instance
    let phiHat := C[X,I].blowUpπ
    let hphiHat : IsProper phiHat := by
      let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := phiHat ≫ XP1.hom
    let hw : IsProper w := inferInstance
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let NW := oneCycleGroup (C[X,I].blowUp) ⧸
      (⨅ L : InvertibleSheaf (C[X,I].blowUp), (oneCyclePairing w L).ker)
    let MW : AddSubmonoid NW := effectiveNumericalCurveClasses w
    let hrZ : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    let lat := equivariantCurveLattice (K := K) R X I r hr hcodim model g
    let CX : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.2.1
    let CXtilde : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.2.2
    ∀ (φX : (NX × (Fin 3 → ℤ)) →+ ℝ),
      (∀ x ∈ CX, x ≠ 0 → 0 < φX x) →
      ∀ (φXtilde : (NX × (Fin 3 → ℤ)) →+ ℝ),
        (∀ x ∈ CXtilde, x ≠ 0 → 0 < φXtilde x) →
        ∀ (_d : {a : ℕ // 0 < a} → ℕ),
          ((ℝ → Submodule R (AddMonoidAlgebra R MW)) ×
            (ℝ → Submodule R (AddMonoidAlgebra R CX)) ×
            (ℝ → Submodule R (AddMonoidAlgebra R CXtilde)) ×
            (ℤ → Submodule R (AddMonoidAlgebra R MW)) ×
            (ℤ → Submodule R (AddMonoidAlgebra R CX)) ×
            (ℤ → Submodule R (AddMonoidAlgebra R CXtilde)) ×
            ModuleCat R × ModuleCat R × ModuleCat R) ×
          AlgCat R ×
          (Σ (_L R_X R_Xtilde A : AlgCat R),
            AbstractLatticeAlgebra R NX ×
            ℕ ×
            { f : R_X ⟶ A // Function.Injective f } ×
            { f : R_Xtilde ⟶ A // Function.Injective f } ×
            (ScalarVariable NX (r : ℤ) hrZ → ℤ × ZMod 2)) := by
  intro XP1 pr1 hpr1 hXP1 phiHat hphiHat w hw NX NW MW hrZ lat CX CXtilde φX hφX φXtilde hφXtilde d
  exact
    (curveEnergyAndConeFiltrations (K := K) R X I r hr hcodim model g ω φX hφX φXtilde hφXtilde,
      bulkCoordinateCompletion R d,
      blowupCoefficientRings (K := K) R X I r hr hcodim model g ω φX hφX φXtilde hφXtilde d)

end HodgeAtoms.GradedCompletions
