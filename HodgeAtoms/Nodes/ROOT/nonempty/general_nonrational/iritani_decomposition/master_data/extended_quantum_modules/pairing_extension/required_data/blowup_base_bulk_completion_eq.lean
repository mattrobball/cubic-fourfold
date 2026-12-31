module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

public section

open scoped TensorProduct DirectSum Classical

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.CurveEnergyAndConeFiltrations
open HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- With commutative coefficient ring R, coefficient algebra Polynomial R = R[z] with variable z
of degree two (GPoly = AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)), additive cone the actual
base cone, and the actual base-cone degree, the base coefficient algebra is the degreewise
completion of its canonical cone–bulk graded completion data. -/
@[blueprint "blowup_base_bulk_completion_eq"]
theorem blowupBaseBulkCompletionEq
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
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let lat := equivariantCurveLattice (K := K) R X I r hr hcodim model g
    let degL : (NX × (Fin 3 → ℤ)) →+ ℤ := lat.1.2.2.2
    let CX : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.2.1
    let CXtilde : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.2.2
    ∀ (φX : (NX × (Fin 3 → ℤ)) →+ ℝ)
      (hφX : ∀ x ∈ CX, x ≠ 0 → 0 < φX x)
      (φXtilde : (NX × (Fin 3 → ℤ)) →+ ℝ)
      (hφXtilde : ∀ x ∈ CXtilde, x ≠ 0 → 0 < φXtilde x)
      (d : {a : ℕ // 0 < a} → ℕ),
      let bcr := blowupCoefficientRings (K := K) R X I r hr hcodim model g ω
        φX hφX φXtilde hφXtilde d
      let GPoly : ℤ → Submodule R (Polynomial R) :=
        AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)
      ∀ (M : AddSubmonoid (NX × (Fin 3 → ℤ))) (hM : M = CX),
      letI : AddCommMonoid M := AddSubmonoid.toAddCommMonoid M
      let φ := φX
      let hφ : ∀ c ∈ M, c ≠ 0 → 0 < φ c := by
        subst M
        exact hφX
      ∀ (data : ConeBulkCompletionData R (Polynomial R) GPoly M
        (degL.comp M.subtype) (φ.comp M.subtype) d),
      data = coneBulkGradedCompletion R (Polynomial R) GPoly
        (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
        (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)))
        (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
        M (degL.comp M.subtype) (φ.comp M.subtype)
        (fun c => Or.elim (Classical.em (c.1 = 0))
          (fun h0 => le_of_eq ((map_zero φ).symm.trans (congrArg φ h0.symm)))
          (fun h0 => le_of_lt (hφ c.1 c.2 h0)))
        d →
      bcr.2.1 = degreewiseBulkCoordinateCompletion data.quotData := by
  intro NX lat degL CX CXtilde φX hφX φXtilde hφXtilde d bcr GPoly M hM φ hφ data hdata
  subst hM
  rw [hdata]
  exact blowupCoefficientRings_base (K := K) R X I r hr hcodim model g ω
    φX hφX φXtilde hφXtilde d
    (fun c => Or.elim (Classical.em (c.1 = 0))
      (fun h0 => le_of_eq ((map_zero φ).symm.trans (congrArg φ h0.symm)))
      (fun h0 => le_of_lt (hφ c.1 c.2 h0)))

end HodgeAtoms
