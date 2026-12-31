module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import TauCeti.Algebra.Module.GradedModule.HomogeneousPart
import TauCeti.Algebra.DirectSum.Internal
import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.pairing_projection
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.section_degree.bulk.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreFromLoop_degree
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading.api
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "J" => {a : ℕ // 0 < a}
local notation "F[" Y "]" => ComplexPoint (SmoothProjectiveComplexVariety.over Y)

/-- When all section classes have a common Novikov degree, the predicted
homogeneous part of any representing map still represents the section coefficient. -/
theorem seidelSectionCoefficient_homogeneousPart {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [ModObj (T).X Y.over] [MulAction ℂˣ F[Y]] [ContinuousSMul ℂˣ F[Y]]
    (action : IsRankOneTorusAction Y) (E : SeidelVariety k Y)
    (degree : J → ℕ) (bulk : J → BorelCohomologyRing F[Y] ℂ)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0) (odd : J → Bool)
    (sec : EquivariantNumericalCurveGroup Y.over)
    (mb : (({a : J // Even (degree a)} →₀ ℕ) × Finset {a : J // Odd (degree a)}))
    (c : ℤ) (hc : ∀ ε, E.IsSectionClass ε sec → novikovCurveDegree E.variety ε = c)
    (K : LocalizedBorelLoopCohomology F[Y] ℂ →ₗ[ℂ] LocalizedBorelLoopCohomology F[Y] ℂ) :
    let L := borelLoopToRational F[Y]
    let G : TauCeti.InternalGrading ℂ (LocalizedBorelLoopCohomology F[Y] ℂ) ℤ :=
      ⟨localizedBorelLoopDegree F[Y] ℂ, localizedBorelLoopDegree_isInternal F[Y] ℂ⟩
    let B := fun y => seidelFibrePairing k Y action
      (seidelTransport k F[Y] (seidelFibreFromLoop 0 F[Y] y))
    let R := fun p => seidelSectionCoefficient E bulk odd sec (bulkIndexExponent mb)
      (seidelFibreFromLoop 0 F[Y] p)
    let d := 4 - c - (CountableSuperPolynomialAlgebra.monomialBidegree degree mb).1
    (∀ p, ∃ y, K (L p) = L y ∧ ∀ a, B y a = R p a) →
      ∀ p, ∃ y, G.homogeneousPart G K d (L p) = L y ∧ ∀ a, B y a = R p a := by
  classical
  intro L G B R d hK
  let _ : DirectSum.Decomposition G.piece := G.isInternal.chooseDecomposition
  let H := borelLoopIntegerGrading (R := ℂ) F[Y]
  let K' := G.homogeneousPart G K d
  let P := BorelLoopCohomologyRing F[Y] ℂ
  have hL (i : ℤ) (x : P) (hx : x ∈ H.piece i) : L x ∈ G.piece i :=
    borelLoopLocalization_preservesDegree F[Y] i hx
  let Bₗ := (seidelFibrePairing k Y action).comp
    ((seidelTransport k F[Y]).toLinearMap.comp (seidelFibreFromLoop 0 F[Y]).toLinearMap)
  have hadd (x y : P) : B (x + y) = B x + B y := Bₗ.map_add x y
  have hsub (x y : P) : B (x - y) = B x - B y := Bₗ.map_sub x y
  have hz : B 0 = 0 := Bₗ.map_zero
  -- The difference takes values in the radical. This is additive even if
  -- no finiteness theorem for the sum over section classes is available.
  have radical (p : P) : ∃ z, (K' - K) (L p) = L z ∧ B z = 0 := by
    induction p using DirectSum.Decomposition.inductionOn H.piece with
    | zero => exact ⟨0, by rw [map_zero, map_zero], hz⟩
    | add p q hp hq =>
      obtain ⟨u, hu, hu'⟩ := hp
      obtain ⟨v, hv, hv'⟩ := hq
      exact ⟨u + v, by rw [map_add, map_add, hu, hv, map_add],
        by rw [hadd, hu', hv', add_zero]⟩
    | @homogeneous i p =>
      have hp : (p : P) ∈ H.piece i := p.property
      by_cases hi : 0 ≤ i
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨i.toNat, (Int.toNat_of_nonneg hi).symm⟩
        obtain ⟨y, hy, hy'⟩ := hK p
        let y' : P := DirectSum.decompose H.piece y ((n : ℤ) + d)
        have hval : K' (L p) = L y' := by
          rw [show K' = G.homogeneousPart G K d from rfl,
            G.homogeneousPart_apply_of_mem G K d (hL n p hp), hy]
          exact (DirectSum.map_decompose_shift H.piece G.piece L.toAddMonoidHom id
            Function.injective_id hL ((n : ℤ) + d) y).symm
        have heq : B y' = B y := by
          apply seidelFibrePairing_decompose_loop k Y action y ((n : ℤ) + d)
          intro t a ha m hm
          change (B y a).coeff m ≠ 0 at hm
          rw [hy' a] at hm
          obtain ⟨ε, hε, hdeg⟩ := seidelSectionCoefficient_coeff_degree E degree bulk hbulk
            odd sec mb n t (seidelFibreFromLoop 0 F[Y] p) a
            (seidelFibreFromLoop_degree 0 F[Y] n hp) ha m hm
          rw [hc ε hε] at hdeg
          dsimp only [d]
          omega
        exact ⟨y' - y, by rw [LinearMap.sub_apply, hval, hy, map_sub],
          by rw [hsub, heq, sub_self]⟩
      · have hp0 : (p : P) = 0 := by
          change (p : P) ∈ (borelLoopIntegerGrading F[Y]).piece i at hp
          simp only [borelLoopIntegerGrading_piece, mem_borelLoopIntegerDegree_iff] at hp
          apply AddMonoidAlgebra.ext
          apply Finsupp.ext
          intro n
          apply DirectSum.ext
          intro j
          change ((p : P).coeff n) j = ((0 : P).coeff n) j
          rw [Polynomial.coeff_zero, DirectSum.zero_apply]
          exact hp n j (by omega)
        exact ⟨0, by rw [hp0, map_zero, map_zero], hz⟩
  intro p
  obtain ⟨y, hy, hpair⟩ := hK p
  obtain ⟨z, hzL, hzB⟩ := radical p
  refine ⟨z + y, ?_, fun a => ?_⟩
  · rw [map_add, ← hzL, ← hy, LinearMap.sub_apply, sub_add_cancel]
  · rw [hadd, hzB, zero_add, hpair]

end HodgeAtoms
