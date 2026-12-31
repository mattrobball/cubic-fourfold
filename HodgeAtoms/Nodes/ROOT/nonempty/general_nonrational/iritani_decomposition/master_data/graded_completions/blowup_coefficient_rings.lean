module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_lattice_coefficient_rings

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.CurveEnergyAndConeFiltrations

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

-- Retain the dependent lets in the quotient and algebra packages.
set_option cleanup.letToHave false in
/-- For the blowup degeneration geometry `(X, Z, W)` over an algebraically closed field `K`,
a commutative coefficient ring `R`, and the actual `Q_W, C_X, C_{X̃}` curve lattice data of
`equivariantCurveLattice`, this assembles:
- the Laurent graded completion `L = R[z]((𝔮^{-1/𝔰}))` in `a = 𝔮^{-1/𝔰}` with respect to `a^n R[z][a]`,
- the blowup coefficient rings `R_X(b) = R[z][[C_X, b]]`, `R_{X̃}(b) = R[z][[C_{X̃}, b]]`, and
  `A(b) = R[z]((𝔮^{-1/𝔰}))[[Q_W, b]]` as `AlgCat R` objects,
- the distinguished monomial `𝔮 = y S⁻¹` and ramification index `𝔰 = r - 1` (even `r`) or
  `2(r - 1)` (odd `r`),
- the continuous degree-preserving coefficient embeddings `R_X(b) → A(b)` and `R_{X̃}(b) → A(b)`
  induced by `S = y / 𝔮`, and
- the scalar bidegree assigning every scalar variable (including ramified roots of `𝔮`) even parity. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings"]
noncomputable def blowupCoefficientRings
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
    let hrZ : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    let lat := equivariantCurveLattice (K := K) R X I r hr hcodim model g
    let CX : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.2.1
    let CXtilde : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.2.2
    ∀ (φX : (NX × (Fin 3 → ℤ)) →+ ℝ),
      (∀ x ∈ CX, x ≠ 0 → 0 < φX x) →
      ∀ (φXtilde : (NX × (Fin 3 → ℤ)) →+ ℝ),
        (∀ x ∈ CXtilde, x ≠ 0 → 0 < φXtilde x) →
        ∀ (d : {a : ℕ // 0 < a} → ℕ),
          Σ (L R_X R_Xtilde A : AlgCat R),
            AbstractLatticeAlgebra R NX ×
            ℕ ×
            { f : R_X ⟶ A // Function.Injective f } ×
            { f : R_Xtilde ⟶ A // Function.Injective f } ×
            (ScalarVariable NX (r : ℤ) hrZ → ℤ × ZMod 2) := by
  classical
  intro XP1 pr1 hpr1 hXP1 phiHat hphiHat w hw NX hrZ lat CX CXtilde φX hφX φXtilde hφXtilde d
  let NW := oneCycleGroup (C[X,I].blowUp) ⧸
    (⨅ L : InvertibleSheaf (C[X,I].blowUp), (oneCyclePairing w L).ker)
  let MW : AddSubmonoid NW := effectiveNumericalCurveClasses w
  let coord : NW →+ NX × (Fin 3 → ℤ) := lat.1.2.1
  let degL : (NX × (Fin 3 → ℤ)) →+ ℤ := lat.1.2.2.2
  let QW : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.1
  let s : ℕ := lat.2.2.2.1
  let degA : ℤ := if Even (r : ℤ) then -2 else -1
  have hdegA : degA < 0 := by dsimp only [degA]; split_ifs <;> omega
  have hs_val : (s : ℤ) = if Even (r : ℤ) then (r : ℤ) - 1 else 2 * ((r : ℤ) - 1) := by
    change (ramificationIndex (r : ℤ) hrZ : ℤ) = _
    dsimp only [ramificationIndex]
    split_ifs <;> exact Int.toNat_of_nonneg (by omega)
  have hs_pos : 0 < (s : ℤ) := by rw [hs_val]; split_ifs <;> omega
  have hs_degA : (s : ℤ) * degA = -(2 * ((r : ℤ) - 1)) := by
    rw [hs_val]; dsimp only [degA]; split_ifs <;> ring
  have hcoord_inj : Function.Injective coord :=
    blowupCurveCoordinate_injective (K := K) R X I r hr hcodim model g
  have hQW_coord2 : ∀ q ∈ QW, q.2 2 = 0 := by
    intro q hq
    rcases hq with ⟨δ, _, rfl⟩
    rfl
  let eMW : MW →+ ℝ := (ampleCurveEnergy w ω).comp MW.subtype
  let coordinateEquiv : MW ≃+ QW :=
    AddSubmonoid.equivMapOfInjective MW coord hcoord_inj
  let eQW : QW →+ ℝ := eMW.comp coordinateEquiv.symm.toAddMonoidHom
  have hMW_pos_fin :
      (∀ m : MW, m ≠ 0 → 0 < eMW m) ∧ (∀ B : ℝ, {m : MW | eMW m < B}.Finite) :=
    ampleCurveEnergy_pos_and_finite w ω
  have heQW_pos (q : QW) (hq : q ≠ 0) : 0 < eQW q := by
    apply hMW_pos_fin.1
    intro h
    apply hq
    exact coordinateEquiv.symm.injective (h.trans coordinateEquiv.symm.map_zero.symm)
  have heQW_nonneg (q : QW) : 0 ≤ eQW q := by
    by_cases h : q = 0
    · rw [h, map_zero]
    · exact (heQW_pos q h).le
  have hfin_QW (B : ℝ) : ({q : QW | eQW q < B}).Finite := by
    refine ((hMW_pos_fin.2 B).image coordinateEquiv).subset ?_
    intro q hq
    exact ⟨coordinateEquiv.symm q, hq, coordinateEquiv.apply_symm_apply q⟩
  let πRaw := (blowupSubstitutionCoordinates NX s).1
  let νRaw := (blowupSubstitutionCoordinates NX s).2
  have hdeg_compat : ∀ v : NX × (Fin 3 → ℤ), degL (πRaw v) + νRaw v * degA = degL v := by
    intro v
    have h1 : degL (πRaw v) - degL v = 2 * ((r : ℤ) - 1) * v.2 2 := by
      change (2 * ?curveDegree + 4 * v.2 0 + 2 * (r : ℤ) * (v.2 1 + v.2 2) + 2 * 0) -
        (2 * ?curveDegree + 4 * v.2 0 + 2 * (r : ℤ) * v.2 1 + 2 * v.2 2) = 2 * ((r : ℤ) - 1) * v.2 2
      ring
    have h2 : νRaw v * degA = -(2 * ((r : ℤ) - 1) * v.2 2) := by
      change ((s : ℤ) * v.2 2) * degA = _
      calc ((s : ℤ) * v.2 2) * degA = ((s : ℤ) * degA) * v.2 2 := by ring
        _ = (-(2 * ((r : ℤ) - 1))) * v.2 2 := by rw [hs_degA]
        _ = -(2 * ((r : ℤ) - 1) * v.2 2) := by ring
    linarith
  have hdeg_g1 : degL (0, ![0, 1, -1]) = 2 * ((r : ℤ) - 1) := by
    let : X.left.Over S[K] := ⟨X.hom⟩
    have : IsProper (X.left ↘ S[K]) := by
      change IsProper X.hom
      infer_instance
    change 2 * degreeOnNumericalQuotient (X.left ↘ S[K]) _ 0 + 4 * 0 + 2 * (r : ℤ) * 1 + 2 * (-1) =
      2 * ((r : ℤ) - 1)
    rw [map_zero]; ring
  have hdeg_g2 : degL (0, ![0, 0, 1]) = 2 := by
    let : X.left.Over S[K] := ⟨X.hom⟩
    have : IsProper (X.left ↘ S[K]) := by
      change IsProper X.hom
      infer_instance
    change 2 * degreeOnNumericalQuotient (X.left ↘ S[K]) _ 0 + 4 * 0 + 2 * (r : ℤ) * 0 + 2 * 1 = 2
    rw [map_zero]; ring
  have hfib := blowupFiberClasses_mem_qW (K := K) R X I r hr hcodim model g
  let packed := blowupLatticeCoefficientRings NX R QW hQW_coord2 hfib degL r hr s hs_pos degA hdegA
      hdeg_compat hdeg_g1 hdeg_g2 eQW heQW_pos heQW_nonneg hfin_QW d
      φX hφX φXtilde hφXtilde
  exact ⟨packed.1.1, packed.1.2.1, packed.1.2.2.1, packed.1.2.2.2.1, lat.2.2.1, s,
    packed.1.2.2.2.2.1, packed.1.2.2.2.2.2, lat.2.2.2.2⟩

end HodgeAtoms.BlowupCoefficientRings
