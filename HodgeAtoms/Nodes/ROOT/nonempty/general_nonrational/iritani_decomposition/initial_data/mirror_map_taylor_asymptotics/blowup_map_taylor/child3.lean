module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_interior_dual_weights
public import Mathlib.Algebra.MonoidAlgebra.Grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child3_r_two_q

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- At `Q_W = 0` (retaining `𝔮`) and `ϑ = 0`, the constant term of the actual normalized
blowup mirror map `P.blowup.primary` vanishes: for every `k : ℤ`, the value at the lattice point
`k • qExponent _` and zero bulk monomial is `0`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child3"]
theorem blowupMapTaylor_child3
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let Hslice := (actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))).2.2
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
        GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
        ∀ k : ℤ, P.blowup.primary (k • qExponent _) 0 = 0 := by
  classical
  refine fun b one degree hb1 hbdeg P hP k => ?_
  let frame : MasterEquivariantFrame X I g N := ⟨b, degree, hbdeg⟩
  have hP' : GeometricFourierUnitFactorization X I r hr codimension g N
      frame.basis one frame.degree P := hP
  have hnorm := geometricFourierUnitFactorization_blowup_norm X I r hr codimension g
    frame one P hP'
  let NX := oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
  let lat := equivariantCurveLattice (K := ℂ) (R := ℂ) X.over I r hr codimension _ g
  let QW := lat.2.1.1
  let Ct := lat.2.1.2.2
  let q : NX × (Fin 3 → ℤ) := qExponent NX
  obtain ⟨_, _, _, ℓXt, hℓXtpos, _⟩ :=
    HodgeAtoms.BlowupCoefficientRings.blowupInteriorDualWeights_exists
      (K := ℂ) (R := ℂ) X.over I r hr codimension _ g
  have hq_eq : q = (0, ![0, 1, -1]) := by
    apply Prod.ext
    · simp [q, qExponent]
    · funext i
      fin_cases i <;> simp [q, qExponent]
  have hqne : q ≠ 0 := by
    rw [hq_eq]
    intro h
    have := congrFun (congrArg Prod.snd h) 1
    simp at this
  have hqCt : q ∈ Ct := by
    change q ∈ (lat.2.1.1 ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, 0, 1])})
    rw [hq_eq]
    exact AddSubmonoid.mem_sup_left
      (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl))
  have hqpos : 0 < ℓXt q := hℓXtpos q hqCt hqne
  have hqweight : lat.1.2.2.2 q = 2 * ((r : ℤ) - 1) := by
    letI : X.over.left.Over S := ⟨X.over.hom⟩
    have : IsProper (X.over.left ↘ S) := by
      change IsProper X.over.hom
      infer_instance
    change 2 * degreeOnNumericalQuotient (X.over.left ↘ S) _ 0 +
      4 * 0 + 2 * (r : ℤ) * 1 + 2 * (-1) = 2 * ((r : ℤ) - 1)
    rw [map_zero]
    ring
  have hQWle : ∀ d ∈ QW, d ∈ Ct := by
    intro d hd
    change d ∈ (lat.2.1.1 ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, 0, 1])})
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left hd)
  by_cases hk0 : k = 0
  · subst k
    have hzero_surv :
        0 ∈ Ct ∧ (0 - q ∉ Ct) ∧ ∀ d ∈ QW, d ≠ 0 → 0 - d ∉ Ct := by
      refine ⟨Ct.zero_mem, ?_, ?_⟩
      · intro hm
        have hneg : ℓXt (0 - q) < 0 := by
          simp [hqpos]
        have hne : 0 - q ≠ 0 := by
          intro h0
          exact hqne (by simpa using congrArg Neg.neg h0)
        have hpos := hℓXtpos (0 - q) hm hne
        linarith
      · intro d hd hdne hm
        have hneg : ℓXt (0 - d) < 0 := by
          have hdpos : 0 < ℓXt d := hℓXtpos d (hQWle d hd) hdne
          simp [hdpos]
        have hne : 0 - d ≠ 0 := by
          intro h0
          exact hdne (by simpa using congrArg Neg.neg h0)
        have hpos := hℓXtpos (0 - d) hm hne
        linarith
    have hres := (hnorm 0 hzero_surv).1
    have hleadne : (0 : NX × (Fin 3 → ℤ)) ≠ ((0, ![0, 0, 1]) : NX × (Fin 3 → ℤ)) := by
      intro h
      have := congrFun (congrArg Prod.snd h) 2
      simp at this
    have hres0 : P.blowup.primary 0 0 = 0 := by
      rw [if_neg hleadne] at hres
      exact hres
    simpa [q] using hres0
  · by_cases hkneg : k < 0
    · have hnotCt : k • q ∉ Ct := by
        intro hmem
        have hneg : ℓXt (k • q) < 0 := by
          rw [map_zsmul, zsmul_eq_mul]
          exact mul_neg_of_neg_of_pos (by exact_mod_cast hkneg) hqpos
        have hne : k • q ≠ 0 := by
          intro h0
          have : ℓXt (k • q) = 0 := by rw [h0, map_zero]
          linarith
        have hpos := hℓXtpos (k • q) hmem hne
        linarith
      exact (P.blowup.support (k • q) 0 (Or.inl hnotCt)).1
    · have hkpos : 0 < k := by omega
      apply DirectSum.ext
      intro n
      by_contra hn
      have hdeg : (n : ℤ) + lat.1.2.2.2 (k • q) +
          (0 : Fin N ×ₗ ℕ →₀ ℕ).sum
            (fun a e => (e : ℤ) * (2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ))) = 2 :=
        P.blowup.primary_degree (k • q) 0 n hn
      rw [map_zsmul, hqweight, smul_eq_mul, Finsupp.sum_zero_index, add_zero] at hdeg
      have hr' : 1 ≤ (r : ℤ) - 1 := by omega
      have hk' : 1 ≤ k := by omega
      have hl := mul_le_mul hk' hr' (by decide : (0 : ℤ) ≤ 1) hkpos.le
      have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
      have hprod : k * ((r : ℤ) - 1) = 1 := by nlinarith
      have hk1 : k = 1 := by nlinarith
      have hr2 : r = 2 := by rw [hk1, one_mul] at hprod; omega
      have hn' : n = 0 := by rw [hk1, hr2] at hdeg; omega
      subst k
      subst r
      subst n
      rw [one_zsmul] at hn
      exact hn (blowupMapTaylor_child3_rTwoQ X I codimension g N b one degree hb1 hbdeg P hP)

end HodgeAtoms
