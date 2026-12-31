module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
public import Mathlib.Algebra.MonoidAlgebra.Grading

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_interior_dual_weights

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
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

/-- Coefficientwise quadratic congruence: at `Q_W = 0` (retaining `𝔮`), the series
`T(ϑ)|_{Q_W=0} - κ_X̃(ϑ)` of the actual normalized blowup mirror map `P.blowup.primary`
minus the Kirwan restriction has vanishing coefficients at every total bulk degree `< 2`:
the constant term vanishes for every `𝔮^k`, and the linear term on the finite-slice
subspace `H` equals `κ_X̃` at `𝔮^0` and vanishes at every `𝔮^k` with `k ≠ 0`.
That is, `T(ϑ)|_{Q_W=0} - κ_X̃(ϑ) ∈ (ϑ)² H*(X̃)[𝔮][[ϑ]]`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child2"]
theorem blowupMapTaylor_child2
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
        (∀ k : ℤ, P.blowup.primary (k • qExponent _) 0 = 0) ∧
        (∀ (v : Hslice) (k : ℤ),
          ((b.repr v.1).sum fun i p =>
            p.sum fun m a =>
              a • P.blowup.primary (k • qExponent _) (Finsupp.single (toLex (i, m)) 1)) =
            if k = 0 then masterKirwanMapTotal X.over I g h v.1 else 0) := by
  intro F A H J bulk Hslice b one degree hb1 hbdeg P hP
  classical
  obtain ⟨poly, hpoly⟩ := blowupMapTaylor_child1 X I r hr codimension g h bX bZ hUnitX hUnitZ N
    b one degree hb1 hbdeg P hP
  have hc := blowupMapTaylor_child3 X I r hr codimension g h bX bZ hUnitX hUnitZ N
    b one degree hb1 hbdeg P hP
  have hcPoly : ∀ n : ℕ, (MvPowerSeries.coeff 0 poly).coeff n = 0 :=
    fun n => (hpoly 0 n).trans (hc n)
  have hneg : ∀ k : ℤ, k < 0 → ∀ e : J →₀ ℕ, P.blowup.primary (k • qExponent _) e = 0 := by
    intro k hkneg e
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let lat := equivariantCurveLattice (K := ℂ) (R := ℂ) X.over I r hr codimension _ g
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
    have hnotCt : k • q ∉ Ct := by
      intro hmem
      have hneg : ℓXt (k • q) < 0 := by
        rw [map_zsmul, zsmul_eq_mul]
        exact mul_neg_of_neg_of_pos (by exact_mod_cast hkneg) hqpos
      by_cases hz : k • q = 0
      · rw [hz, map_zero] at hneg
        exact (lt_irrefl 0) hneg
      · exact (not_lt_of_gt (hℓXtpos _ hmem hz)) hneg
    exact (P.blowup.support (k • q) e (Or.inl hnotCt)).1
  refine ⟨?_, blowupMapTaylor_child4 X I r hr codimension g h bX bZ hUnitX hUnitZ N
    b one degree hb1 hbdeg P hP⟩
  intro k
  by_cases hk : k < 0
  · exact hneg k hk 0
  · lift k to ℕ using le_of_not_gt hk with n
    exact (hpoly 0 n).symm.trans (hcPoly n)

end HodgeAtoms
