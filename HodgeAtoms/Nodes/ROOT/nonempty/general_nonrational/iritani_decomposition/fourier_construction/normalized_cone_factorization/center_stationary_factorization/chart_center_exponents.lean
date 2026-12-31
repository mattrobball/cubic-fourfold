module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.exponent_facts
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.center_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.weight_energy
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

variable
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- A finite sublevel of the chart weight cannot contain all multiples of a
nonzero effective class, since the ample energy grows on those multiples. -/
theorem chart_center_weight_positive :
    let QW := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    ∀ wt : ↥QW →+ ℝ, (∀ B : ℝ, {q | wt q < B}.Finite) →
      (∀ q, q ≠ 0 → 0 < wt q) ∧ Nonempty (Finset.HasAntidiagonal ↥QW) := by
  intro QW wt hfin
  let model : Σ G : Grp (Over S), ModObj G.X Pline :=
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩
  let ω : AmpleRealDivisorClass C[X.over,I].blowUp :=
    Classical.choice (masterBlowup_exists_ample X.over I).2
  let Ew : QW →+ ℝ :=
    masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension model g) ω
  have hE := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension model g ω
  have hEpos : ∀ β : QW, β ≠ 0 → 0 < Ew β := hE.1
  have hpos : ∀ q, q ≠ 0 → 0 < wt q := by
    intro q hq
    by_contra! h
    obtain ⟨B, hB⟩ := ((hfin 1).image Ew).bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt (B / Ew q)
    have hm : wt (n • q) < 1 := by
      rw [map_nsmul, nsmul_eq_mul]
      exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h) zero_lt_one
    have hi : Ew (n • q) ≤ B := hB ⟨n • q, hm, rfl⟩
    rw [map_nsmul, nsmul_eq_mul] at hi
    exact (not_lt_of_ge hi) ((div_lt_iff₀ (hEpos q hq)).mp hn)
  exact ⟨hpos, nonempty_hasAntidiagonal_of_weight wt hpos hfin⟩

/-- The effective and Laurent coordinates of the center substitution, with the
joint finiteness and grading identities needed for the chart extension. -/
theorem exists_chart_center_exponents :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let Z := (masterCenterNormalData X I r hr codimension).1
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom :=
      smoothOfRelativeDimension_dim Z
    let Δ := effectiveNumericalCurveClasses Z.structureMap
    let ex := masterFourierNovikovExponents X I r hr codimension g
    ∃ (q : ↥Δ →+ ↥QW) (k : ↥Δ →+ ℤ),
      (∀ a, (q a).val = (ex.2.2 a).1) ∧ (∀ a, k a = (ex.2.2 a).2) ∧
      (∀ a, (lat.1.2.2.2.comp QW.subtype) (q a) - 2 * k a =
        novikov_ring.actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) a) ∧
      ∀ x, {a | ((q a).val, k a) = x}.Finite := by
  intro lat QW Z
  letI iZ := smoothOfRelativeDimension_dim Z
  let Δ := effectiveNumericalCurveClasses Z.structureMap
  let ex := masterFourierNovikovExponents X I r hr codimension g
  letI : IsProper (Z.over.left ↘ S) := inferInstanceAs (IsProper Z.over.hom)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) (Z.over.left ↘ S) := iZ
  obtain ⟨ha, _, hf, he, hd⟩ := centerExponentFacts X I r hr codimension g
  have hz : ex.2.2 0 = 0 := (masterFourierCenterExponent_ne_zero X I r hr codimension g).2
  let q : ↥Δ →+ ↥QW :=
    { toFun := fun a => ⟨(ex.2.2 a).1, he a⟩
      map_zero' := Subtype.ext (congrArg Prod.fst hz)
      map_add' := fun a b => Subtype.ext (congrArg Prod.fst (ha a b)) }
  let k : ↥Δ →+ ℤ :=
    { toFun := fun a => (ex.2.2 a).2
      map_zero' := congrArg Prod.snd hz
      map_add' := fun a b => congrArg Prod.snd (ha a b) }
  refine ⟨q, k, fun _ => rfl, fun _ => rfl, ?_, fun x => hf x⟩
  intro a
  exact (hd a).trans (actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree
    Z.over (TopologicalSpace.dim Z.over.left) a).symm

end HodgeAtoms
