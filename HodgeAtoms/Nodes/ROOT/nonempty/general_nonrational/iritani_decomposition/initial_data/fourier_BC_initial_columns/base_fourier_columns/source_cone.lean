module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.cone_finite
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.infinity_degree_nonneg
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.zero_survives

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The source chamber cone contains no two opposite nonzero exponents. -/
@[blueprint "master_source_cone_pointed"]
theorem masterSourceCone_add_eq_zero
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    ∀ u ∈ lat.2.1.2.1, ∀ v ∈ lat.2.1.2.1, u + v = 0 → u = 0 ∧ v = 0 := by
  intro lat u hu v hv huv
  have h2 := masterQW_snd_two_eq_zero X I r hr codimension g ω 0
  have h1 := masterQW_infinityDegree_nonneg X I r hr codimension g ω 0
  dsimp only at h1 h2
  have hpos := (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω).1
  have hQ : ∀ q ∈ lat.2.1.1, ∀ d ∈ lat.2.1.1, q + d = 0 → d = 0 := by
    intro q hq d hd hsum
    have hsum' : (⟨q, hq⟩ : lat.2.1.1) + ⟨d, hd⟩ = 0 := Subtype.ext hsum
    have hE := congrArg (masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω) hsum'
    rw [map_add, map_zero] at hE
    by_contra hd0
    have hne : (⟨d, hd⟩ : lat.2.1.1) ≠ 0 := fun h => hd0 (congrArg Subtype.val h)
    have h4 := hpos ⟨d, hd⟩ hne
    by_cases hq0 : (⟨q, hq⟩ : lat.2.1.1) = 0
    · rw [hq0, map_zero, zero_add] at hE
      exact h4.ne' hE
    · linarith [hpos ⟨q, hq⟩ hq0]
  obtain ⟨q, hq, a, b, rfl⟩ := mem_sup_two_closures
    ((fourierInputCX_eq X I r hr codimension g).le hu)
  obtain ⟨q', hq', a', b', rfl⟩ := mem_sup_two_closures
    ((fourierInputCX_eq X I r hr codimension g).le hv)
  have e0 : q.2 0 + a • (1 : ℤ) + b • (0 : ℤ) + (q'.2 0 + a' • (1 : ℤ) + b' • (0 : ℤ)) = 0 :=
    congrFun (congrArg Prod.snd huv) 0
  have e2 : q.2 2 + a • (-1 : ℤ) + b • (1 : ℤ) + (q'.2 2 + a' • (-1 : ℤ) + b' • (1 : ℤ)) = 0 :=
    congrFun (congrArg Prod.snd huv) 2
  have f0 := h1 q hq
  have f0' := h1 q' hq'
  have f2 := h2 q hq
  have f2' := h2 q' hq'
  simp only [nsmul_eq_mul, mul_one, mul_zero, mul_neg] at e0 e2
  obtain rfl : a = 0 := by omega
  obtain rfl : a' = 0 := by omega
  obtain rfl : b = 0 := by omega
  obtain rfl : b' = 0 := by omega
  simp only [zero_nsmul, add_zero] at huv ⊢
  exact ⟨hQ q' hq' q hq (by rw [add_comm]; exact huv), hQ q hq q' hq' huv⟩

/-- An exponent of the source chamber cone with trivial first substitution coordinate and second
coordinate below the ramification index is zero. -/
@[blueprint "master_source_cone_substitution_small"]
theorem masterSourceCone_eq_zero_of_substitution
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (s : ℕ) :
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let sub := blowupSubstitutionCoordinates (oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) s
    ∀ l ∈ lat.2.1.2.1, sub.1 l = 0 → sub.2 l < s → l = 0 := by
  intro lat sub l hl h1 h2
  dsimp only [sub] at h1 h2
  rw [blowupSubstitution_fst_apply] at h1
  rw [blowupSubstitution_snd_apply] at h2
  have e1 : l.1 = 0 := congrArg Prod.fst h1
  have e0 : l.2 0 = 0 := congrFun (congrArg Prod.snd h1) 0
  have e3 : l.2 1 + l.2 2 = 0 := congrFun (congrArg Prod.snd h1) 1
  have hneg : l.2 2 ≤ 0 := by
    by_contra hc
    have hc' : 1 ≤ l.2 2 := by omega
    have hs : (0 : ℤ) ≤ s := Int.natCast_nonneg s
    nlinarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, l.2 2 = -(n : ℤ) := ⟨(-(l.2 2)).toNat, by omega⟩
  have hl' : l + n • (0, ![0, -1, 1]) = 0 := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp [e1]
    · fin_cases i <;> simp [e0, hn] <;> omega
  refine (masterSourceCone_add_eq_zero X I r hr codimension g ω l hl _
    ((fourierInputCX_eq X I r hr codimension g).ge (AddSubmonoid.nsmul_mem _
      (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl)) n)) hl').1

end HodgeAtoms
