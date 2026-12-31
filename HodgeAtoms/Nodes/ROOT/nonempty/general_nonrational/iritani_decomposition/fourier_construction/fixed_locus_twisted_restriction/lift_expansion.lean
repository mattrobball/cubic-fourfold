module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_power
import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.additive_lift.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.unlocalize.api
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans DirectSum
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Rpol" => EquivariantChowCoefficients.{0} 1
local notation "Lloc" => Localization (equivariantChowDenominators.{0} 1)

/-- One extra character power suffices to expand a trivial-action class into
ordinary lifts with polynomial coefficients already in unlocalized Chow.
The extra factor also kills any torsion in the initial localized relation. -/
theorem bigJFixed_lift_expansion (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (proper : dmFiniteTypeProperStacks.IsProperStack (Base(G))) :
    let X := trivialEquivariantDMStack G hG 1
    let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
    let z : LocalizedTrivialActionBettiIndex 1 G → equivariantChowTotalModule X := fun i =>
      DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) (i.2.1 : ℤ)
        (trivialEquivariantChowLift 1 G hG i.1.2 i.2.1 i.2.2)
    ∀ y : equivariantChowTotalModule X,
    ∃ (m : ℕ) (s : Finset (LocalizedTrivialActionBettiIndex 1 G))
      (c : LocalizedTrivialActionBettiIndex 1 G → Rpol),
      (equivariantOpCap X (equivariantChowCoefficientMap X g) ^ m) y =
        ∑ i ∈ s, equivariantOpCap X (equivariantChowCoefficientMap X (c i)) (z i) := by
  classical
  intro X g z y
  let cap := (equivariantOpCap X).comp (equivariantChowCoefficientMap X)
  let t : (equivariantChowTotalModule X : Type _) →+ LocalizedEquivariantChow X :=
    ⟨⟨LocalizedEquivariantChow.tmul X 1, LocalizedEquivariantChow.tmul_zero X 1⟩,
      LocalizedEquivariantChow.tmul_add X 1⟩
  have scale (b : Rpol) (w : equivariantChowTotalModule X) :
      algebraMap Rpol Lloc b • t w = t (cap b w) :=
    (LocalizedEquivariantChow.smul_tmul X (algebraMap Rpol Lloc b) 1 w).trans
      (LocalizedEquivariantChow.tmul_algebraMap X b 1 w)
  have span : Submodule.span Lloc (Set.range (fun i => t (z i))) = ⊤ := by
    have h := localizedTrivialActionBettiGeneration 1 G hG proper
    have e : (fun i : LocalizedTrivialActionBettiIndex 1 G =>
        localizedHomogeneousChowClass X (i.2.1 : ℤ)
          (trivialEquivariantChowLift 1 G hG i.1.2 i.2.1 i.2.2)) = fun i => t (z i) := by
      funext i
      exact localizedHomogeneousChowClass_eq X _ _
    rw [← e]
    exact h
  have mem : t y ∈ LinearMap.range (Finsupp.linearCombination Lloc (fun i => t (z i))) := by
    rw [Finsupp.range_linearCombination, span]
    exact Submodule.mem_top
  obtain ⟨l,hl⟩ := LinearMap.mem_range.mp mem
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples
    (equivariantChowDenominators.{0} 1) l.support (fun i => l i)
  have hc : ∀ i ∈ l.support, ∃ b : Rpol, algebraMap Rpol Lloc b = d.val • l i :=
    fun i hi => (RingHom.mem_rangeS (f := algebraMap Rpol Lloc)).mp (hd i hi)
  choose! c hc using hc
  have hz : t (cap d.val y - ∑ i ∈ l.support, cap (c i) (z i)) = 0 := by
    rw [map_sub, sub_eq_zero, map_sum, ← scale, ← hl, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e : algebraMap Rpol Lloc (c i) = algebraMap Rpol Lloc d.val * l i :=
      (hc i hi).trans (Algebra.smul_def d.val (l i))
    rw [← scale, e, mul_smul]
  obtain ⟨a,ha⟩ := (localizedEquivariantChow_tmul_one_eq_zero_iff_general X _).mp hz
  rw [map_sub, sub_eq_zero, map_sum] at ha
  have he : cap (a.val * d.val) y = ∑ i ∈ l.support, cap (a.val * c i) (z i) := by
    simp only [map_mul, mul_apply_eq_comp]
    exact ha
  obtain ⟨m,q,hq,hm⟩ := bigJFixed_character_power (a*d)
  change a.val * d.val = q • g ^ m at hm
  let b := algebraMap ℚ Rpol q⁻¹
  have hb : g ^ m = b * (a.val * d.val) := by
    rw [hm, ← Algebra.smul_def, inv_smul_smul₀ hq]
  refine ⟨m,l.support,fun i => b * (a.val * c i),?_⟩
  change (cap g ^ m) y = ∑ i ∈ l.support, cap (b * (a.val * c i)) (z i)
  rw [← map_pow, hb, map_mul, mul_apply_eq_comp, he, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul cap b (a.val * c i)]; rfl

end HodgeAtoms
