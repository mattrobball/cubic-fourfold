module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Node.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_ideals
import Hironaka.Scheme.BlowUp.FlatColon
import StacksFrontier.RingTheory.Flat.NonZeroDivisors
import StacksFrontier.RingTheory.MvPolynomial.VariablePowerDivisibility
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.Pullback.Carrier

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.NodeAlgebra
namespace HodgeAtoms

/-- On a flat chart of a split node, inverting one coordinate kills precisely
the ideal of the opposite coordinate, even when the base has nilpotents. -/
theorem bigJFixed_branch_annihilator (R B : Type*) [CommRing R] [CommRing B]
    [Algebra (NodeAlgebra R 0) B] [Module.Flat (NodeAlgebra R 0) B] (i : Fin 2) :
    let x := algebraMap (NodeAlgebra R 0) B (coord (0 : R) i)
    let y := algebraMap (NodeAlgebra R 0) B (coord (0 : R) (1-i))
    RingHom.ker (algebraMap B (Localization.Away x)) = Ideal.span {y} := by
  intro x y
  let A := NodeAlgebra R 0
  let X := coord (0 : R) i
  let Y := coord (0 : R) (1-i)
  have hxy : x * y = 0 := by
    unfold x y
    rw [← map_mul, coord_mul_coord_one_sub, map_zero, map_zero]
  have reg : x+y ∈ nonZeroDivisors B := by
    unfold x y
    rw [← map_add]
    apply Stacks.algebraMap_mem_nonZeroDivisors_of_flat
    fin_cases i
    · exact bigJFixed_branch_regular R
    · rw [add_comm]; exact bigJFixed_branch_regular R
  have hc : (⊥ : Ideal A).colon (Ideal.span {X} : Ideal A) ≤ Ideal.span {Y} := by
    intro z hz
    obtain ⟨p, rfl⟩ := mk_surjective (0 : R) z
    have hp : p * MvPolynomial.X i ∈ RingHom.ker (mk (0 : R)).toRingHom := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_mul, mk_X]
      exact Ideal.mem_bot.mp (Ideal.mem_colon_span_singleton.mp hz)
    rw [AlgHom.toRingHom_eq_coe, ker_mk, map_zero, sub_zero] at hp
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hp
    have he : p = MvPolynomial.X (1-i) * w := by
      apply Stacks.MvPolynomial.X_pow_mul_left_injective i 1
      dsimp only
      rw [pow_one, mul_comm _ p, hw, ← mul_assoc]
      fin_cases i
      · rfl
      · exact congrArg (· * w) (mul_comm (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X 1))
    rw [he, map_mul, mk_X]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  have hb := Ideal.map_mono (f := algebraMap A B) hc
  rw [Ideal.map_colon_of_fg_of_flat _ _ (Submodule.fg_span_singleton X), Ideal.map_bot,
    Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at hb
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · intro z hz
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers x)
      (Localization.Away x) z).mp (RingHom.mem_ker.mp hz)
    change x ^ n * z = 0 at hn
    apply hb
    rw [Ideal.mem_colon_span_singleton, Ideal.mem_bot]
    change z * x = 0
    clear hz
    induction n with
    | zero => simp at hn; rw [hn, zero_mul]
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst n; simpa [mul_comm] using hn
      apply ih
      apply (mem_nonZeroDivisors_iff_right.mp reg)
      rw [mul_add, mul_right_comm, ← pow_succ, hn, zero_add, mul_right_comm]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      rw [pow_succ, mul_assoc (x ^ m) x y, hxy, mul_zero, zero_mul]
  · rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff (Submonoid.powers x)]
    exact ⟨⟨x, 1, pow_one _⟩, hxy⟩

/-- Recover a branch as the schematic closure of its punctured open on every
flat node chart. This defines the same closed subscheme on overlapping charts. -/
theorem bigJFixed_branch_closure (R B : Type) [CommRing R] [CommRing B]
    [Algebra (NodeAlgebra R 0) B] [Module.Flat (NodeAlgebra R 0) B] (i : Fin 2)
    {C : Scheme.{0}} (U : C.Opens) [QuasiCompact U.ι] (f : Spec (.of B) ⟶ C) [Flat f] :
    let x := algebraMap (NodeAlgebra R 0) B (coord (0 : R) i)
    let y := algebraMap (NodeAlgebra R 0) B (coord (0 : R) (1-i))
    let d := Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away x)))
    f ⁻¹' Set.range U.ι = Set.range d →
      U.ι.ker.comap f = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {y})))).ker := by
  intro x y d hd
  have h : Set.range (pullback.snd U.ι f) = Set.range d :=
    (Scheme.Pullback.range_fst_of_isPullback (IsPullback.of_hasPullback U.ι f).flip).trans hd
  rw [← U.ι.ker_eq_comap_of_isPullback_of_flat (IsPullback.of_hasPullback U.ι f),
    ← IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h, Scheme.Hom.ker_comp_of_isIso]
  unfold d
  rw [Stacks.AlgebraicGeometry.Scheme.ker_SpecMap, Stacks.AlgebraicGeometry.Scheme.ker_SpecMap]
  have hker : RingHom.ker (algebraMap B (Localization.Away x)) =
      RingHom.ker (Ideal.Quotient.mk (Ideal.span {y})) := by
    rw [Ideal.mk_ker]; exact bigJFixed_branch_annihilator R B i
  exact congrArg (fun I : Ideal B =>
    Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of B)).inv.hom)) hker

end HodgeAtoms
