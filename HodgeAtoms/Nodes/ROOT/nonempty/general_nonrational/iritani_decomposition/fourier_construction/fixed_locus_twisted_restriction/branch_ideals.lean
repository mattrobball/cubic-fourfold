module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Node.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.Node.BranchSequence
import TauCeti.RingTheory.Node.Derivation
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Node.Differential
import TauCeti.RingTheory.FittingIdeal.BaseChange
import Mathlib.RingTheory.Etale.Kaehler
import StacksFrontier.RingTheory.Flat.NonZeroDivisors
import Mathlib.Tactic.LinearCombination

public section

open TauCeti TauCeti.NodeAlgebra IsLocalRing

namespace HodgeAtoms

/-- Two generators of the node ideal with zero product must generate the
branch ideals separately, up to interchanging them. -/
theorem bigJFixed_branch_change {B : Type*} [CommRing B] [IsLocalRing B]
    (x y u v : B) (hxy : x*y = 0) (hreg : x+y ∈ nonZeroDivisors B)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u*v = 0)
    (hi : Ideal.span {x,y} = Ideal.span {u,v}) :
    (Ideal.span {u} = Ideal.span {x} ∧ Ideal.span {v} = Ideal.span {y}) ∨
    (Ideal.span {v} = Ideal.span {x} ∧ Ideal.span {u} = Ideal.span {y}) := by
  obtain ⟨b,c,rfl⟩ := Ideal.mem_span_pair.mp (show u ∈ Ideal.span {x,y} by
    rw [hi]; exact Ideal.subset_span (by simp))
  obtain ⟨d,e,rfl⟩ := Ideal.mem_span_pair.mp (show v ∈ Ideal.span {x,y} by
    rw [hi]; exact Ideal.subset_span (by simp))
  obtain ⟨p,q,hpq⟩ := Ideal.mem_span_pair.mp (show x+y ∈ Ideal.span {b*x+c*y,d*x+e*y} by
    rw [← hi]
    exact Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
  have splitBranch (X Y r s t w : B) (h : X * Y = 0)
      (hr : X + Y ∈ nonZeroDivisors B)
      (hz : (r*X+s*Y)*(t*X+w*Y) = 0)
      (hp : p*(r*X+s*Y)+q*(t*X+w*Y) = X+Y) :
      (IsUnit r ∧ t*X = 0) ∨ (IsUnit t ∧ r*X = 0) ∨ (r*X = 0 ∧ t*X = 0) := by
    have cancel := mem_nonZeroDivisors_iff_right.mp hr
    have hrt : r * (t * X) = 0 := by
      apply cancel
      apply cancel
      linear_combination X * hz + (2*r*t*X+r*t*Y-r*w*X-s*t*X-s*w*Y) * h
    have hlin : (1 - (p*r+q*t)) * X = 0 := by
      apply cancel
      linear_combination -X * hp + (p*s+q*w-p*r-q*t) * h
    rcases isUnit_or_isUnit_one_sub_self (p*r+q*t) with hunit | hunit
    · rcases isUnit_or_isUnit_of_isUnit_add hunit with hp' | hq'
      · have hru := isUnit_of_mul_isUnit_right hp'
        exact .inl ⟨hru, hru.mul_left_cancel (hrt.trans (mul_zero _).symm)⟩
      · have htu := isUnit_of_mul_isUnit_right hq'
        rw [mul_left_comm] at hrt
        exact .inr (.inl ⟨htu, htu.mul_left_cancel (hrt.trans (mul_zero _).symm)⟩)
    · have hx := hunit.mul_left_cancel (hlin.trans (mul_zero _).symm)
      exact .inr (.inr (by simp [hx]))
  have hx := splitBranch x y b c d e hxy hreg huv hpq
  have hy := splitBranch y x c b e d (by rwa [mul_comm]) (by rwa [add_comm])
    (by rw [add_comm (c*y), add_comm (e*y)]; exact huv)
    (by rw [add_comm (c*y), add_comm (e*y), add_comm y]; exact hpq)
  rcases hx with ⟨hb,hd⟩ | ⟨hd,hb⟩ | ⟨hb,hd⟩ <;>
    rcases hy with ⟨hc,he⟩ | ⟨he,hc⟩ | ⟨hc,he⟩
  all_goals first
    | exact (hu (by rw [hb, hc, zero_add])).elim
    | exact (hv (by rw [hd, he, zero_add])).elim
    | exact .inl (by rw [hd, hc, zero_add, add_zero, Ideal.span_singleton_mul_left_unit hb,
        Ideal.span_singleton_mul_left_unit he]; exact ⟨rfl, rfl⟩)
    | exact .inr (by rw [hb, he, zero_add, add_zero, Ideal.span_singleton_mul_left_unit hd,
        Ideal.span_singleton_mul_left_unit hc]; exact ⟨rfl, rfl⟩)

/-- The sum of the branch coordinates is regular over any coefficient ring. -/
theorem bigJFixed_branch_regular (R : Type*) [CommRing R] :
    coord (0 : R) 0 + coord 0 1 ∈ nonZeroDivisors (NodeAlgebra R 0) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  have h := congrArg (branchMap R) hz
  rw [map_mul, map_add, branchMap_coord_zero, branchMap_coord_one, map_zero] at h
  have cancel (p : Polynomial R) (hp : p * Polynomial.X = 0) : p = 0 :=
    (mem_nonZeroDivisors_iff_right.mp (Polynomial.X_mem_nonZeroDivisors (R := R))) p hp
  apply branchMap_injective R
  rw [map_zero]
  exact Prod.ext (cancel (branchMap R z).1 (by simpa using congrArg Prod.fst h))
    (cancel (branchMap R z).2 (by simpa using congrArg Prod.snd h))

/-- The unordered branch ideals on a common local étale refinement of
persistent node charts are independent of the chart. -/
theorem bigJFixed_branch_ideals (R : Type*) [CommRing R]
    {B : Type*} [CommRing B] [IsLocalRing B] [Algebra R B]
    [Algebra (NodeAlgebra R 0) B] [IsScalarTower R (NodeAlgebra R 0) B]
    [Algebra.FormallyEtale (NodeAlgebra R 0) B] [Module.Flat (NodeAlgebra R 0) B]
    (φ : NodeAlgebra R 0 →ₐ[R] B) (hφ : φ.toRingHom.FormallyEtale)
    (hn : ∀ i, residue B (φ (coord 0 i)) = 0) :
    let I := fun i => Ideal.span {algebraMap (NodeAlgebra R 0) B (coord 0 i)}
    let J := fun i => Ideal.span {φ (coord 0 i)}
    (J 0 = I 0 ∧ J 1 = I 1) ∨ (J 1 = I 0 ∧ J 0 = I 1) := by
  let A := NodeAlgebra R 0
  let f := algebraMap A B
  have : Module.Finite B Ω[B⁄R] :=
    .equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B)
  have fit (g : A →ₐ[R] B) (hg : g.toRingHom.FormallyEtale) :
      fittingIdeal B Ω[B⁄R] 1 = Ideal.span {g (coord 0 0), g (coord 0 1)} := by
    let : Algebra A B := g.toRingHom.toAlgebra
    have : IsScalarTower R A B := .of_algebraMap_eq fun r => (g.commutes r).symm
    have : Algebra.FormallyEtale A B := hg
    rw [IsBaseChange.fittingIdeal_eq_map (KaehlerDifferential.isBaseChange_of_formallyEtale R A B),
      fittingIdeal_differential_one, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    rfl
  have ne (i : Fin 2) : φ (coord 0 i) ≠ 0 := by
    let : Algebra A B := φ.toRingHom.toAlgebra
    have : IsScalarTower R A B := .of_algebraMap_eq fun r => (φ.commutes r).symm
    have : Algebra.FormallyEtale A B := hφ
    have hzero (j) : algebraMap (NodeAlgebra R 0) (ResidueField B) (coord 0 j) = 0 := by
      rw [IsScalarTower.algebraMap_apply (NodeAlgebra R 0) B (ResidueField B)]
      exact hn j
    have hv : (fun _ : Fin 2 => (1 : ResidueField B)) ∈ DerivationValues (0 : R) := by
      rw [mem_derivationValues_iff]
      simp only [Algebra.smul_def, hzero, zero_mul, add_zero]
    let D := (derivationEquivValues (0 : R)).symm ⟨_, hv⟩
    intro he
    have h : D.extendOfFormallyEtale B (φ (coord 0 i)) = 1 := by
      change D.extendOfFormallyEtale B (algebraMap A B (coord 0 i)) = _
      rw [Derivation.extendOfFormallyEtale_algebraMap, derivationEquivValues_symm_apply]
    rw [he, map_zero] at h
    exact zero_ne_one h
  refine bigJFixed_branch_change (f (coord 0 0)) (f (coord 0 1)) (φ (coord 0 0))
    (φ (coord 0 1)) ?_ ?_ (ne 0) (ne 1) ?_ ?_
  · rw [← map_mul, coord_zero_mul_coord_one, map_zero, map_zero]
  · rw [← map_add]
    exact Stacks.algebraMap_mem_nonZeroDivisors_of_flat (bigJFixed_branch_regular R)
  · rw [← map_mul, coord_zero_mul_coord_one, map_zero, map_zero]
  · exact (fit (IsScalarTower.toAlgHom R A B) (RingHom.formallyEtale_algebraMap.mpr
      (inferInstance : Algebra.FormallyEtale A B))).symm.trans (fit φ hφ)

end HodgeAtoms
