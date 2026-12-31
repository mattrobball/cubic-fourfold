module
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.commute_cap
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.GroupTheory.Submonoid.Centralizer
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Ring.Commute
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Cap[" X "]" => Module.End Λ (LocalizedEquivariantChow X)
local notation "Quo[" X "]" => stackActionQuotient T (X).stack (X).action

/-- A single commutative submonoid contains all cotangent powers,
Euler factors and signed inverse flag powers on the diagonal slice. -/
theorem bigJFixed_cut_operators (Q : AffineEquivariantDMStack ℂ 1) :
    let R := Cap[Q]
    let Bun := StackFiniteLocallyFreeModule (Quo[Q]).X
    let eu := fun (E : Bun) (d : ℕ) (χ : ULift.{0} (Fin 1) →₀ ℤ) =>
      localizedEquivariantChowCap Q (characterWeightEulerFactor Q E d χ)
    ∃ A : Submonoid R, IsMulCommutative A ∧
      (∀ (E : Bun) (d : ℕ), (∀ x y, (E.pullback x).rank y = d) →
        ∀ i, localizedEquivariantChernCap Q E i ∈ A) ∧
      (∀ (E : Bun) (d : ℕ), (∀ x y, (E.pullback x).rank y = d) →
        ∀ χ, eu E d χ ∈ A) ∧
      (∀ (E : Bun) (d : ℕ), (∀ x y, (E.pullback x).rank y = d) →
        ∀ χ (x : Rˣ), ↑x = eu E d χ →
        ∀ t : ℕ, (-1 : R) ^ (t+1) * (↑(x ^ (-(t : ℤ) - 1)) : R) ∈ A) ∧
      (∀ {I : Type} (E : I → Bun) (d : I → ℕ), (∀ i x y, ((E i).pullback x).rank y = d i) →
        ∀ (χ : I → ULift.{0} (Fin 1) →₀ ℤ) (l : List I),
          localizedEquivariantChowCap Q (l.map fun i => characterWeightEulerFactor Q (E i) (d i) (χ i)).prod ∈ A) := by
  intro R Bun eu
  let good : R → Prop := fun z => ∃ (E : Bun) (d : ℕ),
    (∀ x y, (E.pullback x).rank y = d) ∧
    ((∃ i, z = localizedEquivariantChernCap Q E i) ∨ ∃ χ, z = eu E d χ)
  have mixed {E G : Bun} {d r : ℕ} (hE : ∀ x y, (E.pullback x).rank y = d)
      (hr : ∀ x y, (G.pullback x).rank y = r) (i χ) :
      Commute (localizedEquivariantChernCap Q E i) (eu G r χ) := by
    unfold eu characterWeightEulerFactor
    rw [localizedEquivariantChowCap_finset_sum]
    apply Commute.sum_right
    intro t _
    rw [localizedEquivariantChowCap_mul,localizedEquivariantChowCap_pow,
      localizedEquivariantChowCap_homogeneousOperation,← localizedEquivariantChernCap_eq]
    refine (commute_localizedEquivariantChernCap Q _ _ hE hr i t).mul_right (Commute.pow_right ?_ _)
    rw [Commute]
    apply LinearMap.ext
    intro u
    simp only [mul_apply_eq_comp,localizedEquivariantChowCap_coefficientMap,map_smul]
  have comm {x y} (hx : good x) (hy : good y) : Commute x y := by
    obtain ⟨E,d,hE,hx⟩ := hx
    obtain ⟨F,a,hF,hy⟩ := hy
    rcases hx with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases hy with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact commute_localizedEquivariantChernCap Q E F hE hF i j
    · exact mixed hE hF i j
    · exact (mixed hF hE j i).symm
    · exact commute_localizedEquivariantChowCap_characterWeightEulerFactor Q E F hE hF d a i j
  let S : Set R := {x | x = -1 ∨ good x ∨ ∃ (v : Rˣ) (z : ℤ), good v ∧ x = ↑(v ^ z)}
  have pair : S.Pairwise Commute := by
    intro x hx y hy _
    rcases hx with rfl | hx | ⟨v,a,hv,rfl⟩
    · exact Commute.neg_one_left _
    · rcases hy with rfl | hy | ⟨w,b,hw,rfl⟩
      · exact Commute.neg_one_right _
      · exact comm hx hy
      · exact (comm hx hw).units_zpow_right b
    · rcases hy with rfl | hy | ⟨w,b,hw,rfl⟩
      · exact Commute.neg_one_right _
      · exact (comm hv hy).units_zpow_left a
      · exact ((comm hv hw).units_zpow_left a).units_zpow_right b
  let A := Submonoid.closure S
  have mem {x} (h : good x) : x ∈ A := Submonoid.subset_closure (Or.inr (Or.inl h))
  refine ⟨A,Submonoid.isMulCommutative_closure R pair,?_,?_,?_,?_⟩
  · exact fun E d h i => mem ⟨E,d,h,Or.inl ⟨i,rfl⟩⟩
  · exact fun E d h χ => mem ⟨E,d,h,Or.inr ⟨χ,rfl⟩⟩
  · intro E d h χ x hx t
    refine A.mul_mem (A.pow_mem (Submonoid.subset_closure (Or.inl rfl)) _) ?_
    exact Submonoid.subset_closure (Or.inr (Or.inr ⟨x,_,⟨E,d,h,Or.inr ⟨χ,hx⟩⟩,rfl⟩))
  · intro I E d h χ l
    rw [← localizedEquivariantChowCap_prod_list,List.map_map]
    apply A.list_prod_mem
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact mem ⟨E i,d i,h i,Or.inr ⟨χ i,rfl⟩⟩
end HodgeAtoms
