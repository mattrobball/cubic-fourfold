module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_euler
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.commute_cap
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
open Stack
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap" X:max => Module.End Λ (LocalizedEquivariantChow X)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Bun(" obj ")" => StackFiniteLocallyFreeModule (stackActionQuotient T (obj).stack (obj).action).X

/-- Ordered node Euler factors followed by the central cotangent powers
form a paired operator. Its first component commutes with every correction
by bundles of constant rank on the quotient. -/
theorem bigJFixed_central_pair {n s : ℕ} {I : Type} (X Y : AffineEquivariantDMStack ℂ 1)
    (B : Fin n → I → Bun(X)) (C : Fin n → I → Bun(Y)) (d : I → ℕ)
    (hB : ∀ i j x y, ((B i j).pullback x).rank y = d j)
    (E : Fin s → Bun(X)) (F : Fin s → Bun(Y)) (hE : ∀ i x y, ((E i).pullback x).rank y = 1)
    (L : List I) (χ : I → ULift.{0} (Fin 1) →₀ ℤ) (k : Fin s → ℕ) :
    let cap := fun (Z : AffineEquivariantDMStack ℂ 1) (N : Fin n → I → Bun(Z)) i =>
      localizedEquivariantChowCap Z (L.map fun j => characterWeightEulerFactor Z (N i j) (d j) (χ j)).prod
    let psi := fun (Z : AffineEquivariantDMStack ℂ 1) (V : Fin s → Bun(Z)) =>
      (List.ofFn fun i => localizedEquivariantChernCap Z (V i) 1 ^ k i).prod
    let a := (List.ofFn (cap X B)).prod * psi X E
    let b := (List.ofFn (cap Y C)).prod * psi Y F
    (∀ A : Subalgebra Λ (Cap X × Cap Y),
      (∀ i j l, (localizedEquivariantChernCap X (B i j) l, localizedEquivariantChernCap Y (C i j) l) ∈ A) →
      (∀ i, (localizedEquivariantChernCap X (E i) 1, localizedEquivariantChernCap Y (F i) 1) ∈ A) →
      (a,b) ∈ A) ∧
    ∀ {J : Type} (G : J → Bun(X)) (r : J → ℕ) (_ : ∀ j x y, ((G j).pullback x).rank y = r j)
      (ξ : J → ULift.{0} (Fin 1) →₀ ℤ) (l : List J),
      Commute a (l.map fun j => localizedEquivariantChowCap X
        (characterWeightEulerFactor X (G j) (r j) (ξ j))).prod := by
  intro cap psi a b
  constructor
  · intro A hn hp
    have mul {x u : Cap X} {y v : Cap Y} (h : (x,y) ∈ A) (g : (u,v) ∈ A) :
        (x*u,y*v) ∈ A := A.mul_mem h g
    refine mul ?_ ?_
    · rw [List.ofFn_eq_map,List.ofFn_eq_map]
      refine List.prod_hom_rel _ (r := fun x y => (x,y) ∈ A) A.one_mem ?_
      intro i x y h
      refine mul ?_ h
      unfold cap
      rw [← localizedEquivariantChowCap_prod_list, ← localizedEquivariantChowCap_prod_list,
        List.map_map,List.map_map]
      refine List.prod_hom_rel _ (r := fun x y => (x,y) ∈ A) A.one_mem ?_
      intro j u v hv
      exact mul (bigJFixed_match_euler X Y (B i j) (C i j) (d j) (χ j) A (fun l _ => hn i j l)) hv
    · unfold psi
      rw [List.ofFn_eq_map,List.ofFn_eq_map]
      refine List.prod_hom_rel _ (r := fun x y => (x,y) ∈ A) A.one_mem ?_
      intro i x y h
      exact mul (A.pow_mem (hp i) (k i)) h
  intro J G r hr ξ l
  apply Commute.list_prod_right
  intro z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  refine Commute.mul_left ?_ ?_
  · apply Commute.list_prod_left
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    unfold cap
    rw [← localizedEquivariantChowCap_prod_list,List.map_map]
    apply Commute.list_prod_left
    intro v hv
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
    exact commute_localizedEquivariantChowCap_characterWeightEulerFactor X (B i t) (G j)
      (hB i t) (hr j) (d t) (r j) (χ t) (ξ j)
  · apply Commute.list_prod_left
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    apply Commute.pow_left
    unfold characterWeightEulerFactor
    rw [localizedEquivariantChowCap_finset_sum]
    apply Commute.sum_right
    intro t _
    rw [localizedEquivariantChowCap_mul,localizedEquivariantChowCap_pow,
      localizedEquivariantChowCap_homogeneousOperation,← localizedEquivariantChernCap_eq]
    refine (commute_localizedEquivariantChernCap X _ _ (hE i) (hr j) 1 t).mul_right
      (Commute.pow_right ?_ _)
    rw [Commute]
    apply LinearMap.ext
    intro u
    simp only [mul_apply_eq_comp,localizedEquivariantChowCap_coefficientMap,map_smul]
end HodgeAtoms
