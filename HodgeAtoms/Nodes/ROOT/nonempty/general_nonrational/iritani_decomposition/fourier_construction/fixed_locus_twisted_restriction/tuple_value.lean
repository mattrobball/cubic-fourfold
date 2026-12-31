module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_component
public section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
namespace HodgeAtoms
universe u

variable {S : Scheme.{u}} {C F : StackOver S}
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom

local notation "Laur" => LaurentPolynomial ℂ

/-- Evaluate one ordered tuple. The initial evaluation compares the order
of the marked insertions. Each binary diagonal supplies the signed test of
the first arm and the dual insertion on the remaining tower. -/
theorem bigJFixed_tuple_value {n s : ℕ} (B : Fin n → StackOver S)
    (a : Fin n → Hom C F) (b : ∀ i, Hom (B i) F)
    {ν : Type} [Fintype ν] (u : Fin n ↪ Fin s)
    {K M A : Type*} [CommRing K] [AddCommGroup M] [Module K M] [AddCommMonoid A]
    (free : Finset (Fin s)) (k₀ : Fin s → ℕ) (j : ℕ)
    (ψ : Fin (s+1) → Module.End K M) (D : Fin s → Module.End K M)
    (units : Fin s → (Module.End K M)ˣ)
    (nil : ∀ i ∉ free, IsNilpotent (ψ i.castSucc))
    (z : A →+ M) (test : M →+ Laur) (V : A)
    (inv : ℕ) (deg : ν → ℕ) (E : ν → ν → Laur)
    (arm : (Fin s → ℕ) → Fin n → ν → Laur)
    (occupied : (Fin s → ℕ) → Fin n → ν → Laur)
    (leg : Fin s → ℕ → ν → Laur) (last : ν → Laur)
    (T : (Fin s → ℕ) → (Fin (s+1) → ν) → Laur)
    (Z : (Fin s → ℕ) → List ν → Laur)
    (hocc : ∀ t l r, occupied t l r = (-1 : Laur)^(t (u l)+1) *
      ∑ i, (-1 : Laur)^deg i * E i r * arm t l i)
    (hZ : ∀ t (w : Fin n → ν), Z t (List.ofFn w) =
      ∑ v : Fin (s+1) → ν, (∏ l, E (w l) (v (u l).castSucc)) *
        (∏ i ∈ (Finset.univ.map u)ᶜ, leg i (t i) (v i.castSucc)) *
        last (v (Fin.last s)) * T t v)
    (ev : (Fin s → ℕ) → ∀ {m : ℕ} (e : Fin m → Fin n) (X : StackOver S),
      Hom X C → (∀ j, Hom X (B (e j))) → List ν → Laur)
    (base : ∀ t (e : Fin 0 → Fin n) (v : List ν), v.length = n →
      ev t e C (@CategoryStruct.id (Over (schemeStack S)) inferInstance C.toOver)
        (fun j => Fin.elim0 j) v = Z t v)
    (step : ∀ t {m : ℕ} (e : Fin (m+1) → Fin n) (v : List ν),
      v.length + (m+1) = n → (∀ j, (e j).val = v.length + j.val) →
      let h := fun j : Fin m => e j.succ
      let D := bigJFixedOrderedMatching (fun j => B (h j)) (fun j => a (h j)) (fun j => b (h j))
      let f : Hom D.1 F := cmp D.2.1 (a (e 0))
      let X := StackOver.twoFibreProduct f (b (e 0))
      let p := StackOver.twoFibreProductFst f (b (e 0))
      let q := StackOver.twoFibreProductSnd f (b (e 0))
      ev t e X (cmp p D.2.1)
        (fun i => Fin.cases (motive := fun i => Hom X (B (e i)))
          q (fun j => cmp p (D.2.2 j)) i) v =
        ∑ r, ((-1 : ℤ)^deg r) • (((-1 : Laur)^(t (u (e 0))+1) * arm t (e 0) r) * ev t h D.1 D.2.1 D.2.2 (v ++ [r]))) :
    let Q := bigJFixedOrderedMatching B a b
    (∀ t : Fin s → ℕ, test (((List.ofFn fun i =>
        ψ i ^ (Fin.snoc (α := fun _ => ℕ) t j i)).prod *
        (List.ofFn fun i => if i ∈ free then (if t i = k₀ i then (1 : Module.End K M) else 0)
          else (-1 : Module.End K M) ^ (t i + 1) * D i *
            (↑(units i ^ (-(t i : ℤ) - 1)) : Module.End K M)).prod) (z V)) =
      ((-1 : ℂ)^inv) • ev t id Q.1 Q.2.1 Q.2.2 []) →
    bigJFixed_towerFunctional free k₀ j ψ D units nil z test V =
      ∑ᶠ t : Fin s → ℕ, ((-1 : ℂ)^inv) • ∑ v : Fin (s+1) → ν,
        (∏ l, occupied t l (v (u l).castSucc)) *
        (∏ i ∈ (Finset.univ.map u)ᶜ, leg i (t i) (v i.castSucc)) *
        last (v (Fin.last s)) * T t v := by
  intro Q initial
  apply (bigJFixed_towerFunctional_eq_iff free k₀ j ψ D units nil z test V _).mpr
  refine finsum_congr fun t => (initial t).trans (congrArg (((-1 : ℂ)^inv) • ·) ?_)
  let P := fun l r => ((-1 : ℤ)^deg r) • ((-1 : Laur)^(t (u l)+1) * arm t l r)
  have hp (l r) : (∑ i, P l i * E i r) = occupied t l r := by
    rw [hocc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [P, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    ac_rfl
  refine (bigJFixed_tower_metric B a b u P (Z t) E
    (fun v => ∏ i ∈ (Finset.univ.map u)ᶜ, leg i (t i) (v i.castSucc))
    (fun v => last (v (Fin.last s))) (T t) (hZ t) (ev t) (base t) ?_).trans ?_
  · intro m e v hv he
    refine (step t e v hv he).trans (Finset.sum_congr rfl fun r _ => ?_)
    exact (smul_mul_assoc _ _ _).symm
  · simp only [hp]

end HodgeAtoms
