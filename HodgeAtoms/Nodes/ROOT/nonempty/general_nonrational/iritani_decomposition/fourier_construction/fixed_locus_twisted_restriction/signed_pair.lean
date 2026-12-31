module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_euler_inv
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap" X:max => Module.End Λ (LocalizedEquivariantChow X)
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Matched ordinary lines give matched signed descendant operators.
Only the outgoing character needs to be nonzero. The incoming powers
are multiplied in reverse marking order on both sides. -/
theorem bigJFixed_signed_pair {m : ℕ}
    (F G : FppfSliceStack (Spec (CommRingCat.of ℂ)))
    (hF : IsSeparatedDMFiniteType (OnBase F)) (hG : IsSeparatedDMFiniteType (OnBase G))
    {a : _} (ha : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) a)
    {b : _} (hb : IsTorsorQuotientCoconeEvaluation (𝟙 T) G G
      (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) b)
    (B : Fin (m+1) → StackFiniteLocallyFreeModule (OnBase F).X)
    (C : Fin (m+1) → StackFiniteLocallyFreeModule (OnBase G).X)
    (χ : Fin (m+1) → ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ (Fin.last m) ≠ 0)
    (hB : ∀ i x, ∀ t : x.base, ((B i).pullback x).rank t = 1)
    (hC : ∀ i x, ∀ t : x.base, ((C i).pullback x).rank t = 1) :
    let X := trivialEquivariantDMStack F hF 1
    let Y := trivialEquivariantDMStack G hG 1
    let V := fun i => stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T F a ha).left (B i)
    let W := fun i => stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T G b hb).left (C i)
    let f := fun i => localizedEquivariantChowCap X (characterWeightEulerFactor X (V i) 1 (χ i))
    let g := fun i => localizedEquivariantChowCap Y (characterWeightEulerFactor Y (W i) 1 (χ i))
    ∀ (A : Subalgebra Λ (Cap X × Cap Y)),
    (∀ i j, (localizedEquivariantChernCap X (V i) j, localizedEquivariantChernCap Y (W i) j) ∈ A) →
    ∀ (x : (Cap X)ˣ) (y : (Cap Y)ˣ), ↑x = f (Fin.last m) → ↑y = g (Fin.last m) →
    ∀ (t : ℕ) (k : Fin m → ℕ),
      ((-1 : Cap X) ^ (t+1) * (↑(x ^ (-(t : ℤ) - 1)) : Cap X) *
        (List.ofFn fun i : Fin m => f i.castSucc ^ k i).reverse.prod,
       (-1 : Cap Y) ^ (t+1) * (↑(y ^ (-(t : ℤ) - 1)) : Cap Y) *
        (List.ofFn fun i : Fin m => g i.castSucc ^ k i).reverse.prod) ∈ A := by
  intro X Y V W f g A h x y hx hy t k
  obtain ⟨x',y',hx',hy',hi⟩ := bigJFixed_match_euler_inv F G hF hG ha hb
    (B (Fin.last m)) (C (Fin.last m)) 1 _ hχ (hB _) (hC _) A (fun j _ => h _ j)
  have ex : x' = x := Units.ext (hx'.trans hx.symm)
  have ey : y' = y := Units.ext (hy'.trans hy.symm)
  subst x' y'
  have mul {u u' : Cap X} {v v' : Cap Y} (h : (u,v) ∈ A) (h' : (u',v') ∈ A) :
      (u*u',v*v') ∈ A := A.mul_mem h h'
  have pairpow {u : Cap X} {v : Cap Y} (h : (u,v) ∈ A) (n : ℕ) : (u^n,v^n) ∈ A := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; exact A.one_mem
    | succ n ih => rw [pow_succ,pow_succ]; exact mul ih h
  have inv : ((↑(x ^ (-(t : ℤ) - 1)) : Cap X), (↑(y ^ (-(t : ℤ) - 1)) : Cap Y)) ∈ A := by
    rw [show -(t : ℤ) - 1 = -((↑(t+1 : ℕ)) : ℤ) by omega,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,
      ← inv_pow,← inv_pow,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
    exact pairpow hi _
  have sign : ((-1 : Cap X),(-1 : Cap Y)) ∈ A := A.neg_mem A.one_mem
  refine mul (mul (pairpow sign (t+1)) inv) ?_
  rw [List.ofFn_eq_map,List.ofFn_eq_map,← List.map_reverse,← List.map_reverse]
  refine List.prod_hom_rel _ (r := fun a b => (a,b) ∈ A) A.one_mem ?_
  intro i u v huv
  exact mul (pairpow (bigJFixed_match_euler X Y (V i.castSucc) (W i.castSucc)
    1 (χ i.castSucc) A (fun j _ => h _ j)) (k i)) huv
end HodgeAtoms
