module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.CechExplicitComparison
import StacksFrontier.AlgebraicGeometry.ComponentMultiplicity.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericPoint
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Invariance of a section whose power descends to the coarse open, tested on a reduced
relation chart: if `f ^ e` is the pullback of `g` along `ψ`, the two coarse composites
`π₁ ≫ ψ` and `π₂ ≫ ψ` agree, and a pair of maps `a, b : T ⟶ D` lifts étale-surjectively
to the chart `S`, then the pullbacks of `f` along `a` and `b` agree. On `S` the two
pullbacks of `f` have equal `e`-th powers; in characteristic one this is the claim, and
otherwise Frobenius power-subtraction and reducedness of `Γ(S)` give equality on `S`,
which descends along the flat surjective lift. -/
@[blueprint "coarse_generic_pullback_invariant_chart"]
theorem coarseGenericPullback_invariantChart
    {D V S T T' : Scheme.{u}} [AlgebraicGeometry.IsIntegral V] [AlgebraicGeometry.IsReduced S]
    (ψ : D ⟶ V) (VV : V.Opens) (hηVV : genericPoint V ∈ VV)
    (hψVV : (⊤ : D.Opens) ≤ ψ ⁻¹ᵁ VV)
    (f : Γ(D, ⊤)) (g : Γ(V, VV)) (n : ℕ)
    (hf : f ^ (ringExpChar ↥(V.residueField (genericPoint V)) ^ n) =
      ψ.appLE VV ⊤ hψVV g)
    (π₁ π₂ : S ⟶ D) (hcoarse : π₁ ≫ ψ = π₂ ≫ ψ)
    (q : T' ⟶ T) [Etale q] [Surjective q] (a b : T ⟶ D) (l : T' ⟶ S)
    (ha : l ≫ π₂ = q ≫ a) (hb : l ≫ π₁ = q ≫ b) :
    a.appTop f = b.appTop f := by
  classical
  set K := ↥(V.residueField (genericPoint V)) with hKdef
  set p : ℕ := ringExpChar K with hpdef
  set e : ℕ := p ^ n with hedef
  -- The pullbacks of `f` to `S` have equal `e`-th powers.
  have hψ1 : (⊤ : S.Opens) ≤ (π₁ ≫ ψ) ⁻¹ᵁ VV := by
    intro x _
    exact hψVV trivial
  have hψ2 : (⊤ : S.Opens) ≤ (π₂ ≫ ψ) ⁻¹ᵁ VV := by
    intro x _
    exact hψVV trivial
  have hpow1 : (π₁.appTop f) ^ e = (π₁ ≫ ψ).appLE VV ⊤ hψ1 g := by
    have hmp : (π₁.appTop f) ^ e = π₁.appTop (f ^ e) :=
      (map_pow (π₁.appTop).hom f e).symm
    rw [hmp, hf]
    have h := CategoryTheory.ConcreteCategory.congr_hom
      (Stacks.ArtinSchreier.appLE_comp_appTop π₁ ψ VV hψVV) g
    simpa using h
  have hpow2 : (π₂.appTop f) ^ e = (π₂ ≫ ψ).appLE VV ⊤ hψ2 g := by
    have hmp : (π₂.appTop f) ^ e = π₂.appTop (f ^ e) :=
      (map_pow (π₂.appTop).hom f e).symm
    rw [hmp, hf]
    have h := CategoryTheory.ConcreteCategory.congr_hom
      (Stacks.ArtinSchreier.appLE_comp_appTop π₂ ψ VV hψVV) g
    simpa using h
  have hpow : (π₁.appTop f) ^ e = (π₂.appTop f) ^ e := by
    rw [hpow1, hpow2]
    have h := Stacks.ArtinSchreier.appLE_eq_of_eq hcoarse VV ⊤ hψ1
    exact CategoryTheory.ConcreteCategory.congr_hom h g
  -- Equality on the reduced chart `S`.
  have hchart : π₁.appTop f = π₂.appTop f := by
    rcases expChar_is_prime_or_one K p with hp | hp
    · -- Characteristic `p`, prime: Frobenius on the reduced ring `Γ(S)`.
      haveI : Fact p.Prime := ⟨hp⟩
      by_cases hS : Nonempty S
      · haveI : Nonempty S := hS
        -- `Γ(V, VV)` has characteristic `p`, via its germ map to the function field.
        haveI : Nonempty ↥(VV : Set V) := ⟨⟨genericPoint V, hηVV⟩⟩
        haveI : CharP K p := hpdef ▸ (expChar_prime_iff K hp).mp inferInstance
        have hfield : IsField ↥(V.presheaf.stalk (genericPoint V)) :=
          Stacks.AlgebraicGeometry.isField_stalk_of_isMax
            (Stacks.AlgebraicGeometry.isMax_genericPoint V)
        letI : Field ↥(V.presheaf.stalk (genericPoint V)) := hfield.toField
        have hcharstalk : CharP ↥(V.presheaf.stalk (genericPoint V)) p :=
          RingHom.charP (V.residue (genericPoint V)).hom (RingHom.injective _) p
        have hgermchar : CharP Γ(V, VV) p :=
          RingHom.charP
            (@AlgebraicGeometry.Scheme.germToFunctionField V _ VV
              ⟨⟨genericPoint V, hηVV⟩⟩).hom
            (@AlgebraicGeometry.Scheme.germToFunctionField_injective V _ VV
              ⟨⟨genericPoint V, hηVV⟩⟩) p
        -- Transport characteristic `p` to `Γ(S, ⊤)` along `(π₁ ≫ ψ).appLE`.
        set φ : Γ(V, VV) ⟶ Γ(S, ⊤) := (π₁ ≫ ψ).appLE VV ⊤ hψ1 with hφdef
        have hp0 : (p : Γ(V, VV)) = 0 := CharP.cast_eq_zero Γ(V, VV) p
        have hpΓS : (p : Γ(S, ⊤)) = 0 := by
          rw [← map_natCast φ.hom p, hp0]
          simp
        have hdvd : ringChar Γ(S, ⊤) ∣ p := by
          rw [← CharP.cast_eq_zero_iff Γ(S, ⊤) (ringChar Γ(S, ⊤)) p]
          exact hpΓS
        have hring : ringChar Γ(S, ⊤) = p := by
          rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
          · exfalso
            have h10 : ((1 : ℕ) : Γ(S, ⊤)) = 0 := by
              rw [CharP.cast_eq_zero_iff Γ(S, ⊤) (ringChar Γ(S, ⊤)) 1, h1]
            simp at h10
          · exact h1
        haveI : CharP Γ(S, ⊤) p := CharP.congr (ringChar Γ(S, ⊤)) hring
        -- `(x - y) ^ e = x ^ e - y ^ e = 0` in the reduced ring `Γ(S)`.
        have hsub : ∀ m : ℕ, (π₁.appTop f - π₂.appTop f) ^ (p ^ m) =
            (π₁.appTop f) ^ (p ^ m) - (π₂.appTop f) ^ (p ^ m) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            have e1 : p ^ (m + 1) = p ^ m * p := pow_succ p m
            simp only [e1, pow_mul, ih, sub_pow_char]
        have hnil : IsNilpotent (π₁.appTop f - π₂.appTop f) :=
          ⟨e, by rw [hsub n, hpow, sub_self]⟩
        exact sub_eq_zero.mp (IsReduced.eq_zero _ hnil)
      · haveI : IsEmpty S := ⟨fun x => hS ⟨x⟩⟩
        exact Subsingleton.elim _ _
    · -- Characteristic one: `e = 1`, so the power equality is the claim.
      have he1 : e = 1 := by rw [hedef, hp]; simp
      rw [he1, pow_one, pow_one] at hpow
      exact hpow
  -- Descend along the flat surjective map `q`.
  have happTop_comp : ∀ {X Y Z : Scheme.{u}} (u : X ⟶ Y) (w : Y ⟶ Z) (s : Γ(Z, ⊤)),
      (u ≫ w).appTop s = u.appTop (w.appTop s) := by
    intro X Y Z u w s
    rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
    rfl
  have hinj := Stacks.AlgebraicGeometry.Scheme.Hom.appTop_injective_of_flat_of_surjective q
  apply hinj
  show q.appTop (a.appTop f) = q.appTop (b.appTop f)
  rw [← happTop_comp, ← happTop_comp, ← ha, ← hb, happTop_comp, happTop_comp, hchart]

end HodgeAtoms.Stack
