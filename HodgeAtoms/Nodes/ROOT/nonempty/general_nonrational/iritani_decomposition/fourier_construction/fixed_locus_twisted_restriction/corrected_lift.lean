module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_product_unit
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.foundations
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.list_congr

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

variable {k : Type u} [Field k] {r : ℕ}

set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "Eu[" X ", " E ", " n ", " χ "]" =>
  localizedEquivariantChowCap X (characterWeightEulerFactor X E n
    (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding) (-χ)))

/-- The product of the weight Euler caps does not change when characters of rank zero are added to
the list, nor when the list is reordered. -/
theorem bigJFixed_weight_product_support (X : AffineEquivariantDMStack k r)
    (B : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (Quo[X]).X) (ρ : (Fin r →₀ ℤ) → ℕ)
    (hr : ∀ χ x, ∀ t : x.base, ((B χ).pullback x).rank t = ρ χ)
    {supp L : List (Fin r →₀ ℤ)} (hs : supp.Nodup) (hL : L.Nodup) (hsub : supp ⊆ L)
    (h0 : ∀ χ ∉ supp, ρ χ = 0) :
    (L.map fun χ => Eu[X, B χ, ρ χ, χ]).prod = (supp.map fun χ => Eu[X, B χ, ρ χ, χ]).prod := by
  refine List.prod_map_congr_of_eq_on_inter_comm hL hs (fun χ _ h => ?_)
    (fun χ h h' => absurd (hsub h) h') (fun _ _ _ => rfl) (fun a _ b _ => ?_)
  · have hz := h0 χ h
    rw [hz]
    exact localizedEquivariantChowCap_characterWeightEulerFactor_zero X (B χ) _
      (fun x t => (hr χ x t).trans hz)
  · exact commute_localizedEquivariantChowCap_characterWeightEulerFactor X (B a) (B b)
      (hr a) (hr b) _ _ _ _

/-- Suppose that the good members of a family of endomorphisms `P` are all equal and bijective, and
that the good members of `Q` are all equal. Then every additive map `y` has exactly one correction
`z` with `P z = Q y`. -/
theorem bigJFixed_corrected_map {R M A I : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid A] (good : I → Prop) (P Q : I → Module.End R M) (i₀ : I) (h₀ : good i₀)
    (bij : ∀ i, good i → Function.Bijective ⇑(P i)) (hP : ∀ i, good i → P i = P i₀)
    (hQ : ∀ i, good i → Q i = Q i₀) (y : A →+ M) :
    ∃ z : A →+ M, (∀ i, good i → ∀ a, P i (z a) = Q i (y a)) ∧
      ∀ i, good i → ∀ a x, P i x = Q i (y a) → x = z a := by
  let e := LinearEquiv.ofBijective (P i₀) (bij i₀ h₀)
  have hz : ∀ i, good i → ∀ a, P i (e.symm (Q i₀ (y a))) = Q i (y a) := fun i hi a => by
    rw [hP i hi, hQ i hi]
    exact e.apply_symm_apply _
  exact ⟨(e.symm.toLinearMap.comp (Q i₀)).toAddMonoidHom.comp y, hz,
    fun i hi a x hx => (bij i hi).1 (hx.trans (hz i hi a).symm)⟩

/-- Suppose that weight bundles `B₁`, `B₀` of constant ranks are zero outside a finite list `supp`
of nonzero characters, and that the product of the caps of `B₀` over any list of nonzero characters
is bijective. Then every additive map `y` has exactly one correction `z` with `e(B₀) z = e(B₁) y`,
and the equation holds over every larger list of nonzero characters. -/
theorem bigJFixed_corrected_of_unit (X : AffineEquivariantDMStack k r) {Y : StackInGroupoids.{u}}
    (π : StackInGroupoids.Hom (Quo[X]).X Y)
    (B₁ B₀ : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule Y) (c₁ c₀ : (Fin r →₀ ℤ) → ℕ)
    (r₁ : ∀ χ x, ∀ t : x.base, ((B₁ χ).pullback x).rank t = c₁ χ)
    (r₀ : ∀ χ x, ∀ t : x.base, ((B₀ χ).pullback x).rank t = c₀ χ)
    (supp : List (Fin r →₀ ℤ)) (h0 : 0 ∉ supp)
    (h₁ : ∀ χ ∉ supp, c₁ χ = 0) (h₀ : ∀ χ ∉ supp, c₀ χ = 0) {A : Type*} [AddCommMonoid A] :
    let p := fun (L : List (Fin r →₀ ℤ)) (V : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule Y)
        (ρ : (Fin r →₀ ℤ) → ℕ) =>
      (L.map fun χ => Eu[X, stackFiniteLocallyFree_pullback π (V χ), ρ χ, χ]).prod
    (∀ L : List (Fin r →₀ ℤ), 0 ∉ L → Function.Bijective ⇑(p L B₀ c₀)) →
    ∀ y : A →+ LocalizedEquivariantChow X,
    ∃ z : A →+ LocalizedEquivariantChow X,
      (∀ L : List (Fin r →₀ ℤ), L.Nodup → 0 ∉ L → supp ⊆ L →
        ∀ a, p L B₀ c₀ (z a) = p L B₁ c₁ (y a)) ∧
      ∀ L : List (Fin r →₀ ℤ), L.Nodup → 0 ∉ L → supp ⊆ L →
        ∀ a x, p L B₀ c₀ x = p L B₁ c₁ (y a) → x = z a := by
  classical
  intro p bij y
  have eq : ∀ (V : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule Y) (ρ : (Fin r →₀ ℤ) → ℕ),
      (∀ χ x, ∀ t : x.base, ((V χ).pullback x).rank t = ρ χ) → (∀ χ ∉ supp, ρ χ = 0) →
      ∀ L : List (Fin r →₀ ℤ), L.Nodup ∧ 0 ∉ L ∧ supp ⊆ L → p L V ρ = p supp.dedup V ρ :=
    fun V ρ hr hz L hL =>
      bigJFixed_weight_product_support X (fun χ => stackFiniteLocallyFree_pullback π (V χ)) ρ
        (fun χ => stackFiniteLocallyFree_pullback_rank π _ _ (hr χ)) (List.nodup_dedup _) hL.1
        (fun χ h => hL.2.2 (List.mem_dedup.mp h))
        (fun χ h => hz χ fun h' => h (List.mem_dedup.mpr h'))
  obtain ⟨z, hz, huniq⟩ := bigJFixed_corrected_map
    (fun L : List (Fin r →₀ ℤ) => L.Nodup ∧ 0 ∉ L ∧ supp ⊆ L) (fun L => p L B₀ c₀)
    (fun L => p L B₁ c₁) supp.dedup ⟨List.nodup_dedup _, fun h => h0 (List.mem_dedup.mp h),
      fun χ h => List.mem_dedup.mpr h⟩
    (fun L hL => bij L hL.2.1) (eq B₀ c₀ r₀ h₀) (eq B₁ c₁ r₁ h₁) y
  exact ⟨z, fun L h h' h'' => hz L ⟨h, h', h''⟩, fun L h h' h'' => huniq L ⟨h, h', h''⟩⟩

/-- For weight bundles `B₁`, `B₀` of constant ranks on a stack with trivial torus action, zero
outside a finite list of nonzero characters, every additive map `y` has exactly one correction `z`
with `e(B₀) z = e(B₁) y`. The equation holds over every larger list of nonzero characters. -/
theorem bigJFixed_corrected_lift (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (OnBase F)) {desc : _}
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (B₁ B₀ : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
    (c₁ c₀ : (Fin r →₀ ℤ) → ℕ)
    (r₁ : ∀ χ x, ∀ t : x.base, ((B₁ χ).pullback x).rank t = c₁ χ)
    (r₀ : ∀ χ x, ∀ t : x.base, ((B₀ χ).pullback x).rank t = c₀ χ)
    (supp : List (Fin r →₀ ℤ)) (h0 : 0 ∉ supp)
    (h₁ : ∀ χ ∉ supp, c₁ χ = 0) (h₀ : ∀ χ ∉ supp, c₀ χ = 0)
    {A : Type*} [AddCommMonoid A] :
    let X := trivialEquivariantDMStack F hF r
    let π := (trivialActionQuotientProjection Tgrp F desc hd).left
    let p := fun (L : List (Fin r →₀ ℤ))
        (V : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X) (ρ : (Fin r →₀ ℤ) → ℕ) =>
      (L.map fun χ => Eu[X, stackFiniteLocallyFree_pullback π (V χ), ρ χ, χ]).prod
    ∀ y : A →+ LocalizedEquivariantChow X,
    ∃ z : A →+ LocalizedEquivariantChow X,
      (∀ L : List (Fin r →₀ ℤ), L.Nodup → 0 ∉ L → supp ⊆ L →
        ∀ a, p L B₀ c₀ (z a) = p L B₁ c₁ (y a)) ∧
      ∀ L : List (Fin r →₀ ℤ), L.Nodup → 0 ∉ L → supp ⊆ L →
        ∀ a x, p L B₀ c₀ x = p L B₁ c₁ (y a) → x = z a := by
  intro X π p
  exact bigJFixed_corrected_of_unit X (Y := (OnBase F).X) π B₁ B₀ c₁ c₀ r₁ r₀ supp h0 h₁ h₀
    fun L hL => bigJFixed_weight_product_unit F hF hd L hL B₀ c₀ r₀

end HodgeAtoms
