module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Groupoid

/-! # Matching objects over a point with sections of a family

An object `u` of `Uc` with an isomorphism from `P u` to the point `τ` is matched with a pair of an
object `x` of `Uo` and an isomorphism `ψ : q x ≅ m` when some isomorphism `J x ≅ u` makes the
evident square commute. -/

public section

open CategoryTheory

namespace HodgeAtoms.Stack

variable {Uc B M Uo : Type*} [Category Uc] [Category B] [Category M] [Category Uo]
  (P : Uc ⥤ B) (I : M ⥤ B) (J : Uo ⥤ Uc) (q : Uo → M)
  (qm : ∀ x y : Uo, (x ⟶ y) → (q x ⟶ q y)) (θ : ∀ x, P.obj (J.obj x) ≅ I.obj (q x))

/-- An object over a point determines the value of an isomorphism invariant function on the
sections matched with it. -/
@[blueprint "section_matching_unique"]
theorem sectionMatching_unique
    (hθ : ∀ (x y : Uo) (χ : x ⟶ y),
      P.map (J.map χ) ≫ (θ y).hom = (θ x).hom ≫ I.map (qm x y χ))
    (hI : I.Faithful) (hJ : J.Full) {m : M} {τ : B} (ρ : I.obj m ≅ τ) {L : Type*}
    (lam : ∀ x : Uo, (q x ≅ m) → L)
    (lam_hom : ∀ (x x' : Uo) (ψ : q x ≅ m) (ψ' : q x' ≅ m) (χ : x ⟶ x'),
      qm x x' χ ≫ ψ'.hom = ψ.hom → lam x ψ = lam x' ψ')
    {u : Uc} (α : P.obj u ⟶ τ) (x x' : Uo) (φ : J.obj x ≅ u) (φ' : J.obj x' ≅ u)
    (ψ : q x ≅ m) (ψ' : q x' ≅ m)
    (hsq : P.map φ.hom ≫ α = (θ x).hom ≫ I.map ψ.hom ≫ ρ.hom)
    (hsq' : P.map φ'.hom ≫ α = (θ x').hom ≫ I.map ψ'.hom ≫ ρ.hom) :
    lam x ψ = lam x' ψ' := by
  have := hI
  have := hJ
  obtain ⟨χ, hχ⟩ : ∃ χ : x ⟶ x', J.map χ = φ.hom ≫ φ'.inv := ⟨_, J.map_preimage _⟩
  refine lam_hom x x' ψ ψ' χ (I.map_injective ?_)
  rw [← cancel_mono ρ.hom, ← cancel_epi (θ x).hom, I.map_comp, Category.assoc,
    ← reassoc_of% (hθ x x' χ), ← hsq', ← hsq, ← P.map_comp_assoc, hχ, Category.assoc,
    φ'.inv_hom_id, Category.comp_id]

/-- Two objects over one point matched with sections that an injective invariant does not separate
are isomorphic over the point. -/
@[blueprint "section_matching_isomorphic"]
theorem sectionMatching_isomorphic
    (hθ : ∀ (x y : Uo) (χ : x ⟶ y),
      P.map (J.map χ) ≫ (θ y).hom = (θ x).hom ≫ I.map (qm x y χ))
    (hG : IsGroupoid Uc) {m : M} {τ : B} (ρ : I.obj m ≅ τ) {L : Type*}
    (lam : ∀ x : Uo, (q x ≅ m) → L)
    (lam_inj : ∀ (x x' : Uo) (ψ : q x ≅ m) (ψ' : q x' ≅ m),
      lam x ψ = lam x' ψ' → ∃ χ : x ⟶ x', qm x x' χ ≫ ψ'.hom = ψ.hom)
    {u u' : Uc} (α : P.obj u ⟶ τ) (α' : P.obj u' ⟶ τ) (x x' : Uo) (φ : J.obj x ≅ u)
    (φ' : J.obj x' ≅ u') (ψ : q x ≅ m) (ψ' : q x' ≅ m)
    (hsq : P.map φ.hom ≫ α = (θ x).hom ≫ I.map ψ.hom ≫ ρ.hom)
    (hsq' : P.map φ'.hom ≫ α' = (θ x').hom ≫ I.map ψ'.hom ≫ ρ.hom)
    (h : lam x ψ = lam x' ψ') :
    ∃ i : u ≅ u', P.map i.hom ≫ α' = α := by
  have := hG
  obtain ⟨χ, hχ⟩ := lam_inj x x' ψ ψ' h
  refine ⟨φ.symm ≪≫ asIso (J.map χ) ≪≫ φ', ?_⟩
  rw [← cancel_epi (P.map φ.hom), ← P.map_comp_assoc, Iso.trans_hom, Iso.symm_hom,
    φ.hom_inv_id_assoc, Iso.trans_hom, asIso_hom, P.map_comp, Category.assoc, hsq', hsq,
    reassoc_of% (hθ x x' χ), ← I.map_comp_assoc, hχ]

/-- Morphisms between objects coming from sections are determined by their image below. -/
@[blueprint "section_matching_thin"]
theorem sectionMatching_thin
    (hθ : ∀ (x y : Uo) (χ : x ⟶ y),
      P.map (J.map χ) ≫ (θ y).hom = (θ x).hom ≫ I.map (qm x y χ))
    (hI : I.Faithful) (hJ : J.Full)
    (hthin : ∀ (x y : Uo) (χ χ' : x ⟶ y), qm x y χ = qm x y χ' → χ = χ')
    {u u' : Uc} {x x' : Uo} (φ : J.obj x ≅ u) (φ' : J.obj x' ≅ u') (f f' : u ⟶ u')
    (h : P.map f = P.map f') : f = f' := by
  have := hI
  have := hJ
  obtain ⟨χ, hχ⟩ : ∃ χ : x ⟶ x', J.map χ = φ.hom ≫ f ≫ φ'.inv := ⟨_, J.map_preimage _⟩
  obtain ⟨χ', hχ'⟩ : ∃ χ' : x ⟶ x', J.map χ' = φ.hom ≫ f' ≫ φ'.inv := ⟨_, J.map_preimage _⟩
  have hPJ : P.map (J.map χ) = P.map (J.map χ') := by
    rw [hχ, hχ']
    simp only [P.map_comp, h]
  have hχχ : χ = χ' := hthin x x' χ χ' <| I.map_injective <| by
    rw [← cancel_epi (θ x).hom, ← hθ, ← hθ, hPJ]
  subst hχχ
  exact (cancel_mono φ'.inv).1 ((cancel_epi φ.hom).1 (hχ.symm.trans hχ'))

/-- Pasting the squares that express that a matching is compatible with a transition functor
`R`. -/
@[blueprint "section_matching_restrict"]
theorem sectionMatching_restrict {B B' : Type*} [Category B] [Category B'] (R : B ⥤ B')
    {pu pj τ iq im : B} (f : pj ⟶ pu) (α : pu ⟶ τ) (th : pj ⟶ iq) (s : iq ⟶ im)
    (r : im ⟶ τ) (hsq : f ≫ α = th ≫ s ≫ r)
    {pj' pv pu' i' iq' imv im' τ' : B'} (a : pj' ⟶ pv) (b : pv ⟶ pu') (n₁ : pu' ⟶ R.obj pu)
    (n₀ : pv ⟶ R.obj pj) (hn : b ≫ n₁ = n₀ ≫ R.map f) (th' : pj' ⟶ i') (mu : i' ⟶ iq')
    (j : iq' ⟶ R.obj iq) (hκ : a ≫ n₀ ≫ R.map th = th' ≫ mu ≫ j) (ms : iq' ⟶ imv)
    (j' : imv ⟶ R.obj im) (hj : j ≫ R.map s = ms ≫ j') (t : R.obj τ ⟶ τ') (c : imv ⟶ im')
    (r' : im' ⟶ τ') (hr : j' ≫ R.map r ≫ t = c ≫ r') :
    (a ≫ b) ≫ n₁ ≫ R.map α ≫ t = th' ≫ (mu ≫ ms ≫ c) ≫ r' := by
  simp only [Category.assoc]
  rw [reassoc_of% hn, ← R.map_comp_assoc, hsq, R.map_comp_assoc, R.map_comp_assoc,
    reassoc_of% hκ, reassoc_of% hj, hr]

end HodgeAtoms.Stack
