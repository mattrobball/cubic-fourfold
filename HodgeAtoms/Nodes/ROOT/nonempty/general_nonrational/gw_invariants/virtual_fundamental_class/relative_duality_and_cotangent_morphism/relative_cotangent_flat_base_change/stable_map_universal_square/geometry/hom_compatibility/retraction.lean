module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Functor.FullyFaithful

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Let `i` be a full functor with a retraction `b`, up to the natural isomorphism `ι`. Then `b` is
injective on morphisms between objects isomorphic to values of `i`. -/
theorem map_injective_of_retraction {B E : Type*} [Category* B] [Category* E] (i : B ⥤ E) [i.Full]
    (b : E ⥤ B) (ι : ∀ w, b.obj (i.obj w) ⟶ w) [hi : ∀ w, IsIso (ι w)]
    (hι : ∀ {w w'} (g : w ⟶ w'), b.map (i.map g) ≫ ι w' = ι w ≫ g)
    {y y' : E} {w w' : B} (c : i.obj w ≅ y) (c' : i.obj w' ≅ y') (f f' : y ⟶ y')
    (h : b.map f = b.map f') : f = f' := by
  obtain ⟨g, hg⟩ := i.map_surjective (c.hom ≫ f ≫ c'.inv)
  obtain ⟨g', hg'⟩ := i.map_surjective (c.hom ≫ f' ≫ c'.inv)
  have h1 : b.map (i.map g) = b.map (i.map g') := by
    rw [hg, hg']
    simp only [Functor.map_comp, h]
  have h2 : g = g' := by
    rw [← cancel_epi (ι w), ← hι, ← hι, h1]
  subst h2
  have h3 := hg.symm.trans hg'
  rwa [cancel_epi, cancel_mono] at h3

/-- Let `i` be a full functor with a retraction `b`, up to the natural isomorphism `ι`. Then `b` is
surjective on morphisms between objects isomorphic to values of `i`. -/
theorem exists_map_of_retraction {B E : Type*} [Category* B] [Category* E] (i : B ⥤ E)
    (b : E ⥤ B) (ι : ∀ w, b.obj (i.obj w) ⟶ w) [hi : ∀ w, IsIso (ι w)]
    (hι : ∀ {w w'} (g : w ⟶ w'), b.map (i.map g) ≫ ι w' = ι w ≫ g)
    {y y' : E} {w w' : B} (c : i.obj w ≅ y) (c' : i.obj w' ≅ y') (m : b.obj y ⟶ b.obj y') :
    ∃ f : y ⟶ y', b.map f = m := by
  have h := hι (inv (ι w) ≫ b.map c.hom ≫ m ≫ b.map c'.inv ≫ ι w')
  rw [IsIso.hom_inv_id_assoc] at h
  have h1 : b.map (i.map (inv (ι w) ≫ b.map c.hom ≫ m ≫ b.map c'.inv ≫ ι w')) =
      b.map c.hom ≫ m ≫ b.map c'.inv := by
    rw [← cancel_mono (ι w'), h]
    simp only [Category.assoc]
  refine ⟨c.inv ≫ i.map (inv (ι w) ≫ b.map c.hom ≫ m ≫ b.map c'.inv ≫ ι w') ≫ c'.hom, ?_⟩
  rw [b.map_comp, b.map_comp, h1]
  simp only [Category.assoc, ← Functor.map_comp, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    Functor.map_id, Category.id_comp, Category.comp_id]

/-- Cancelling the comparison of a lift: if two comparisons through lifts differ by a morphism of
lifts, then the comparisons before the lifts differ by the corresponding morphism. -/
theorem comparison_comp_map_of_lift {E B K : Type*} [Category* E] [Category* B] [Category* K]
    (p : E ⥤ B) (b : B ⥤ K) {x x' v v' : E} {Q r r' : K} (C : Q ⟶ b.obj (p.obj x))
    (C' : Q ⟶ b.obj (p.obj x')) (e : v ≅ x) (e' : v' ≅ x') (α : v ⟶ v')
    (L : b.obj (p.obj v) ⟶ r) (L' : b.obj (p.obj v') ⟶ r') [hL : Mono L'] (q : r ⟶ r')
    (hq : b.map (p.map α) ≫ L' = L ≫ q)
    (h : (C ≫ b.map (p.map e.inv) ≫ L) ≫ q = C' ≫ b.map (p.map e'.inv) ≫ L') :
    C ≫ b.map (p.map (e.inv ≫ α ≫ e'.hom)) = C' := by
  have h1 : b.map (p.map (e.inv ≫ α ≫ e'.hom)) ≫ b.map (p.map e'.inv) =
      b.map (p.map e.inv) ≫ b.map (p.map α) := by
    rw [← b.map_comp, ← p.map_comp, ← b.map_comp, ← p.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← cancel_mono (b.map (p.map e'.inv) ≫ L'), ← h]
  simp only [Category.assoc, ← hq]
  exact congrArg (C ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L') h1).trans
    (Category.assoc _ _ _)))

/-- Two objects `(q, d, ζ)` and `(q', d', ζ')` over the same `d₀`, whose comparisons with the image
of `d₀` differ by `μ`: then `μ` is compatible with `ζ` and `ζ'`. -/
theorem fibre_square_of_comparison {D B K : Type*} [Category* D] [Category* B] [Category* K]
    (t : D ⥤ B) (b : B ⥤ K) {d₀ d d' : D} (h : d₀ = d) (h' : d₀ = d') {q q' : B}
    (ζ : q ≅ t.obj d) (ζ' : q' ≅ t.obj d') (μ : q ⟶ q') {Q : K} (N : Q ⟶ b.obj (t.obj d₀))
    [hN : Epi N] (binj : ∀ f f' : t.obj d₀ ⟶ q', b.map f = b.map f' → f = f')
    (H : (N ≫ b.map (t.map (eqToHom h)) ≫ b.map ζ.inv) ≫ b.map μ =
      N ≫ b.map (t.map (eqToHom h')) ≫ b.map ζ'.inv) :
    μ ≫ ζ'.hom = ζ.hom ≫ t.map (eqToHom (h.symm.trans h')) := by
  subst h
  subst h'
  simp only [eqToHom_refl, Functor.map_id, Category.id_comp, Category.assoc, cancel_epi,
    ← Functor.map_comp] at H
  have h1 := binj _ _ H
  rw [eqToHom_refl, t.map_id, Category.comp_id, ← ζ.hom_inv_id_assoc μ, h1, Category.assoc,
    ζ'.inv_hom_id, Category.comp_id]

/-- The comparison of the object built from a morphism `f` whose image is the given comparison `m`,
up to the identifications `N` and `L`. -/
theorem comparison_of_constructed_object {D B K E : Type*} [Category* D] [Category* B]
    [Category* K] [Category* E] (t : D ⥤ B) (p : E ⥤ B) (b : B ⥤ K) {d : D} {v : E} {Q r : K}
    (N : Q ⟶ b.obj (t.obj d)) (N' : b.obj (t.obj d) ⟶ Q) (hN : N ≫ N' = 𝟙 _)
    (L : b.obj (p.obj v) ⟶ r) [hL : IsIso L] (m : Q ⟶ r) (f : t.obj d ⟶ p.obj v)
    (hf : b.map f = N' ≫ m ≫ inv L) :
    (N ≫ b.map (t.map (eqToHom rfl)) ≫ b.map f) ≫ b.map (p.map (Iso.refl v).inv) ≫ L = m := by
  simp only [eqToHom_refl, Functor.map_id, Category.id_comp, hf, Iso.refl_inv, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, hN, Category.id_comp]

/-- The comparison of an object with a lift does not change when the object is replaced by an
isomorphic one and the lift is composed with the isomorphism. -/
theorem comparison_congr_iso {D B K E : Type*} [Category* D] [Category* B] [Category* K]
    [Category* E] (t : D ⥤ B) (p : E ⥤ B) (b : B ⥤ K) (hsub : ∀ d d' : D, Subsingleton (d ⟶ d'))
    {d₀ d d' : D} (h : d₀ = d) (h' : d₀ = d') {x x' v : E} (ζ : p.obj x ≅ t.obj d)
    (ζ' : p.obj x' ≅ t.obj d') (l : x ≅ x') (δ : d ⟶ d')
    (w : p.map l.hom ≫ ζ'.hom = ζ.hom ≫ t.map δ) (e : v ≅ x) {Q r : K}
    (N : Q ⟶ b.obj (t.obj d₀)) (L : b.obj (p.obj v) ⟶ r) :
    (N ≫ b.map (t.map (eqToHom h')) ≫ b.map ζ'.inv) ≫ b.map (p.map (e ≪≫ l).inv) ≫ L =
      (N ≫ b.map (t.map (eqToHom h)) ≫ b.map ζ.inv) ≫ b.map (p.map e.inv) ≫ L := by
  have h1 : eqToHom h' = eqToHom h ≫ δ := (hsub _ _).elim _ _
  have h2 : t.map δ ≫ ζ'.inv ≫ p.map l.inv = ζ.inv := by
    rw [← cancel_epi ζ.hom, ζ.hom_inv_id, ← Category.assoc, ← w, Category.assoc,
      ζ'.hom_inv_id_assoc, ← p.map_comp, l.hom_inv_id, p.map_id]
  have h3 : (t.map (eqToHom h') ≫ ζ'.inv) ≫ p.map (e ≪≫ l).inv =
      (t.map (eqToHom h) ≫ ζ.inv) ≫ p.map e.inv := by
    rw [h1, Iso.trans_inv, t.map_comp, p.map_comp]
    conv_rhs => rw [← h2]
    simp only [Category.assoc]
  calc _ = N ≫ b.map ((t.map (eqToHom h') ≫ ζ'.inv) ≫ p.map (e ≪≫ l).inv) ≫ L := by
        simp only [Functor.map_comp, Category.assoc]
    _ = N ≫ b.map ((t.map (eqToHom h) ≫ ζ.inv) ≫ p.map e.inv) ≫ L :=
        congrArg (fun m => N ≫ b.map m ≫ L) h3
    _ = _ := by simp only [Functor.map_comp, Category.assoc]

end HodgeAtoms.Stack
