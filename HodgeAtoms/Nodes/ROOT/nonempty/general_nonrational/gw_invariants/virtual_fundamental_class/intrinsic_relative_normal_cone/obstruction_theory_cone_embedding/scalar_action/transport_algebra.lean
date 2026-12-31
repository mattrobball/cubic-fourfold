module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EqToHom

/-! Composition identities in a plain category used to transport scalar-action comparisons. -/

public section

open CategoryTheory

namespace HodgeAtoms

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C]

/-- A comparison that moves onto a known one inverts itself along the known inverse. -/
theorem transport_comp_inv {O S S₁ : C} (a : O ≅ S) (g : S ⟶ S₁) (G : O ≅ S₁)
    (hg : a.hom ≫ g = G.hom) {u : S₁ ⟶ O} (hu : u = G.inv) : g ≫ u = a.inv := by
  rw [← cancel_epi a.hom, reassoc_of% hg, hu, Iso.hom_inv_id, Iso.hom_inv_id]

/-- The unit condition after transport. -/
theorem transport_unit {W Y T T₁ V Y₁ : C} {k : W ⟶ Y} {a : Y ⟶ T} {g : T ⟶ T₁} {u : T₁ ⟶ V}
    {m : Y ⟶ Y₁} {a₁ : Y₁ ⟶ T₁} (ha : a ≫ g = m ≫ a₁) {n : W ⟶ Y₁} (hk : k ≫ m = n)
    {t : W ⟶ V} (hb : n ≫ a₁ ≫ u = t) : k ≫ a ≫ g ≫ u = t := by
  rw [reassoc_of% ha, reassoc_of% hk, hb]

/-- The zero condition after transport. -/
theorem transport_zero {Y T T₁ V E Y₁ Y₂ W W₁ W₂ W₃ : C} {a : Y ⟶ T} {g : T ⟶ T₁} {u : T₁ ⟶ V}
    {ζ : V ⟶ E} {m : Y ⟶ Y₁} {a₁ : Y₁ ⟶ T₁} (ha : a ≫ g = m ≫ a₁) {k : Y₁ ⟶ W} {z : W ⟶ W₁}
    {p : W₁ ⟶ E} (hb : a₁ ≫ u ≫ ζ = k ≫ z ≫ p) {M : Y ⟶ Y₂} {n : Y₂ ⟶ W₂} {n' : W₂ ⟶ W}
    (hm : m ≫ k = M ≫ n ≫ n') {z₀ : W₂ ⟶ W₃} {c : W₃ ⟶ W₁}
    (hn : n' ≫ z = z₀ ≫ c) : a ≫ (g ≫ u) ≫ ζ = M ≫ (n ≫ z₀) ≫ c ≫ p := by
  simp only [Category.assoc]
  rw [reassoc_of% ha, hb, reassoc_of% hm, reassoc_of% hn]

/-- Cancel an invertible last factor, mapped through a functor. -/
theorem transport_inverse_tail {D : Type*} [Category* D] (F : D ⥤ C) {P Q R : C} {u v : D}
    {x : P ⟶ Q} {y : Q ⟶ F.obj u} {a : P ⟶ R} {b : R ⟶ F.obj v} {f : v ⟶ u} {g : u ⟶ v}
    (h : x ≫ y = a ≫ b ≫ F.map f) (hfg : f ≫ g = 𝟙 v) : a ≫ b = x ≫ y ≫ F.map g := by
  rw [reassoc_of% h, ← F.map_comp, hfg, F.map_id, Category.comp_id]

/-- Projection comparison of a transported product point. -/
theorem transport_proj {O Ss St S₁s S₁t P₁ P₂ : C} (as : O ≅ Ss) (at' : O ≅ St)
    (gs : O ≅ S₁s) (gt : O ≅ S₁t) {b : Ss ⟶ S₁s} {bt : St ⟶ S₁t}
    (hb : as.hom ≫ b = gs.hom) (hbt : at'.hom ≫ bt = gt.hom) {va : S₁s ⟶ P₁} {q₁ : S₁t ⟶ P₁}
    (hva : va = gs.inv ≫ gt.hom ≫ q₁) (p : P₂ ≅ P₁) {q₂ : St ⟶ P₂}
    (hN : bt ≫ q₁ = q₂ ≫ p.hom) : b ≫ va ≫ p.inv = as.inv ≫ at'.hom ≫ q₂ := by
  have h : b = as.inv ≫ gs.hom := by rw [Iso.eq_inv_comp, hb]
  rw [h, hva, ← hbt]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hN, Iso.hom_inv_id, Category.comp_id]

/-- Action comparison of a transported iterated point. -/
theorem transport_act {O O₁ S S₁ T₁ T₂ P₁ P₂ : C} (a : O ≅ S) (G : O₁ ≅ S₁) {m : O ⟶ O₁}
    {g : S ⟶ S₁} (h₁ : a.hom ≫ g = m ≫ G.hom) {a₁ : O₁ ⟶ T₁} {q₁ : T₁ ⟶ P₁}
    {ua : S₁ ⟶ P₁} (hua : ua = G.inv ≫ a₁ ≫ q₁) {a₂ : O ⟶ T₂} {e : T₂ ⟶ T₁}
    (h₂ : a₂ ≫ e = m ≫ a₁) (I : P₂ ≅ P₁) {q₂ : T₂ ⟶ P₂} (hN : e ≫ q₁ = q₂ ≫ I.hom) :
    g ≫ ua ≫ I.inv = a.inv ≫ a₂ ≫ q₂ := by
  have h : g = a.inv ≫ m ≫ G.hom := by rw [Iso.eq_inv_comp, h₁]
  rw [h, hua]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% h₂, reassoc_of% hN, Iso.hom_inv_id, Category.comp_id]

/-- Multiplication cell after transport. -/
theorem transport_cell {W Y T T₁ I₁ I₂ U U₁ P₁ P₂ Y₁ : C} {x : W ⟶ Y} {a : Y ⟶ T}
    {g : T ⟶ T₁} {u : T₁ ⟶ I₁} {i : I₁ ⟶ I₂} {m : W ⟶ Y₁} {n : Y₁ ⟶ U₁} {a₁ : U₁ ⟶ T₁}
    (hiter : x ≫ a ≫ g = m ≫ n ≫ a₁) {a₂ : Y₁ ⟶ P₁} {v : P₁ ⟶ P₂} {cell₁ : P₂ ⟶ I₁}
    (hA : n ≫ a₁ ≫ u = a₂ ≫ v ≫ cell₁) {a₃ : W ⟶ U} {b : U ⟶ P₁}
    (hact : a₃ ≫ b = m ≫ a₂) {Q : C} {p : P₂ ⟶ Q} {cell₂ : Q ⟶ I₂}
    (hN : cell₁ ≫ i = p ≫ cell₂) : x ≫ a ≫ g ≫ u ≫ i = a₃ ≫ (b ≫ v ≫ p) ≫ cell₂ := by
  rw [reassoc_of% hiter, reassoc_of% hA]
  simp only [Category.assoc]
  rw [reassoc_of% hact, hN]

/-- Composing with transports between equal objects only depends on the arrow. -/
theorem comp_eqToHom_of_heq {a a' b b' : C} (h₁ : b = b') (h₂ : a = a') {p : a ⟶ b}
    {q : a' ⟶ b'} (h : HEq p q) : p ≫ eqToHom h₁ = eqToHom h₂ ≫ q := by
  subst h₁ h₂
  simp [eq_of_heq h]

/-- A composite functor on an arrow is the second functor applied to the first. -/
theorem comp_map_eq_map_map {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (G : D ⥤ E) {X Y : C} (f : X ⟶ Y) : (F ⋙ G).map f = G.map (F.map f) := rfl

/-- A functor applied to a transport followed by an arrow is the transport followed by the
functor applied to the arrow. -/
theorem map_eqToHom_comp {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {A B : C}
    (p : A = B) {X : C} (f : B ⟶ X) :
    F.map (eqToHom p ≫ f) = eqToHom (congrArg F.obj p) ≫ F.map f := by
  rw [F.map_comp, eqToHom_map]

/-- A functor applied to an arrow followed by a transport is the functor applied to the arrow
followed by the transport. -/
theorem map_comp_eqToHom {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {A B : C}
    (p : A = B) {X : C} (f : X ⟶ A) :
    F.map (f ≫ eqToHom p) = F.map f ≫ eqToHom (congrArg F.obj p) := by
  rw [F.map_comp, eqToHom_map]

/-- A functor applied to two transports and an arrow between them. -/
theorem map_eqToHom_comp_eqToHom {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B A' X : C} (p : A = B) (f : B ⟶ A') (q : X = A') :
    F.map (eqToHom p ≫ f ≫ eqToHom q.symm) =
      eqToHom (congrArg F.obj p) ≫ F.map f ≫ eqToHom (congrArg F.obj q.symm) := by
  rw [map_eqToHom_comp, F.map_comp, eqToHom_map]

/-- A heterogeneous equality of arrows conjugates through transports of their endpoints, in
the direction where the transported arrow sits on the left. -/
theorem eqToHom_square_proj {W X Y Z P₁ P₂ : C} {f : W ⟶ X} {g : Y ⟶ Z}
    (h : HEq f g) (p₁ : P₁ = X) (p₂ : P₂ = W) (q₁ : Z = P₁) (q₂ : Y = P₂) :
    eqToHom q₂ ≫ (eqToHom p₂ ≫ f ≫ eqToHom p₁.symm) = g ≫ eqToHom q₁ := by
  have hW : W = Y := (q₂.trans p₂).symm
  have hX : X = Z := p₁.symm.trans q₁.symm
  have h1 := (conj_eqToHom_iff_heq f g hW hX).2 h
  have step : eqToHom q₂ ≫ (eqToHom p₂ ≫ f ≫ eqToHom p₁.symm) =
      eqToHom hW.symm ≫ f ≫ eqToHom p₁.symm := by
    rw [eqToHom_trans_assoc]
  rw [step, h1]
  simp only [Category.assoc]
  rw [eqToHom_trans_assoc]
  rw [show hW.symm.trans hW = rfl from Subsingleton.elim _ _]
  simp only [eqToHom_refl, Category.id_comp]
  rw [eqToHom_trans]

/-- A heterogeneous equality of arrows conjugates through transports of their endpoints, with
both the source and target arrows glued to further maps. -/
theorem eqToHom_square_cell {A₁ A₂ I₁ I₂ W X W' X' : C} {f : W ⟶ X} {f' : W' ⟶ X'}
    {θ₁ : X ⟶ X'} {θ₂ : W ⟶ W'} {c₁ : A₁ ⟶ I₁} {c₂ : A₂ ⟶ I₂}
    (p₁ : A₁ = X) (p₂ : A₂ = W) (i₁ : I₁ = X') (i₂ : I₂ = W')
    (hc₁ : HEq c₁ θ₁) (hc₂ : HEq c₂ θ₂) (hnat : f ≫ θ₁ = θ₂ ≫ f') :
    eqToHom p₂ ≫ f ≫ eqToHom p₁.symm ≫ c₁ = c₂ ≫ (eqToHom i₂ ≫ f' ≫ eqToHom i₁.symm) := by
  have h1 := (conj_eqToHom_iff_heq c₁ θ₁ p₁ i₁).2 hc₁
  have h2 := (conj_eqToHom_iff_heq c₂ θ₂ p₂ i₂).2 hc₂
  rw [h1, h2]
  simp only [Category.assoc]
  rw [eqToHom_trans_assoc]
  rw [eqToHom_trans_assoc]
  rw [show p₁.symm.trans p₁ = rfl from Subsingleton.elim _ _]
  rw [show i₂.symm.trans i₂ = rfl from Subsingleton.elim _ _]
  simp only [eqToHom_refl, Category.id_comp]
  rw [← Category.assoc f θ₁ (eqToHom i₁.symm), hnat]
  rw [Category.assoc]

/-- Two constructions on points of a category, compared by an isomorphism `θ`, give
isomorphic product and iterated points at isomorphic inputs, compatibly with the projections
and with the comparison cells. -/
theorem exists_transported_multiplication_data {K D B : Type*} [Category* K] [Category* D]
    [Category* B] (S A : D ⥤ B) (M T : K ⥤ D) (θ : M ⋙ A ≅ T ⋙ A) {k₁ k₂ : K} (t : k₂ ≅ k₁)
    {d₁ d₂ : D} (e : d₂ ⟶ d₁) {P₁ P₂ I₁ I₂ : D} (p₁ : P₁ = M.obj k₁) (p₂ : P₂ = M.obj k₂)
    (i₁ : I₁ = T.obj k₁) (i₂ : I₂ = T.obj k₂) (q₁ : S.obj d₁ = S.obj P₁) (q₂ : S.obj d₂ = S.obj P₂)
    (r₁ : A.obj d₁ = S.obj I₁) (r₂ : A.obj d₂ = S.obj I₂)
    (h₁ : HEq (S.map (M.map t.hom)) (S.map e)) (h₂ : HEq (S.map (T.map t.hom)) (A.map e))
    (c₁ : A.obj P₁ ⟶ A.obj I₁) (c₂ : A.obj P₂ ⟶ A.obj I₂) (hc₁ : HEq c₁ (θ.hom.app k₁))
    (hc₂ : HEq c₂ (θ.hom.app k₂)) :
    ∃ (P : P₂ ≅ P₁) (I : I₂ ≅ I₁),
      S.map e ≫ eqToHom q₁ = eqToHom q₂ ≫ S.map P.hom ∧
        A.map e ≫ eqToHom r₁ = eqToHom r₂ ≫ S.map I.hom ∧
        A.map P.hom ≫ c₁ = c₂ ≫ A.map I.hom := by
  subst p₁ p₂ i₁ i₂
  obtain rfl := eq_of_heq hc₁
  obtain rfl := eq_of_heq hc₂
  exact ⟨M.mapIso t, T.mapIso t, comp_eqToHom_of_heq q₁ q₂ h₁.symm,
    comp_eqToHom_of_heq r₁ r₂ h₂.symm, θ.hom.naturality t.hom⟩

end HodgeAtoms
