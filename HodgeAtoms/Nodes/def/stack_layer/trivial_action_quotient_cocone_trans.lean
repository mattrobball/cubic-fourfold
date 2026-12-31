module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.twisted_quotient_trans
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_translation_laws
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_marked
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram
import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift.map_eq.api

/-! # Twisted quotient transformation from marked unit data

Given a stack `Z` over `Over S` whose total category `Z.CoGrothendieck` is equivalent over `Over S`
to `StackActionQuotientTotal G A` for the trivial `G`-action `A` on `F`, a unit map `j : F ⟶ Z`,
strict lifting data `N` on trivial `G`-torsors, and a vertical natural isomorphism
`θ : CoGrothendieck.map j ⋙ E.functor ≅ N.functor`, we transport the translation arrows on trivial
torsors to vertical endomorphisms `markedTranslationOnZ` in `Z.CoGrothendieck` and assemble the
twisted strong transformation `markedQuotientTrans : A.action ⟶ p₀.comp Z`. -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

section AbstractTransport

private theorem proj_inv_eqToHom {E B : Type*} [Category* E] [Category* B]
    (q : E ⥤ B) {a b : E} (i : a ≅ b) {h : q.obj a = q.obj b}
    (hi : q.map i.hom = eqToHom h) : q.map i.inv = eqToHom h.symm := by
  have hc : q.map i.hom ≫ q.map i.inv = 𝟙 (q.obj a) := by
    rw [← q.map_comp, i.hom_inv_id, q.map_id]
  rw [hi] at hc
  exact (cancel_epi (eqToHom h)).1 (hc.trans (by simp))

/-- Conjugate an endomorphism `t : c ⟶ c` along an equality `e : b = c`. -/
def eqConj {E : Type*} [Category* E] {b c : E} (e : b = c) (t : c ⟶ c) : b ⟶ b :=
  eqToHom e ≫ t ≫ eqToHom e.symm

private theorem eqConj_proj_id {E B : Type*} [Category* E] [Category* B]
    (q : E ⥤ B) {b c : E} (e : b = c) (t : c ⟶ c) (ht : q.map t = 𝟙 (q.obj c)) :
    q.map (eqConj e t) = 𝟙 (q.obj b) := by
  subst e
  simp [eqConj, ht]

private theorem eqConj_id {E : Type*} [Category* E] {b c : E} (e : b = c) {t t₀ : c ⟶ c}
    (ht₀ : t = t₀) (ht : t₀ = 𝟙 c) : eqConj e t = 𝟙 b := by
  subst e ht₀ ht
  simp [eqConj]

private theorem eqConj_mul {E : Type*} [Category* E] {b c : E} (e : b = c)
    {t₁ t₂ t₃ t₃' : c ⟶ c} (ht₃ : t₃ = t₃') (ht : t₁ ≫ t₂ = t₃') :
    eqConj e t₁ ≫ eqConj e t₂ = eqConj e t₃ := by
  subst e ht₃ ht
  simp [eqConj]

private theorem eqConj_nat_of_heq {E : Type*} [Category* E] {b c b' c' : E}
    (e : b = c) (e' : b' = c') (n : b ⟶ b') (α : c ⟶ c') (hn : HEq n α)
    {t t₀ : c ⟶ c} {t' : c' ⟶ c'} (ht₀ : t = t₀) (ht : t₀ ≫ α = α ≫ t') :
    eqConj e t ≫ n = n ≫ eqConj e' t' := by
  subst e e' ht₀
  obtain rfl := eq_of_heq hn
  simp [eqConj, ht]

/-- Transport an endomorphism `t : b ⟶ b` back along an isomorphism `e : Φ.obj a ≅ b` and a
fully faithful functor `Φ : D ⥤ E`. -/
def isoPreimage {D E : Type*} [Category* D] [Category* E]
    (Φ : D ⥤ E) (hΦ : Φ.FullyFaithful) {a : D} {b : E}
    (e : Φ.obj a ≅ b) (t : b ⟶ b) : a ⟶ a :=
  hΦ.preimage (e.hom ≫ t ≫ e.inv)

private theorem isoPreimage_map {D E : Type*} [Category* D] [Category* E]
    (Φ : D ⥤ E) (hΦ : Φ.FullyFaithful) {a : D} {b : E}
    (e : Φ.obj a ≅ b) (t : b ⟶ b) :
    Φ.map (isoPreimage Φ hΦ e t) = e.hom ≫ t ≫ e.inv :=
  hΦ.map_preimage _

private theorem isoPreimage_proj_id {D E B : Type*} [Category* D] [Category* E] [Category* B]
    (Φ : D ⥤ E) (hΦ : Φ.FullyFaithful) (q : E ⥤ B) (p : D ⥤ B) (hqp : Φ ⋙ q = p)
    {a : D} {b : E} (e : Φ.obj a ≅ b) {he_obj : q.obj (Φ.obj a) = q.obj b}
    (he : q.map e.hom = eqToHom he_obj) (t : b ⟶ b) (ht : q.map t = 𝟙 (q.obj b)) :
    p.map (isoPreimage Φ hΦ e t) = 𝟙 (p.obj a) := by
  subst hqp
  have he' : q.map e.inv = eqToHom he_obj.symm := proj_inv_eqToHom q e he
  change q.map (Φ.map (isoPreimage Φ hΦ e t)) = 𝟙 _
  rw [isoPreimage_map, q.map_comp, q.map_comp, ht, Category.id_comp, he, he',
    eqToHom_trans, eqToHom_refl]

private theorem isoPreimage_id {D E : Type*} [Category* D] [Category* E]
    (Φ : D ⥤ E) (hΦ : Φ.FullyFaithful) {a : D} {b : E}
    (e : Φ.obj a ≅ b) {t : b ⟶ b} (ht : t = 𝟙 b) :
    isoPreimage Φ hΦ e t = 𝟙 a := by
  apply hΦ.map_injective
  rw [isoPreimage_map, ht, Category.id_comp, e.hom_inv_id, Φ.map_id]

private theorem isoPreimage_mul {D E : Type*} [Category* D] [Category* E]
    (Φ : D ⥤ E) (hΦ : Φ.FullyFaithful) {a : D} {b : E}
    (e : Φ.obj a ≅ b) {t₁ t₂ t₃ : b ⟶ b} (ht : t₁ ≫ t₂ = t₃) :
    isoPreimage Φ hΦ e t₁ ≫ isoPreimage Φ hΦ e t₂ = isoPreimage Φ hΦ e t₃ := by
  apply hΦ.map_injective
  rw [Φ.map_comp, isoPreimage_map, isoPreimage_map, isoPreimage_map]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% ht]

private theorem isoPreimage_nat {D E : Type*} [Category* D] [Category* E]
    (Φ : D ⥤ E) (hΦ : Φ.FullyFaithful) {a a' : D} {b b' : E}
    (e : Φ.obj a ≅ b) (e' : Φ.obj a' ≅ b')
    (m : a ⟶ a') (n : b ⟶ b') (t : b ⟶ b) (t' : b' ⟶ b')
    (hmn : Φ.map m ≫ e'.hom = e.hom ≫ n) (ht : t ≫ n = n ≫ t') :
    isoPreimage Φ hΦ e t ≫ m = m ≫ isoPreimage Φ hΦ e' t' := by
  apply hΦ.map_injective
  rw [Φ.map_comp, Φ.map_comp, isoPreimage_map, isoPreimage_map]
  have h1 : Φ.map m = e.hom ≫ n ≫ e'.inv := by
    rw [← Category.assoc, ← hmn, Category.assoc, e'.hom_inv_id, Category.comp_id]
  rw [h1]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% ht]

private theorem isoPreimage_twisted_comp {D E : Type*} [Category* D] [Category* E]
    (Φ : D ⥤ E) (hΦ : Φ.FullyFaithful) {a₁ a₂ d : D} {b₁ b₂ c₁ c₂ : E}
    (θ₁ : Φ.obj a₁ ≅ b₁) (θ₂ : Φ.obj a₂ ≅ b₂)
    (e₁ : b₁ = c₁) (e₂ : b₂ = c₂)
    (m : a₂ ⟶ a₁) (n : b₂ ⟶ b₁) (α_m : c₂ ⟶ c₁)
    (hmn : Φ.map m ≫ θ₁.hom = θ₂.hom ≫ n) (hn : HEq n α_m)
    (t₂ : c₂ ⟶ c₂) (α₁ : c₁ ⟶ Φ.obj d) (α₂ : c₂ ⟶ Φ.obj d)
    (hcomp : t₂ ≫ α_m ≫ α₁ = α₂) :
    isoPreimage Φ hΦ θ₂ (eqConj e₂ t₂) ≫ m ≫
        hΦ.preimage (θ₁.hom ≫ eqToHom e₁ ≫ α₁) =
      hΦ.preimage (θ₂.hom ≫ eqToHom e₂ ≫ α₂) := by
  subst e₁ e₂
  obtain rfl := eq_of_heq hn
  apply hΦ.map_injective
  rw [Φ.map_comp, Φ.map_comp, isoPreimage_map, hΦ.map_preimage, hΦ.map_preimage]
  have hm : Φ.map m ≫ θ₁.hom = θ₂.hom ≫ n := hmn
  simp only [eqConj, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [← Category.assoc (Φ.map m), hm, Category.assoc, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, hcomp]

private theorem preimage_map_comp_right {D E : Type*} [Category* D] [Category* E]
    (Φ : D ⥤ E) (hΦ : Φ.FullyFaithful) {a₁ a₂ d d' : D} {b₁ b₂ c₁ c₂ : E}
    (θ₁ : Φ.obj a₁ ≅ b₁) (θ₂ : Φ.obj a₂ ≅ b₂)
    (e₁ : b₁ = c₁) (e₂ : b₂ = c₂)
    (m : a₂ ⟶ a₁) (n : b₂ ⟶ b₁) (α_m : c₂ ⟶ c₁)
    (hmn : Φ.map m ≫ θ₁.hom = θ₂.hom ≫ n) (hn : HEq n α_m)
    (u : d ⟶ d') (α₁ : c₁ ⟶ Φ.obj d) (α₂ : c₂ ⟶ Φ.obj d')
    (hcomp : α_m ≫ α₁ ≫ Φ.map u = α₂) :
    m ≫ hΦ.preimage (θ₁.hom ≫ eqToHom e₁ ≫ α₁) ≫ u =
      hΦ.preimage (θ₂.hom ≫ eqToHom e₂ ≫ α₂) := by
  subst e₁ e₂
  obtain rfl := eq_of_heq hn
  apply hΦ.map_injective
  rw [Φ.map_comp, Φ.map_comp, hΦ.map_preimage, hΦ.map_preimage]
  simp only [eqToHom_refl, Category.id_comp, ← Category.assoc]
  rw [hmn, Category.assoc, Category.assoc, hcomp]

private theorem preimage_proj {D E B : Type*} [Category* D] [Category* E] [Category* B]
    (Φ : D ⥤ E) (hΦ : Φ.FullyFaithful) (q : E ⥤ B) (p : D ⥤ B) (hqp : Φ ⋙ q = p)
    {a d : D} {b c : E} (θ : Φ.obj a ≅ b) (e : b = c)
    {hθ_obj : q.obj (Φ.obj a) = q.obj b} (hθ : q.map θ.hom = eqToHom hθ_obj)
    (α : c ⟶ Φ.obj d) (hc : q.obj c = p.obj a) :
    p.map (hΦ.preimage (θ.hom ≫ eqToHom e ≫ α)) =
      eqToHom hc.symm ≫ q.map α ≫ eqToHom (Functor.congr_obj hqp d) := by
  subst hqp e
  change q.map (Φ.map (hΦ.preimage (θ.hom ≫ eqToHom rfl ≫ α))) = _
  rw [hΦ.map_preimage, eqToHom_refl, Category.id_comp, q.map_comp, hθ, eqToHom_refl,
    Category.comp_id]

/-- Transport conjugated endomorphisms `arr` on objects `c U x = M.obj ⟨U, x⟩` back to
`Z.CoGrothendieck` along an equivalence `E : Z.CoGrothendieck ≌ T` and isomorphism `θ`. -/
def transportConj {S : Scheme.{u}} {G : Grp (Over S)}
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {T : Type*} [Category* T]
    (E : Z.CoGrothendieck ≌ T) (j : F ⟶ Z) (M : F.CoGrothendieck ⥤ T)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ M)
    (B : Over S → Over S) (hb : ∀ U, B U = U)
    (c : ∀ (U : Over S), F.obj ⟨op U⟩ → T)
    (e : ∀ (U : Over S) (x : F.obj ⟨op U⟩), M.obj ⟨U, x⟩ = c U x)
    (arr : ∀ (U : Over S) (x : F.obj ⟨op U⟩), (B U ⟶ G.X) → (c U x ⟶ c U x))
    (U : Over S) (g : (yonedaGrp.obj G).obj (op U)) (x : F.obj ⟨op U⟩) :
    (⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) ⟶
      ⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ :=
  isoPreimage E.functor E.fullyFaithfulFunctor (θ.app ⟨U, x⟩)
    (eqConj (e U x) (arr U x (eqToHom (hb U) ≫ g)))

/-- Preimage in `Z.CoGrothendieck` of an arrow `α : c₀ ⟶ E.functor.obj d` via `θ` and `e`. -/
def preimageMark {S : Scheme.{u}}
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {T : Type*} [Category* T]
    (E : Z.CoGrothendieck ≌ T) (j : F ⟶ Z) (M : F.CoGrothendieck ⥤ T)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ M)
    {V : Over S} {x : F.obj ⟨op V⟩} {c₀ : T} (e : M.obj ⟨V, x⟩ = c₀)
    {d : Z.CoGrothendieck} (α : c₀ ⟶ E.functor.obj d) :
    (⟨V, (j.app ⟨op V⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) ⟶ d :=
  E.fullyFaithfulFunctor.preimage ((θ.app ⟨V, x⟩).hom ≫ eqToHom e ≫ α)

/-- Base map of `preimageMark`. -/
theorem preimageMark_base {S : Scheme.{u}}
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {T : Type*} [Category* T]
    (E : Z.CoGrothendieck ≌ T) (j : F ⟶ Z) (M : F.CoGrothendieck ⥤ T)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ M)
    (q : T ⥤ Over S) (hE : E.functor ⋙ q = Pseudofunctor.CoGrothendieck.forget Z)
    (hθ : ∀ z, ∃ h, q.map (θ.hom.app z) = eqToHom h)
    {V : Over S} {x : F.obj ⟨op V⟩} {c₀ : T} (e : M.obj ⟨V, x⟩ = c₀)
    {d : Z.CoGrothendieck} (α : c₀ ⟶ E.functor.obj d) (hc : q.obj c₀ = V) :
    (preimageMark E j M θ e α).base =
      eqToHom hc.symm ≫ q.map α ≫ eqToHom (Functor.congr_obj hE d) := by
  obtain ⟨_, hθ_eq⟩ := hθ ⟨V, x⟩
  exact preimage_proj E.functor E.fullyFaithfulFunctor q
    (Pseudofunctor.CoGrothendieck.forget Z) hE (θ.app ⟨V, x⟩) e hθ_eq α hc

private theorem transportConj_base {S : Scheme.{u}} {G : Grp (Over S)}
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {T : Type*} [Category* T]
    (E : Z.CoGrothendieck ≌ T) (j : F ⟶ Z) (M : F.CoGrothendieck ⥤ T)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ M)
    (B : Over S → Over S) (hb : ∀ U, B U = U)
    (c : ∀ (U : Over S), F.obj ⟨op U⟩ → T)
    (e : ∀ (U : Over S) (x : F.obj ⟨op U⟩), M.obj ⟨U, x⟩ = c U x)
    (arr : ∀ (U : Over S) (x : F.obj ⟨op U⟩), (B U ⟶ G.X) → (c U x ⟶ c U x))
    (q : T ⥤ Over S) (hE : E.functor ⋙ q = Pseudofunctor.CoGrothendieck.forget Z)
    (hθ : ∀ z, ∃ h, q.map (θ.hom.app z) = eqToHom h)
    (U : Over S) (g : (yonedaGrp.obj G).obj (op U)) (x : F.obj ⟨op U⟩)
    {c₀ : T} (hc : c U x = c₀)
    (t : c₀ ⟶ c₀) (ht : HEq (arr U x (eqToHom (hb U) ≫ g)) t)
    (hproj : q.map t = 𝟙 (q.obj c₀)) :
    (transportConj E j M θ B hb c e arr U g x).base = 𝟙 U := by
  subst hc
  obtain rfl := eq_of_heq ht
  obtain ⟨_, hθ_eq⟩ := hθ ⟨U, x⟩
  exact isoPreimage_proj_id E.functor E.fullyFaithfulFunctor q
    (Pseudofunctor.CoGrothendieck.forget Z) hE (θ.app ⟨U, x⟩) hθ_eq _
    (eqConj_proj_id q (e U x) _ hproj)

private theorem transportConj_one {S : Scheme.{u}} {G : Grp (Over S)}
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {T : Type*} [Category* T]
    (E : Z.CoGrothendieck ≌ T) (j : F ⟶ Z) (M : F.CoGrothendieck ⥤ T)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ M)
    (B : Over S → Over S) (hb : ∀ U, B U = U)
    (c : ∀ (U : Over S), F.obj ⟨op U⟩ → T)
    (e : ∀ (U : Over S) (x : F.obj ⟨op U⟩), M.obj ⟨U, x⟩ = c U x)
    (arr : ∀ (U : Over S) (x : F.obj ⟨op U⟩), (B U ⟶ G.X) → (c U x ⟶ c U x))
    (U : Over S) (x : F.obj ⟨op U⟩)
    {c₀ : T} (hc : c U x = c₀)
    (t : c₀ ⟶ c₀) (ht : HEq (arr U x (1 : B U ⟶ G.X)) t) (hone : t = 𝟙 c₀) :
    transportConj E j M θ B hb c e arr U 1 x =
      𝟙 (⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) := by
  subst hc
  obtain rfl := eq_of_heq ht
  exact isoPreimage_id E.functor E.fullyFaithfulFunctor (θ.app ⟨U, x⟩)
    (eqConj_id (e U x) (congrArg (arr U x) (by
      have h : ∀ {X Y : Over S} (p : X = Y), eqToHom p ≫ (1 : Y ⟶ G.X) = (1 : X ⟶ G.X) := by
        rintro X _ rfl; simp
      exact h (hb U))) hone)

private theorem transportConj_mul {S : Scheme.{u}} {G : Grp (Over S)}
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {T : Type*} [Category* T]
    (E : Z.CoGrothendieck ≌ T) (j : F ⟶ Z) (M : F.CoGrothendieck ⥤ T)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ M)
    (B : Over S → Over S) (hb : ∀ U, B U = U)
    (c : ∀ (U : Over S), F.obj ⟨op U⟩ → T)
    (e : ∀ (U : Over S) (x : F.obj ⟨op U⟩), M.obj ⟨U, x⟩ = c U x)
    (arr : ∀ (U : Over S) (x : F.obj ⟨op U⟩), (B U ⟶ G.X) → (c U x ⟶ c U x))
    (U : Over S) (g h : (yonedaGrp.obj G).obj (op U)) (x : F.obj ⟨op U⟩)
    {m₁ m₂ m₃ : (⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) ⟶
      ⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩}
    (hm₁ : m₁ = transportConj E j M θ B hb c e arr U g x)
    (hm₂ : m₂ = transportConj E j M θ B hb c e arr U h x)
    (hm₃ : m₃ = transportConj E j M θ B hb c e arr U (g * h) x)
    {c₀ : T} (hc : c U x = c₀)
    (t₁ t₂ t₃ : c₀ ⟶ c₀)
    (ht₁ : HEq (arr U x (eqToHom (hb U) ≫ g)) t₁)
    (ht₂ : HEq (arr U x (eqToHom (hb U) ≫ h)) t₂)
    (ht₃ : HEq (arr U x ((eqToHom (hb U) ≫ g) * (eqToHom (hb U) ≫ h))) t₃)
    (hmul : t₁ ≫ t₂ = t₃) :
    m₁ ≫ m₂ = m₃ := by
  subst hm₁ hm₂ hm₃ hc
  obtain rfl := eq_of_heq ht₁
  obtain rfl := eq_of_heq ht₂
  obtain rfl := eq_of_heq ht₃
  exact isoPreimage_mul E.functor E.fullyFaithfulFunctor (θ.app ⟨U, x⟩)
    (eqConj_mul (e U x) (congrArg (arr U x) (by
      have hm : ∀ {X Y : Over S} (p : X = Y) (a b : Y ⟶ G.X),
          eqToHom p ≫ (a * b) = (eqToHom p ≫ a) * (eqToHom p ≫ b) := by
        rintro X _ rfl a b; simp
      exact hm (hb U) g h)) hmul)

private theorem transportConj_nat {S : Scheme.{u}} {G : Grp (Over S)}
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {T : Type*} [Category* T]
    (E : Z.CoGrothendieck ≌ T) (j : F ⟶ Z) (M : F.CoGrothendieck ⥤ T)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ M)
    (B : Over S → Over S) (hb : ∀ U, B U = U)
    (c : ∀ (U : Over S), F.obj ⟨op U⟩ → T)
    (e : ∀ (U : Over S) (x : F.obj ⟨op U⟩), M.obj ⟨U, x⟩ = c U x)
    (arr : ∀ (U : Over S) (x : F.obj ⟨op U⟩), (B U ⟶ G.X) → (c U x ⟶ c U x))
    {U U' : Over S} {x : F.obj ⟨op U⟩} {x' : F.obj ⟨op U'⟩}
    (f : (⟨U, x⟩ : F.CoGrothendieck) ⟶ ⟨U', x'⟩)
    (g' : (yonedaGrp.obj G).obj (op U'))
    {m₁ : (⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) ⟶
      ⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩}
    {m₂ : (⟨U', (j.app ⟨op U'⟩).toFunctor.obj x'⟩ : Z.CoGrothendieck) ⟶
      ⟨U', (j.app ⟨op U'⟩).toFunctor.obj x'⟩}
    (hm₁ : m₁ = transportConj E j M θ B hb c e arr U (((yonedaGrp.obj G).map f.base.op).hom g') x)
    (hm₂ : m₂ = transportConj E j M θ B hb c e arr U' g' x')
    {c₁ c₂ : T} (hc₁ : c U x = c₁) (hc₂ : c U' x' = c₂)
    (α : c₁ ⟶ c₂) (hα : HEq (M.map f) α)
    (g₀ : B U ⟶ G.X) (hg₀ : eqToHom (hb U) ≫ ((yonedaGrp.obj G).map f.base.op).hom g' = g₀)
    (t₁ : c₁ ⟶ c₁) (t₂ : c₂ ⟶ c₂)
    (ht₁ : HEq (arr U x g₀) t₁) (ht₂ : HEq (arr U' x' (eqToHom (hb U') ≫ g')) t₂)
    (hnat : t₁ ≫ α = α ≫ t₂) :
    m₁ ≫ (Pseudofunctor.CoGrothendieck.map j).map f =
      (Pseudofunctor.CoGrothendieck.map j).map f ≫ m₂ := by
  subst hm₁ hm₂ hc₁ hc₂
  obtain rfl := eq_of_heq ht₁
  obtain rfl := eq_of_heq ht₂
  exact isoPreimage_nat E.functor E.fullyFaithfulFunctor (θ.app ⟨U, x⟩) (θ.app ⟨U', x'⟩)
    ((Pseudofunctor.CoGrothendieck.map j).map f) (M.map f) _ _
    (θ.hom.naturality f)
    (eqConj_nat_of_heq (e U x) (e U' x') (M.map f) α hα (congrArg (arr U x) hg₀) hnat)

/-- Twisted composition of `transportConj`, `(CoGrothendieck.map j).map f`, and `preimageMark`
in an abstract category `T`. -/
theorem transportConj_twisted_comp {S : Scheme.{u}} {G : Grp (Over S)}
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {T : Type*} [Category* T]
    (E : Z.CoGrothendieck ≌ T) (j : F ⟶ Z) (M : F.CoGrothendieck ⥤ T)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ M)
    (B : Over S → Over S) (hb : ∀ U, B U = U)
    (c : ∀ (U : Over S), F.obj ⟨op U⟩ → T)
    (e : ∀ (U : Over S) (x : F.obj ⟨op U⟩), M.obj ⟨U, x⟩ = c U x)
    (arr : ∀ (U : Over S) (x : F.obj ⟨op U⟩), (B U ⟶ G.X) → (c U x ⟶ c U x))
    {V₁ V₂ : Over S} {x₁ : F.obj ⟨op V₁⟩} {x₂ : F.obj ⟨op V₂⟩} {d : Z.CoGrothendieck}
    {c₁ c₂ : T} (hc₁ : c V₁ x₁ = c₁) (hc₂ : c V₂ x₂ = c₂)
    (e₁ : M.obj ⟨V₁, x₁⟩ = c₁) (e₂ : M.obj ⟨V₂, x₂⟩ = c₂)
    (f : (⟨V₂, x₂⟩ : F.CoGrothendieck) ⟶ ⟨V₁, x₁⟩)
    (α_f : c₂ ⟶ c₁) (hf : HEq (M.map f) α_f)
    (g : (yonedaGrp.obj G).obj (op V₂))
    (t₂ : c₂ ⟶ c₂) (ht₂ : HEq (arr V₂ x₂ (eqToHom (hb V₂) ≫ g)) t₂)
    (α₁ : c₁ ⟶ E.functor.obj d) (α₂ : c₂ ⟶ E.functor.obj d)
    {m : (⟨V₂, (j.app ⟨op V₂⟩).toFunctor.obj x₂⟩ : Z.CoGrothendieck) ⟶
      ⟨V₂, (j.app ⟨op V₂⟩).toFunctor.obj x₂⟩}
    {p₁ : (⟨V₁, (j.app ⟨op V₁⟩).toFunctor.obj x₁⟩ : Z.CoGrothendieck) ⟶ d}
    {p₂ : (⟨V₂, (j.app ⟨op V₂⟩).toFunctor.obj x₂⟩ : Z.CoGrothendieck) ⟶ d}
    (hm : m = transportConj E j M θ B hb c e arr V₂ g x₂)
    (hp₁ : p₁ = preimageMark E j M θ e₁ α₁)
    (hp₂ : p₂ = preimageMark E j M θ e₂ α₂)
    (hcomp : t₂ ≫ α_f ≫ α₁ = α₂) :
    m ≫ (Pseudofunctor.CoGrothendieck.map j).map f ≫ p₁ = p₂ := by
  subst hm hp₁ hp₂ hc₁ hc₂
  obtain rfl := eq_of_heq ht₂
  exact isoPreimage_twisted_comp E.functor E.fullyFaithfulFunctor
    (θ.app ⟨V₁, x₁⟩) (θ.app ⟨V₂, x₂⟩) (e V₁ x₁) (e V₂ x₂)
    ((Pseudofunctor.CoGrothendieck.map j).map f) (M.map f) α_f
    (θ.hom.naturality f) hf _ α₁ α₂ hcomp

/-- Right-composition of `(CoGrothendieck.map j).map f`, `preimageMark`, and `u : d ⟶ d'`
in an abstract category `T`. -/
theorem preimageMark_map_comp_right {S : Scheme.{u}}
    {F Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {T : Type*} [Category* T]
    (E : Z.CoGrothendieck ≌ T) (j : F ⟶ Z) (M : F.CoGrothendieck ⥤ T)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ M)
    {V₁ V₂ : Over S} {x₁ : F.obj ⟨op V₁⟩} {x₂ : F.obj ⟨op V₂⟩} {d d' : Z.CoGrothendieck}
    {c₁ c₂ : T} (e₁ : M.obj ⟨V₁, x₁⟩ = c₁) (e₂ : M.obj ⟨V₂, x₂⟩ = c₂)
    (f : (⟨V₂, x₂⟩ : F.CoGrothendieck) ⟶ ⟨V₁, x₁⟩)
    (α_f : c₂ ⟶ c₁) (hf : HEq (M.map f) α_f)
    (u : d ⟶ d') (α₁ : c₁ ⟶ E.functor.obj d) (α₂ : c₂ ⟶ E.functor.obj d')
    {p₁ : (⟨V₁, (j.app ⟨op V₁⟩).toFunctor.obj x₁⟩ : Z.CoGrothendieck) ⟶ d}
    {p₂ : (⟨V₂, (j.app ⟨op V₂⟩).toFunctor.obj x₂⟩ : Z.CoGrothendieck) ⟶ d'}
    (hp₁ : p₁ = preimageMark E j M θ e₁ α₁)
    (hp₂ : p₂ = preimageMark E j M θ e₂ α₂)
    (hcomp : α_f ≫ α₁ ≫ E.functor.map u = α₂) :
    (Pseudofunctor.CoGrothendieck.map j).map f ≫ p₁ ≫ u = p₂ := by
  subst hp₁ hp₂
  exact preimage_map_comp_right E.functor E.fullyFaithfulFunctor
    (θ.app ⟨V₁, x₁⟩) (θ.app ⟨V₂, x₂⟩) e₁ e₂
    ((Pseudofunctor.CoGrothendieck.map j).map f) (M.map f) α_f
    (θ.hom.naturality f) hf u α₁ α₂ hcomp

end AbstractTransport

section MarkedData

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}

set_option quotPrecheck false in
local notation "TotalMaps" =>
  (Pseudofunctor.CoGrothendieck
    (strictPseudofunctor (trivialMapsDiagram G F (torsorTotalSpace G))))

set_option quotPrecheck false in
local notation "Maps" U:max =>
  (CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
    ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U)))

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem eqToHom_comp_pull {X Y X' Y' : Over S} (hb : X = Y) (hb' : X' = Y')
    (f : Y ⟶ Y') (a : X ⟶ X') (ha : a = eqToHom hb ≫ f ≫ eqToHom hb'.symm)
    (g' : (yonedaGrp.obj G).obj (op Y')) :
    eqToHom hb ≫ ((yonedaGrp.obj G).map f.op).hom g' = a ≫ eqToHom hb' ≫ g' := by
  subst hb hb' ha
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem strictLift_functor_map_heq_generic {C D : Type*} [Category* C] [Category* D]
    {K : Cᵒᵖ ⥤ Cat.{u + 1, u + 1}} {β : D ⥤ C} (L : StrictLiftData K β)
    {a b : D} (f : a ⟶ b)
    {x y : C} (hx : β.obj a = x) (hy : β.obj b = y)
    (pt_a : K.obj (op x)) (pt_b : K.obj (op y))
    (hpa : HEq (L.pt a) pt_a) (hpb : HEq (L.pt b) pt_b)
    (h_hom : (⟨x, pt_a⟩ : (strictPseudofunctor K).CoGrothendieck) ⟶ ⟨y, pt_b⟩)
    (hh : HEq (⟨β.map f, L.hom f⟩ : (⟨β.obj a, L.pt a⟩ : (strictPseudofunctor K).CoGrothendieck) ⟶
        ⟨β.obj b, L.pt b⟩) h_hom) :
    HEq (L.functor.map f) h_hom := by
  subst hx hy
  obtain rfl := eq_of_heq hpa
  obtain rfl := eq_of_heq hpb
  obtain rfl := eq_of_heq hh
  rw [StrictLiftData.functor_map_eq L f]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- The point of `Maps U` given by `N` at `⟨U, x⟩`. -/
abbrev markedPt
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (U : Over S) (x : F.obj ⟨op U⟩) : Maps U :=
  N.pt ⟨U, x⟩

omit [IsAffineHom G.X.hom] in
/-- The object equality `N.functor.obj ⟨U, x⟩ = ⟨triv U, markedPt U x⟩` in `TotalMaps`. -/
theorem markedObjEq
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (U : Over S) (x : F.obj ⟨op U⟩) :
    N.functor.obj ⟨U, x⟩ = (⟨(trivialTorsorFunctor G).obj U, markedPt G N U x⟩ : TotalMaps) :=
  N.functor_obj ⟨U, x⟩

/-- Preimage in `Z.CoGrothendieck` of an arrow out of a marked trivial torsor into
`E.functor.obj d`. -/
def markedPreimage
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (E : Z.CoGrothendieck ≌ TotalMaps)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    {V : Over S} {x : F.obj ⟨op V⟩} {d : Z.CoGrothendieck}
    (α : (⟨(trivialTorsorFunctor G).obj V, markedPt G N V x⟩ : TotalMaps) ⟶ E.functor.obj d) :
    (⟨V, (j.app ⟨op V⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) ⟶ d :=
  preimageMark E j N.functor θ (markedObjEq G N V x) α

omit [IsAffineHom G.X.hom] in
/-- Base map of `markedPreimage`. -/
theorem markedPreimage_base
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (E : Z.CoGrothendieck ≌ TotalMaps)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (hE : E.functor ⋙
        stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) F) =
      Pseudofunctor.CoGrothendieck.forget Z)
    (hθ : ∀ z, ∃ h, (stackActionQuotientProjection G
      (trivialCoherentAction (yonedaGrp.obj G) F)).map (θ.hom.app z) = eqToHom h)
    {V : Over S} {x : F.obj ⟨op V⟩} {d : Z.CoGrothendieck}
    (α : (⟨(trivialTorsorFunctor G).obj V, markedPt G N V x⟩ : TotalMaps) ⟶ E.functor.obj d) :
    (markedPreimage G E j N θ α).base =
      eqToHom (Functor.congr_obj (trivialTorsorFunctor_forget G) V).symm ≫
        α.base.base ≫ eqToHom (Functor.congr_obj hE d) :=
  preimageMark_base E j N.functor θ
    (stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) F))
    hE hθ (markedObjEq G N V x) α (Functor.congr_obj (trivialTorsorFunctor_forget G) V)

/-- The vertical translation endomorphism in `Z.CoGrothendieck` obtained by transporting
translation arrows on trivial torsors along `N`, `θ`, and `E.fullyFaithfulFunctor.preimage`. -/
def markedTranslationOnZ (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (E : Z.CoGrothendieck ≌ TotalMaps)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (U : Over S) (g : (yonedaGrp.obj G).obj (op U))
    (x : F.obj ⟨op U⟩) :
    (⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) ⟶
      ⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ :=
  transportConj E j N.functor θ
    (fun U => ((trivialTorsorFunctor G).obj U).base)
    (fun U => Functor.congr_obj (trivialTorsorFunctor_forget G) U)
    (fun U x => (⟨(trivialTorsorFunctor G).obj U, markedPt G N U x⟩ : TotalMaps))
    (markedObjEq G N)
    (fun U x g₁ => translationArrow hF (markedPt G N U x) g₁)
    U g x

/-- `markedTranslationOnZ` lies over the identity morphism on `U`. -/
theorem markedTranslationOnZ_base (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (E : Z.CoGrothendieck ≌ TotalMaps)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (hE : E.functor ⋙
        stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) F) =
      Pseudofunctor.CoGrothendieck.forget Z)
    (hθ : ∀ z, ∃ h, (stackActionQuotientProjection G
      (trivialCoherentAction (yonedaGrp.obj G) F)).map (θ.hom.app z) = eqToHom h)
    (U : Over S) (g : (yonedaGrp.obj G).obj (op U)) (x : F.obj ⟨op U⟩) :
    (markedTranslationOnZ G hF E j N θ U g x).base = 𝟙 U :=
  transportConj_base E j N.functor θ
    (fun U => ((trivialTorsorFunctor G).obj U).base)
    (fun U => Functor.congr_obj (trivialTorsorFunctor_forget G) U)
    (fun U x => (⟨(trivialTorsorFunctor G).obj U, markedPt G N U x⟩ : TotalMaps))
    (markedObjEq G N)
    (fun U x g₁ => translationArrow hF (markedPt G N U x) g₁)
    (stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) F))
    hE hθ U g x rfl
    (translationArrow hF (markedPt G N U x)
      (eqToHom (Functor.congr_obj (trivialTorsorFunctor_forget G) U) ≫ g))
    HEq.rfl
    (translationArrow_base_base hF (markedPt G N U x) _)

/-- Translating by the identity section gives the identity arrow in `Z.CoGrothendieck`. -/
theorem markedTranslationOnZ_one (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (E : Z.CoGrothendieck ≌ TotalMaps)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (U : Over S) (x : F.obj ⟨op U⟩) :
    markedTranslationOnZ G hF E j N θ U 1 x =
      𝟙 (⟨U, (j.app ⟨op U⟩).toFunctor.obj x⟩ : Z.CoGrothendieck) :=
  transportConj_one E j N.functor θ
    (fun U => ((trivialTorsorFunctor G).obj U).base)
    (fun U => Functor.congr_obj (trivialTorsorFunctor_forget G) U)
    (fun U x => (⟨(trivialTorsorFunctor G).obj U, markedPt G N U x⟩ : TotalMaps))
    (markedObjEq G N)
    (fun U x g₁ => translationArrow hF (markedPt G N U x) g₁)
    U x rfl
    (translationArrow hF (markedPt G N U x) (1 : ((trivialTorsorFunctor G).obj U).base ⟶ G.X))
    HEq.rfl
    (translationArrow_one hF (markedPt G N U x))

/-- `markedTranslationOnZ` is multiplicative in the group section. -/
theorem markedTranslationOnZ_mul (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (E : Z.CoGrothendieck ≌ TotalMaps)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (U : Over S)
    (g h : (yonedaGrp.obj G).obj (op U)) (x : F.obj ⟨op U⟩) :
    markedTranslationOnZ G hF E j N θ U g x ≫ markedTranslationOnZ G hF E j N θ U h x =
      markedTranslationOnZ G hF E j N θ U (g * h) x :=
  let hb : ((trivialTorsorFunctor G).obj U).base = U :=
    Functor.congr_obj (trivialTorsorFunctor_forget G) U
  transportConj_mul E j N.functor θ
    (fun U => ((trivialTorsorFunctor G).obj U).base)
    (fun U => Functor.congr_obj (trivialTorsorFunctor_forget G) U)
    (fun U x => (⟨(trivialTorsorFunctor G).obj U, markedPt G N U x⟩ : TotalMaps))
    (markedObjEq G N)
    (fun U x g₁ => translationArrow hF (markedPt G N U x) g₁)
    U g h x rfl rfl rfl rfl
    (translationArrow hF (markedPt G N U x) (eqToHom hb ≫ g))
    (translationArrow hF (markedPt G N U x) (eqToHom hb ≫ h))
    (translationArrow hF (markedPt G N U x) ((eqToHom hb ≫ g) * (eqToHom hb ≫ h)))
    HEq.rfl HEq.rfl HEq.rfl
    (translationArrow_mul hF (markedPt G N U x) (eqToHom hb ≫ g) (eqToHom hb ≫ h))

/-- `markedTranslationOnZ` commutes with `(CoGrothendieck.map j).map f` for every morphism `f`
in `F.CoGrothendieck`. -/
theorem markedTranslationOnZ_nat (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (E : Z.CoGrothendieck ≌ TotalMaps)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    {z z' : F.CoGrothendieck} (f : z ⟶ z')
    (g' : (yonedaGrp.obj G).obj (op z'.base)) :
    markedTranslationOnZ G hF E j N θ z.base (((yonedaGrp.obj G).map f.base.op).hom g') z.fiber ≫
        (Pseudofunctor.CoGrothendieck.map j).map f =
      (Pseudofunctor.CoGrothendieck.map j).map f ≫
        markedTranslationOnZ G hF E j N θ z'.base g' z'.fiber := by
  rcases z with ⟨U, x⟩
  rcases z' with ⟨U', x'⟩
  let hb : ((trivialTorsorFunctor G).obj U).base = U :=
    Functor.congr_obj (trivialTorsorFunctor_forget G) U
  let hb' : ((trivialTorsorFunctor G).obj U').base = U' :=
    Functor.congr_obj (trivialTorsorFunctor_forget G) U'
  let g₁' : ((trivialTorsorFunctor G).obj U').base ⟶ G.X := eqToHom hb' ≫ g'
  let α : (⟨(trivialTorsorFunctor G).obj U, markedPt G N U x⟩ : TotalMaps) ⟶
      ⟨(trivialTorsorFunctor G).obj U', markedPt G N U' x'⟩ :=
    ⟨(trivialTorsorFunctor G).map f.base, N.hom f⟩
  exact transportConj_nat E j N.functor θ
    (fun U => ((trivialTorsorFunctor G).obj U).base)
    (fun U => Functor.congr_obj (trivialTorsorFunctor_forget G) U)
    (fun U x => (⟨(trivialTorsorFunctor G).obj U, markedPt G N U x⟩ : TotalMaps))
    (markedObjEq G N)
    (fun U x g₁ => translationArrow hF (markedPt G N U x) g₁)
    f g' rfl rfl rfl rfl α
    (strictLift_functor_map_heq_generic N f rfl rfl (markedPt G N U x) (markedPt G N U' x')
      HEq.rfl HEq.rfl α HEq.rfl)
    (α.base.base ≫ g₁')
    (eqToHom_comp_pull G hb hb' f.base α.base.base
      (Functor.congr_hom (trivialTorsorFunctor_forget G) f.base) g')
    (translationArrow hF (markedPt G N U x) (α.base.base ≫ g₁'))
    (translationArrow hF (markedPt G N U' x') g₁')
    HEq.rfl HEq.rfl
    (translationArrow_natural hF α ((trivialTorsorPointedFamily G).sec_map f.base) g₁')

omit [IsAffineHom G.X.hom] in
/-- The functor `N.functor` maps `f : ⟨V₂, x₂⟩ ⟶ ⟨V₁, x₁⟩` to the arrow
`⟨(trivialTorsorFunctor G).map f.base, N.hom f⟩` up to heterogeneous equality. -/
theorem markedFunctorMap_heq
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    {V₁ V₂ : Over S} {x₁ : F.obj ⟨op V₁⟩} {x₂ : F.obj ⟨op V₂⟩}
    (f : (⟨V₂, x₂⟩ : F.CoGrothendieck) ⟶ ⟨V₁, x₁⟩) :
    HEq (N.functor.map f)
      (⟨(trivialTorsorFunctor G).map f.base, N.hom f⟩ :
        (⟨(trivialTorsorFunctor G).obj V₂, markedPt G N V₂ x₂⟩ : TotalMaps) ⟶
          ⟨(trivialTorsorFunctor G).obj V₁, markedPt G N V₁ x₁⟩) :=
  strictLift_functor_map_heq_generic N f rfl rfl (markedPt G N V₂ x₂) (markedPt G N V₁ x₁)
    HEq.rfl HEq.rfl ⟨(trivialTorsorFunctor G).map f.base, N.hom f⟩ HEq.rfl

/-- Unfolding equation for `markedTranslationOnZ`. -/
theorem markedTranslationOnZ_eq (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (E : Z.CoGrothendieck ≌ TotalMaps)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (U : Over S) (g : (yonedaGrp.obj G).obj (op U)) (x : F.obj ⟨op U⟩) :
    markedTranslationOnZ G hF E j N θ U g x =
      transportConj E j N.functor θ
        (fun U => ((trivialTorsorFunctor G).obj U).base)
        (fun U => Functor.congr_obj (trivialTorsorFunctor_forget G) U)
        (fun U x => (⟨(trivialTorsorFunctor G).obj U, markedPt G N U x⟩ : TotalMaps))
        (markedObjEq G N)
        (fun U x g₁ => translationArrow hF (markedPt G N U x) g₁)
        U g x := by
  rfl

omit [IsAffineHom G.X.hom] in
/-- Unfolding equation for `markedPreimage`. -/
theorem markedPreimage_eq
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (E : Z.CoGrothendieck ≌ TotalMaps)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    {V : Over S} {x : F.obj ⟨op V⟩} {d : Z.CoGrothendieck}
    (α : (⟨(trivialTorsorFunctor G).obj V, markedPt G N V x⟩ : TotalMaps) ⟶ E.functor.obj d) :
    markedPreimage G E j N θ α =
      preimageMark E j N.functor θ (markedObjEq G N V x) α := by
  rfl

/-- The twisted quotient strong transformation `A.action ⟶ p₀.comp Z` built from marked
unit data. -/
def markedQuotientTrans (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (E : Z.CoGrothendieck ≌ TotalMaps)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (hE : E.functor ⋙
        stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) F) =
      Pseudofunctor.CoGrothendieck.forget Z)
    (hθ : ∀ z, ∃ h, (stackActionQuotientProjection G
      (trivialCoherentAction (yonedaGrp.obj G) F)).map (θ.hom.app z) = eqToHom h) :
    (trivialCoherentAction (yonedaGrp.obj G) F).action ⟶
      (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.comp Z :=
  let τ := verticalEndoNatIso (yonedaGrp.obj G) F Z j (markedTranslationOnZ G hF E j N θ)
    (markedTranslationOnZ_base G hF E j N θ hE hθ)
    (markedTranslationOnZ_one G hF E j N θ)
    (markedTranslationOnZ_mul G hF E j N θ)
    (markedTranslationOnZ_nat G hF E j N θ)
  twistedQuotientTrans (yonedaGrp.obj G) F Z j τ
    (verticalEndoNatIso_one (yonedaGrp.obj G) F Z j (markedTranslationOnZ G hF E j N θ)
      (markedTranslationOnZ_base G hF E j N θ hE hθ)
      (markedTranslationOnZ_one G hF E j N θ)
      (markedTranslationOnZ_mul G hF E j N θ)
      (markedTranslationOnZ_nat G hF E j N θ))
    (verticalEndoNatIso_mul (yonedaGrp.obj G) F Z j (markedTranslationOnZ G hF E j N θ)
      (markedTranslationOnZ_base G hF E j N θ hE hθ)
      (markedTranslationOnZ_one G hF E j N θ)
      (markedTranslationOnZ_mul G hF E j N θ)
      (markedTranslationOnZ_nat G hF E j N θ))
    (verticalEndoNatIso_nat (yonedaGrp.obj G) F Z j (markedTranslationOnZ G hF E j N θ)
      (markedTranslationOnZ_base G hF E j N θ hE hθ)
      (markedTranslationOnZ_one G hF E j N θ)
      (markedTranslationOnZ_mul G hF E j N θ)
      (markedTranslationOnZ_nat G hF E j N θ))

/-- Unfolding equation for `markedQuotientTrans`. -/
theorem markedQuotientTrans_eq (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (E : Z.CoGrothendieck ≌ TotalMaps)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (hE : E.functor ⋙
        stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) F) =
      Pseudofunctor.CoGrothendieck.forget Z)
    (hθ : ∀ z, ∃ h, (stackActionQuotientProjection G
      (trivialCoherentAction (yonedaGrp.obj G) F)).map (θ.hom.app z) = eqToHom h) :
    markedQuotientTrans G hF E j N θ hE hθ =
      twistedQuotientTrans (yonedaGrp.obj G) F Z j
        (verticalEndoNatIso (yonedaGrp.obj G) F Z j (markedTranslationOnZ G hF E j N θ)
          (markedTranslationOnZ_base G hF E j N θ hE hθ)
          (markedTranslationOnZ_one G hF E j N θ)
          (markedTranslationOnZ_mul G hF E j N θ)
          (markedTranslationOnZ_nat G hF E j N θ))
        (verticalEndoNatIso_one (yonedaGrp.obj G) F Z j (markedTranslationOnZ G hF E j N θ)
          (markedTranslationOnZ_base G hF E j N θ hE hθ)
          (markedTranslationOnZ_one G hF E j N θ)
          (markedTranslationOnZ_mul G hF E j N θ)
          (markedTranslationOnZ_nat G hF E j N θ))
        (verticalEndoNatIso_mul (yonedaGrp.obj G) F Z j (markedTranslationOnZ G hF E j N θ)
          (markedTranslationOnZ_base G hF E j N θ hE hθ)
          (markedTranslationOnZ_one G hF E j N θ)
          (markedTranslationOnZ_mul G hF E j N θ)
          (markedTranslationOnZ_nat G hF E j N θ))
        (verticalEndoNatIso_nat (yonedaGrp.obj G) F Z j (markedTranslationOnZ G hF E j N θ)
          (markedTranslationOnZ_base G hF E j N θ hE hθ)
          (markedTranslationOnZ_one G hF E j N θ)
          (markedTranslationOnZ_mul G hF E j N θ)
          (markedTranslationOnZ_nat G hF E j N θ)) := by
  rfl

/-- Restricting `markedQuotientTrans` to identity labels recovers `j`. -/
theorem markedQuotientTrans_restrict_eq (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (E : Z.CoGrothendieck ≌ TotalMaps)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (hE : E.functor ⋙
        stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) F) =
      Pseudofunctor.CoGrothendieck.forget Z)
    (hθ : ∀ z, ∃ h, (stackActionQuotientProjection G
      (trivialCoherentAction (yonedaGrp.obj G) F)).map (θ.hom.app z) = eqToHom h) :
    let A := trivialCoherentAction (yonedaGrp.obj G) F
    let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
    (show F ⟶ Z from
      A.restrict ▸ identityLabelProjection G Z ▸
        J.whiskerLeft (markedQuotientTrans G hF E j N θ hE hθ)) = j :=
  twistedQuotientTrans_restrict_eq (yonedaGrp.obj G) F Z j
    (verticalEndoNatIso (yonedaGrp.obj G) F Z j (markedTranslationOnZ G hF E j N θ)
      (markedTranslationOnZ_base G hF E j N θ hE hθ)
      (markedTranslationOnZ_one G hF E j N θ)
      (markedTranslationOnZ_mul G hF E j N θ)
      (markedTranslationOnZ_nat G hF E j N θ))
    (verticalEndoNatIso_one (yonedaGrp.obj G) F Z j (markedTranslationOnZ G hF E j N θ)
      (markedTranslationOnZ_base G hF E j N θ hE hθ)
      (markedTranslationOnZ_one G hF E j N θ)
      (markedTranslationOnZ_mul G hF E j N θ)
      (markedTranslationOnZ_nat G hF E j N θ))
    (verticalEndoNatIso_mul (yonedaGrp.obj G) F Z j (markedTranslationOnZ G hF E j N θ)
      (markedTranslationOnZ_base G hF E j N θ hE hθ)
      (markedTranslationOnZ_one G hF E j N θ)
      (markedTranslationOnZ_mul G hF E j N θ)
      (markedTranslationOnZ_nat G hF E j N θ))
    (verticalEndoNatIso_nat (yonedaGrp.obj G) F Z j (markedTranslationOnZ G hF E j N θ)
      (markedTranslationOnZ_base G hF E j N θ hE hθ)
      (markedTranslationOnZ_one G hF E j N θ)
      (markedTranslationOnZ_mul G hF E j N θ)
      (markedTranslationOnZ_nat G hF E j N θ))
    (identityLabelProjection G Z)

/-- The label isomorphism of `markedQuotientTrans` at `(U, g, x)` is heterogeneously equal to
the vertical fiber of `markedTranslationOnZ U g x`. -/
theorem markedQuotientTrans_labelIso_heq (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (E : Z.CoGrothendieck ≌ TotalMaps)
    (j : F ⟶ Z)
    (N : StrictLiftData (trivialMapsDiagram G F (torsorTotalSpace G))
      (Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G))
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ E.functor ≅ N.functor)
    (hE : E.functor ⋙
        stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) F) =
      Pseudofunctor.CoGrothendieck.forget Z)
    (hθ : ∀ z, ∃ h, (stackActionQuotientProjection G
      (trivialCoherentAction (yonedaGrp.obj G) F)).map (θ.hom.app z) = eqToHom h)
    (U : Over S) (g : (yonedaGrp.obj G).obj (op U)) (x : F.obj ⟨op U⟩) :
    HEq (trivialActionLabelIso (yonedaGrp.obj G) F Z
          (markedQuotientTrans G hF E j N θ hE hθ) U g x).hom
      (verticalFiber (markedTranslationOnZ G hF E j N θ U g x)
        (markedTranslationOnZ_base G hF E j N θ hE hθ U g x)) :=
  (twistedQuotientTrans_labelIso_heq (yonedaGrp.obj G) F Z j
    (verticalEndoNatIso (yonedaGrp.obj G) F Z j (markedTranslationOnZ G hF E j N θ)
      (markedTranslationOnZ_base G hF E j N θ hE hθ)
      (markedTranslationOnZ_one G hF E j N θ)
      (markedTranslationOnZ_mul G hF E j N θ)
      (markedTranslationOnZ_nat G hF E j N θ))
    (verticalEndoNatIso_one (yonedaGrp.obj G) F Z j (markedTranslationOnZ G hF E j N θ)
      (markedTranslationOnZ_base G hF E j N θ hE hθ)
      (markedTranslationOnZ_one G hF E j N θ)
      (markedTranslationOnZ_mul G hF E j N θ)
      (markedTranslationOnZ_nat G hF E j N θ))
    (verticalEndoNatIso_mul (yonedaGrp.obj G) F Z j (markedTranslationOnZ G hF E j N θ)
      (markedTranslationOnZ_base G hF E j N θ hE hθ)
      (markedTranslationOnZ_one G hF E j N θ)
      (markedTranslationOnZ_mul G hF E j N θ)
      (markedTranslationOnZ_nat G hF E j N θ))
    (verticalEndoNatIso_nat (yonedaGrp.obj G) F Z j (markedTranslationOnZ G hF E j N θ)
      (markedTranslationOnZ_base G hF E j N θ hE hθ)
      (markedTranslationOnZ_one G hF E j N θ)
      (markedTranslationOnZ_mul G hF E j N θ)
      (markedTranslationOnZ_nat G hF E j N θ)) U g x).trans
    (heq_of_eq (verticalEndoNatIso_hom_app (yonedaGrp.obj G) F Z j
      (markedTranslationOnZ G hF E j N θ)
      (markedTranslationOnZ_base G hF E j N θ hE hθ)
      (markedTranslationOnZ_one G hF E j N θ)
      (markedTranslationOnZ_mul G hF E j N θ)
      (markedTranslationOnZ_nat G hF E j N θ) U g x))

end MarkedData

end HodgeAtoms.Stack
