module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public section

open CategoryTheory Opposite Bicategory

universe v u v' u'

namespace HodgeAtoms

variable {𝒮 : Type u} [Category.{v} 𝒮]
  {F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v', u'}}

/-- The fibre part of a `CoGrothendieck` arrow whose base is a given arrow:
for `f : x ⟶ y` with `f.base = t`, the morphism `x.fiber ⟶ (F.map t.op).obj y.fiber`. -/
def coGrothFib {x y : F.CoGrothendieck} {t : x.base ⟶ y.base} (f : x ⟶ y)
    (h : f.base = t) : x.fiber ⟶ (F.map t.op.toLoc).toFunctor.obj y.fiber :=
  f.fiber ≫ eqToHom (by rw [h])

/-- A `CoGrothendieck` arrow is determined by its fibre part over a fixed base. -/
lemma coGrothFib_injective {x y : F.CoGrothendieck} {t : x.base ⟶ y.base}
    {f g : x ⟶ y} (h : f.base = t) (h' : g.base = t)
    (e : coGrothFib f h = coGrothFib g h') : f = g := by
  rcases f with ⟨f, φ⟩
  rcases g with ⟨g, γ⟩
  dsimp only at h h'
  subst h
  subst h'
  simp only [coGrothFib, eqToHom_refl, Category.comp_id] at e
  rw [e]

/-- The fibre part of a composite `CoGrothendieck` arrow. -/
lemma coGrothFib_comp {x y z : F.CoGrothendieck} {tf : x.base ⟶ y.base}
    {tg : y.base ⟶ z.base} {tc : x.base ⟶ z.base} (h : tf ≫ tg = tc)
    (f : x ⟶ y) (g : y ⟶ z) (hf : f.base = tf) (hg : g.base = tg)
    (hfg : (f ≫ g).base = tc) :
    coGrothFib (f ≫ g) hfg =
      coGrothFib f hf ≫ (F.map tf.op.toLoc).toFunctor.map (coGrothFib g hg) ≫
      (F.mapComp' tg.op.toLoc tf.op.toLoc tc.op.toLoc
        (by rw [← h]; rfl)).inv.toNatTrans.app z.fiber := by
  subst h
  have h₁ : F.mapComp' tg.op.toLoc tf.op.toLoc (tf ≫ tg).op.toLoc (by rfl) =
      F.mapComp tg.op.toLoc tf.op.toLoc :=
    Pseudofunctor.mapComp'_eq_mapComp _ _ _
  rw [h₁]
  rcases f with ⟨f, φ⟩
  rcases g with ⟨g, γ⟩
  dsimp only at hf hg hfg
  subst hf
  subst hg
  simp only [coGrothFib, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
    Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    eqToHom_refl, Category.comp_id]
  exact Category.comp_id (φ ≫ (F.map f.op.toLoc).toFunctor.map γ ≫
    (F.mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app z.fiber)

/-- The fibre part of a `CoGrothendieck` arrow built from a fibre morphism. -/
lemma coGrothFib_mk {x y : F.CoGrothendieck} {t : x.base ⟶ y.base}
    (ψ : x.fiber ⟶ (F.map t.op.toLoc).toFunctor.obj y.fiber) :
    coGrothFib (⟨t, ψ⟩ : x ⟶ y) rfl = ψ := by
  simp [coGrothFib]

/-- The fibre part of an identity `CoGrothendieck` arrow. -/
lemma coGrothFib_id {x : F.CoGrothendieck} :
    coGrothFib (𝟙 x) rfl = (F.mapId ⟨op x.base⟩).inv.toNatTrans.app x.fiber := by
  simp [coGrothFib, Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber]

/-- Cancellation lemma for the `pullHom` compatibility of descent data built from
fibre parts: if `rᵢ` are related to `pᵢ` by a common fibre morphism `gb`, then
`m₁.hom ≫ F.map (p₁.inv ≫ p₂.hom) ≫ m₂.inv = r₁.inv ≫ r₂.hom`. -/
lemma pullHom_aux' {D E : Type*} [Category* D] [Category* E] {G : D ⥤ E}
    {a₁ a₂ b : D} {c₁ c₂ : E} {b' : E}
    (m₁ : c₁ ≅ G.obj a₁) (m₂ : c₂ ≅ G.obj a₂) (p₁ : b ≅ a₁) (p₂ : b ≅ a₂)
    (gb : b' ⟶ G.obj b) (r₁ : b' ≅ c₁) (r₂ : b' ≅ c₂)
    (h₁ : r₁.hom = gb ≫ G.map p₁.hom ≫ m₁.inv)
    (h₂ : r₂.hom = gb ≫ G.map p₂.hom ≫ m₂.inv) :
    m₁.hom ≫ G.map (p₁.inv ≫ p₂.hom) ≫ m₂.inv = r₁.inv ≫ r₂.hom := by
  have key : r₁.hom ≫ (m₁.hom ≫ G.map (p₁.inv ≫ p₂.hom) ≫ m₂.inv) = r₂.hom := by
    rw [h₁, h₂]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc,
      Iso.hom_inv_id_assoc]
  rw [← key]
  simp only [Iso.inv_hom_id_assoc]

end HodgeAtoms
