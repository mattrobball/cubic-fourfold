module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Additive

public noncomputable section
open CategoryTheory Limits

namespace HodgeAtoms

/-- Two natural isomorphisms applied to a complex compose degreewise. -/
theorem cochainNatIsoTrans {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasZeroMorphisms B] {F G H : A ⥤ B}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
    {ι : Type*} (c : ComplexShape ι) (a : F ≅ G) (b : G ≅ H) (C : HomologicalComplex A c) :
    (NatIso.mapHomologicalComplex a c).hom.app C ≫ (NatIso.mapHomologicalComplex b c).hom.app C =
      (NatIso.mapHomologicalComplex (a ≪≫ b) c).hom.app C := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

/-- Read the comparison of a section on complexes, starting from the comparisons of the
composite, of the equality of maps and of the identity. -/
theorem cochainSectionPaste {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D)
    {U U' V W : C} {u u' v : D}
    (i : U ⟶ V) (e : U ⟶ U') (k : U' ⟶ W) (t : V ⟶ W)
    (a : u ≅ v) (s : v ⟶ H.obj W) (b : u ⟶ u') (c : u' ⟶ H.obj W)
    (l : v ⟶ H.obj V) (x : u ⟶ H.obj U) (y : u' ⟶ H.obj U')
    (hs : a.hom ≫ s = b ≫ c) (hl : a.hom ≫ l = x ≫ H.map i)
    (hb : b ≫ y = x ≫ H.map e) (hc : c = y ≫ H.map k) (ht : i ≫ t = e ≫ k) :
    s = l ≫ H.map t := by
  apply (cancel_epi a.hom).mp
  rw [hs, hc, ← Category.assoc, hb, Category.assoc, ← H.map_comp, ← Category.assoc, hl,
    Category.assoc, ← H.map_comp, ht]

/-- A comparison between two localized complexes restricts to the unit comparison along a
section when the map of complexes does. -/
theorem cochainUnitPaste {A B E F : Type*} [Category* A] [Category* B] [Category* E]
    [Category* F] {h : A ⥤ E} {H : B ⥤ F} {M : A ⥤ B} {m : E ⥤ F}
    (ε : h ⋙ m ⟶ M ⋙ H) {P Q : A} {W : B} {u v : E} (θ : u ≅ v)
    (cp : u ⟶ h.obj P) (ca : v ⟶ h.obj Q) (j : Q ⟶ P)
    (hj : θ.inv ≫ cp = ca ≫ h.map j)
    (tp : M.obj P ⟶ W) (ta : M.obj Q ⟶ W)
    (sp : m.obj u ≅ H.obj W) (sa : m.obj v ≅ H.obj W)
    (hp : sp.hom = (m.map cp ≫ ε.app P) ≫ H.map tp)
    (ha : sa.hom = (m.map ca ≫ ε.app Q) ≫ H.map ta)
    (ht : M.map j ≫ tp = ta) :
    m.mapIso θ = sp ≪≫ sa.symm := by
  have hn : m.map (h.map j) ≫ ε.app P = ε.app Q ≫ H.map (M.map j) := ε.naturality j
  have key : m.map θ.inv ≫ sp.hom = sa.hom := by
    rw [hp, ha, ← ht, H.map_comp, Category.assoc, Category.assoc, ← Category.assoc (m.map θ.inv),
      ← m.map_comp, hj, m.map_comp, Category.assoc, reassoc_of% hn]
  apply Iso.ext_inv
  apply (cancel_mono sp.hom).mp
  rw [Functor.mapIso_inv, key, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- If a composite read through two comparisons is an identity up to equality of functors,
the inverse of its middle map intertwines the comparisons with the identity functor. -/
theorem cochainUnitInverse {A : Type*} [Category* A] {F₀ F₁ F₂ P Q : A ⥤ A}
    (κ : F₀ ≅ 𝟭 A) (c₁ : P ≅ F₁) (c₂ : Q ≅ F₂) (M : A)
    (I₁ : F₁ ≅ F₀) (I₂ : F₂ ≅ F₀) (e₁ : F₁ = F₀) (e₂ : F₂ = F₀)
    (h₁ : I₁ = eqToIso e₁) (h₂ : I₂ = eqToIso e₂)
    (l : P.obj M ⟶ Q.obj M) (l' : Q.obj M ⟶ P.obj M) (hl : l' ≫ l = 𝟙 _)
    (φ : F₁.obj M ⟶ F₂.obj M) (hφ : φ = c₁.inv.app M ≫ l ≫ c₂.hom.app M)
    (h : HEq φ (𝟙 (F₀.obj M))) :
    l' ≫ c₁.hom.app M ≫ I₁.hom.app M ≫ κ.hom.app M =
      c₂.hom.app M ≫ I₂.hom.app M ≫ κ.hom.app M := by
  subst e₁
  cases e₂
  subst h₁ h₂ hφ
  have h' : c₁.hom.app M = l ≫ c₂.hom.app M := by
    apply (cancel_epi (c₁.inv.app M)).mp
    rw [Iso.inv_hom_id_app]
    exact (eq_of_heq h).symm
  rw [h', Category.assoc, reassoc_of% hl]

end HodgeAtoms
