module

public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.EqToHom

public section

open CategoryTheory

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

section Nested

variable {D : Type*} [Category D] {P Qt Qr : D ⥤ D} (β : P ≅ Qt ⋙ Qr)

/-- The component of `β : P ≅ Qt ⋙ Qr` at `x`, with target written `Qr.obj (Qt.obj x)`. Used so
that only the nested form of the target ever appears in concrete composites. -/
def nestedApp (x : D) : P.obj x ≅ Qr.obj (Qt.obj x) := β.app x

lemma nestedApp_natural {x y : D} (u : x ⟶ y) :
    P.map u ≫ (nestedApp β y).hom = (nestedApp β x).hom ≫ Qr.map (Qt.map u) := by
  simp only [nestedApp, Iso.app_hom]
  exact β.hom.naturality u

lemma nestedApp_hom (x : D) : (nestedApp β x).hom = β.hom.app x := by
  simp only [nestedApp, Iso.app_hom]

end Nested

section Generic

variable {C D : Type*} [Category C] [Category D] (G H : C ⥤ C) (F : D ⥤ C) {P Qt Qr : D ⥤ D}
  (β : P ≅ Qt ⋙ Qr) (x : D) {a d : C} (y : C) (A : a ≅ F.obj (P.obj x))
  (Cc : G.obj d ≅ F.obj (Qr.obj (Qt.obj x))) (Dd : H.obj y ≅ d)

/-- The composite `A ≫ F(β_x) ≫ Cc⁻¹ ≫ G(Dd⁻¹)` into `G.obj (H.obj y)`, written once over
arbitrary categories so that every identification of objects is checked on variables. -/
def chainHom : a ⟶ G.obj (H.obj y) :=
  A.hom ≫ F.map (nestedApp β x).hom ≫ Cc.inv ≫ G.map Dd.inv

/-- The inverse composite of `chainHom`. -/
def chainInv : G.obj (H.obj y) ⟶ a :=
  G.map Dd.hom ≫ Cc.hom ≫ F.map (nestedApp β x).inv ≫ A.inv

lemma chainHom_inv : chainHom G H F β x y A Cc Dd ≫ chainInv G H F β x y A Cc Dd = 𝟙 a := by
  simp [chainHom, chainInv]

lemma chainInv_hom :
    chainInv G H F β x y A Cc Dd ≫ chainHom G H F β x y A Cc Dd = 𝟙 (G.obj (H.obj y)) := by
  simp [chainHom, chainInv]

/-- The isomorphism with hom `chainHom` and inverse `chainInv`. -/
def chainIso : a ≅ G.obj (H.obj y) where
  hom := chainHom G H F β x y A Cc Dd
  inv := chainInv G H F β x y A Cc Dd
  hom_inv_id := chainHom_inv G H F β x y A Cc Dd
  inv_hom_id := chainInv_hom G H F β x y A Cc Dd

lemma chainIso_hom : (chainIso G H F β x y A Cc Dd).hom = chainHom G H F β x y A Cc Dd := by
  dsimp only [chainIso]

lemma chainHom_def :
    chainHom G H F β x y A Cc Dd =
      A.hom ≫ F.map (nestedApp β x).hom ≫ Cc.inv ≫ G.map Dd.inv := by
  dsimp only [chainHom]

end Generic

/-- A natural isomorphism `M ≅ H ⋙ G` from components written `G.obj (H.obj y)` and naturality
written with `G.map (H.map f)`; the comparison with `H ⋙ G` is made here, on variables. -/
def natIsoOfNested {C : Type*} [Category C] (M H G : C ⥤ C) (app : ∀ y, M.obj y ≅ G.obj (H.obj y))
    (nat : ∀ {y₁ y₂ : C} (f : y₁ ⟶ y₂), M.map f ≫ (app y₂).hom = (app y₁).hom ≫ G.map (H.map f)) :
    M ≅ H ⋙ G :=
  NatIso.ofComponents (fun y => app y) (fun f => nat f)

lemma natIsoOfNested_hom_app {C : Type*} [Category C] (M H G : C ⥤ C)
    (app : ∀ y, M.obj y ≅ G.obj (H.obj y))
    (nat : ∀ {y₁ y₂ : C} (f : y₁ ⟶ y₂), M.map f ≫ (app y₂).hom = (app y₁).hom ≫ G.map (H.map f))
    (y : C) : (natIsoOfNested M H G app nat).hom.app y = (app y).hom := by
  dsimp only [natIsoOfNested, NatIso.ofComponents_hom_app]

/-- The identity between `G.obj (H.obj y)` and `(H ⋙ G).obj y`, made on variables. -/
def compObjIso {C : Type*} [Category C] (H G : C ⥤ C) (y : C) : G.obj (H.obj y) ≅ (H ⋙ G).obj y :=
  Iso.refl _

lemma compObjIso_hom_comp {C : Type*} [Category C] (H G : C ⥤ C) (y : C) {w : C}
    (f : G.obj (H.obj y) ⟶ w) : (compObjIso H G y).hom ≫ f = f := by
  dsimp only [compObjIso, Iso.refl_hom]
  exact Category.id_comp f

lemma map_compObjIso_hom {C : Type*} [Category C] (K H G : C ⥤ C) (y : C) :
    K.map (compObjIso H G y).hom = 𝟙 _ := by
  dsimp only [compObjIso, Iso.refl_hom]
  exact K.map_id _

lemma natIsoOfNested_hom_app' {C : Type*} [Category C] (M H G : C ⥤ C)
    (app : ∀ y, M.obj y ≅ G.obj (H.obj y))
    (nat : ∀ {y₁ y₂ : C} (f : y₁ ⟶ y₂), M.map f ≫ (app y₂).hom = (app y₁).hom ≫ G.map (H.map f))
    (y : C) : (natIsoOfNested M H G app nat).hom.app y = (app y).hom ≫ (compObjIso H G y).hom := by
  dsimp only [natIsoOfNested, NatIso.ofComponents_hom_app, compObjIso, Iso.refl_hom]
  exact (Category.comp_id _).symm

/-- Splice an expanded composite into a factorisation and reassociate. -/
lemma eq_comp_of_eq_chain4 {C : Type*} [Category C] {p q r v w z : C}
    {lhs : p ⟶ z} {y : p ⟶ w} {e : w ⟶ z} (a : p ⟶ q) (b : q ⟶ r) (c : r ⟶ v) (d : v ⟶ w)
    (h₁ : lhs = y ≫ e) (h₂ : y = a ≫ b ≫ c ≫ d) : lhs = a ≫ b ≫ c ≫ d ≫ e := by
  rw [h₁, h₂]
  simp only [Category.assoc]

section UnitTriangles

variable {C D : Type*} [Category C] [Category D] (F : D ⥤ C) (M1 Ms Mos : C ⥤ C) (ι : 𝟭 C ≅ M1)
  (Q1 Qs Qos : D ⥤ D) (ιQ : 𝟭 D ≅ Q1)
  (σ1 : ∀ y, M1.obj (F.obj y) ≅ F.obj (Q1.obj y)) (σs : ∀ y, Ms.obj (F.obj y) ≅ F.obj (Qs.obj y))
  (σos : ∀ y, Mos.obj (F.obj y) ≅ F.obj (Qos.obj y)) (x : D)
  (hE : Mos.obj (F.obj x) = Ms.obj (F.obj x)) (hQ : Qos.obj x = Qs.obj x)

/-- Outer unit triangle, on variables: the component of `α : Mos ≅ Ms ⋙ M1` at `F x` followed by
the inverse unit is the transport, given the four inputs in the written forms used downstream. -/
lemma unitOuter_generic (α : Mos ≅ Ms ⋙ M1) (μ : Qos ≅ Qs ⋙ Q1)
    (hα : α.hom.app (F.obj x) = (σos x).hom ≫ F.map (nestedApp μ x).hom ≫ (σ1 (Qs.obj x)).inv ≫
      M1.map (σs x).inv ≫ (compObjIso Ms M1 (F.obj x)).hom)
    (hι : ι.inv.app (F.obj (Qs.obj x)) = (σ1 (Qs.obj x)).hom ≫ F.map (ιQ.inv.app (Qs.obj x)))
    (hq : (nestedApp μ x).hom ≫ ιQ.inv.app (Qs.obj x) = eqToHom hQ)
    (he : eqToHom hE = (σos x).hom ≫ F.map (eqToHom hQ) ≫ (σs x).inv) :
    α.hom.app (F.obj x) ≫ ι.inv.app (Ms.obj (F.obj x)) = eqToHom hE := by
  have hn := ι.inv.naturality (σs x).inv
  rw [Functor.id_map] at hn
  rw [hα, he]
  simp only [Category.assoc]
  rw [compObjIso_hom_comp, hn, hι, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, hq]

/-- Inner unit triangle, on variables. -/
lemma unitInner_generic (α : Mos ≅ M1 ⋙ Ms) (μ : Qos ≅ Q1 ⋙ Qs)
    (hα : α.hom.app (F.obj x) = (σos x).hom ≫ F.map (nestedApp μ x).hom ≫ (σs (Q1.obj x)).inv ≫
      Ms.map (σ1 x).inv ≫ (compObjIso M1 Ms (F.obj x)).hom)
    (hι : ι.inv.app (F.obj x) = (σ1 x).hom ≫ F.map (ιQ.inv.app x))
    (hmap : Ms.map (F.map (ιQ.inv.app x)) =
      (σs (Q1.obj x)).hom ≫ F.map (Qs.map (ιQ.inv.app x)) ≫ (σs ((𝟭 D).obj x)).inv)
    (hq : (nestedApp μ x).hom ≫ Qs.map (ιQ.inv.app x) = eqToHom hQ)
    (he : eqToHom hE = (σos x).hom ≫ F.map (eqToHom hQ) ≫ (σs x).inv) :
    α.hom.app (F.obj x) ≫ Ms.map (ι.inv.app (F.obj x)) = eqToHom hE := by
  rw [hα, he]
  simp only [Category.assoc]
  rw [compObjIso_hom_comp, hι, ← Functor.map_comp, Iso.inv_hom_id_assoc, hmap, Iso.inv_hom_id_assoc,
    ← Functor.map_comp_assoc, hq]
  rfl

end UnitTriangles

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
