module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.api

public section

open CategoryTheory Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w z r u₁ v₁ w₁

set_option backward.isDefEq.respectTransparency false

/-- The diagram chase behind `loop_naturality_pull`, in an arbitrary category. -/
private theorem loop_chase {E : Type u₁} [Category.{v₁} E]
    {x₀ x₁ x₂ x₂' x₃ z₀ z₁ z₂ zc zc' z₃ t : E}
    {Nb : x₀ ⟶ z₀} {qa : x₀ ⟶ x₁} {Nb₁ : x₁ ⟶ z₁} {Ba : z₀ ⟶ z₁} {BNf : z₁ ⟶ z₂} {Bβ : z₂ ⟶ z₀}
    {m : x₂ ⟶ x₁} {mi : x₁ ⟶ x₂} {Nfb : x₂ ⟶ zc} {ni : z₂ ⟶ zc} {n : zc ⟶ z₂}
    {qθ : x₂ ⟶ x₂'} {Nbf : x₂' ⟶ zc'} {Bθ : zc ⟶ zc'} {k : x₂' ⟶ x₃} {Nf' : x₃ ⟶ t}
    {BNb : t ⟶ z₃} {li : z₃ ⟶ zc'} {l : zc' ⟶ z₃} {βx : t ⟶ x₀} {βz : z₃ ⟶ z₀} {qa' : x₀ ⟶ x₃}
    (h₁ : Nfb = m ≫ Nb₁ ≫ BNf ≫ ni) (h₂ : Nbf = k ≫ Nf' ≫ BNb ≫ li)
    (h₃ : qθ ≫ Nbf = Nfb ≫ Bθ) (h₄ : qa ≫ Nb₁ = Nb ≫ Ba) (h₅ : BNb ≫ βz = βx ≫ Nb)
    (ha : qa ≫ mi ≫ qθ ≫ k = qa') (hβ : n ≫ Bβ = Bθ ≫ l ≫ βz)
    (hm : mi ≫ m = 𝟙 _) (hn : ni ≫ n = 𝟙 _) (hl : li ≫ l = 𝟙 _) :
    Nb ≫ Ba ≫ BNf ≫ Bβ = (qa' ≫ Nf' ≫ βx) ≫ Nb := by
  have e₁ : k ≫ Nf' ≫ BNb ≫ βz = Nbf ≫ l ≫ βz := by
    rw [h₂]
    simp only [Category.assoc, reassoc_of% hl]
  have e₂ : mi ≫ Nfb ≫ n ≫ Bβ = Nb₁ ≫ BNf ≫ Bβ := by
    rw [h₁]
    simp only [Category.assoc, reassoc_of% hm, reassoc_of% hn]
  rw [← reassoc_of% h₄, ← e₂, hβ, ← reassoc_of% h₃, ← e₁, h₅, ← ha]
  simp only [Category.assoc]

/-- Let `q : A ⟶ B` be a strong transformation of `Cat`-valued pseudofunctors, `f` and `f'` loops
at `d` and `d'`, `b : d ⟶ d'` and `θ : f ≫ b ⟶ b ≫ f'`. If a point `y` of `A d` and its image
have arrows `a`, `a'` into their translates under `f`, `f'`, and `B f`, `B f'` have arrows `β`,
`β'` back to the identity, both compatible with `θ`, then the resulting endomorphisms of `q y` and
of `q (A b y)` correspond under the naturality isomorphism of `q` at `b`. -/
private theorem loop_naturality_pull {J : Type u₁} [Bicategory.{w₁, v₁} J]
    {A B : J ⥤ᵖ Cat.{w, z}} (q : A ⟶ B) {d d' : J} (f : d ⟶ d) (b : d ⟶ d') (f' : d' ⟶ d')
    (θ : f ≫ b ⟶ b ≫ f') (y : A.obj d)
    (a : y ⟶ (A.map f).toFunctor.obj y)
    (a' : (A.map b).toFunctor.obj y ⟶
      (A.map f').toFunctor.obj ((A.map b).toFunctor.obj y))
    (ha : (A.map b).toFunctor.map a ≫ (A.mapComp f b).inv.toNatTrans.app y ≫
      (A.map₂ θ).toNatTrans.app y ≫ (A.mapComp b f').hom.toNatTrans.app y = a')
    (β : (B.map f).toFunctor.obj ((q.app d).toFunctor.obj y) ⟶ (q.app d).toFunctor.obj y)
    (β' : B.map f' ⟶ 𝟙 (B.obj d'))
    (hβ : (B.mapComp f b).hom.toNatTrans.app ((q.app d).toFunctor.obj y) ≫
        (B.map b).toFunctor.map β =
      (B.map₂ θ).toNatTrans.app ((q.app d).toFunctor.obj y) ≫
        (B.mapComp b f').hom.toNatTrans.app ((q.app d).toFunctor.obj y) ≫
          β'.toNatTrans.app ((B.map b).toFunctor.obj ((q.app d).toFunctor.obj y))) :
    (q.naturality b).hom.toNatTrans.app y ≫
        (B.map b).toFunctor.map ((q.app d).toFunctor.map a ≫
          (q.naturality f).hom.toNatTrans.app y ≫ β) =
      ((q.app d').toFunctor.map a' ≫
        (q.naturality f').hom.toNatTrans.app ((A.map b).toFunctor.obj y) ≫
          β'.toNatTrans.app ((q.app d').toFunctor.obj ((A.map b).toFunctor.obj y))) ≫
        (q.naturality b).hom.toNatTrans.app y := by
  have h₁ := Pseudofunctor.StrongTrans.naturality_comp_hom_app q f b y
  have h₂ := Pseudofunctor.StrongTrans.naturality_comp_hom_app q b f' y
  have h₃ := congrArg (fun t => t.toNatTrans.app y) (q.naturality_naturality θ)
  have h₄ := (q.naturality b).hom.toNatTrans.naturality a
  have h₅ := β'.toNatTrans.naturality ((q.naturality b).hom.toNatTrans.app y)
  have ha' : (q.app d').toFunctor.map ((A.map b).toFunctor.map a) ≫
      (q.app d').toFunctor.map ((A.mapComp f b).inv.toNatTrans.app y) ≫
      (q.app d').toFunctor.map ((A.map₂ θ).toNatTrans.app y) ≫
      (q.app d').toFunctor.map ((A.mapComp b f').hom.toNatTrans.app y) =
      (q.app d').toFunctor.map a' := by
    rw [← ha]
    simp only [Functor.map_comp]
  have hm : (q.app d').toFunctor.map ((A.mapComp f b).inv.toNatTrans.app y) ≫
      (q.app d').toFunctor.map ((A.mapComp f b).hom.toNatTrans.app y) = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact (congrArg (q.app d').toFunctor.map
      ((Cat.Hom.toNatIso (A.mapComp f b)).inv_hom_id_app y)).trans (CategoryTheory.Functor.map_id _ _)
  have hn := (Cat.Hom.toNatIso (B.mapComp f b)).inv_hom_id_app ((q.app d).toFunctor.obj y)
  have hl := (Cat.Hom.toNatIso (B.mapComp b f')).inv_hom_id_app ((q.app d).toFunctor.obj y)
  rw [Functor.map_comp, Functor.map_comp]
  exact loop_chase h₁ h₂ h₃ h₄ h₅ ha' hβ hm hn hl

/-- The unit comparisons of a pseudofunctor on a locally discrete bicategory are compatible with
the composition comparisons on both sides of an arrow. -/
private theorem mapId_inv_pull {C : Type u} [Category.{v} C]
    (F : LocallyDiscrete C ⥤ᵖ Cat.{w, z}) {a b : LocallyDiscrete C} (t : a ⟶ b)
    {c₁ c₂ : a ⟶ b} (s₁ : 𝟙 a ≫ t ⟶ c₁) (s₂ : c₁ ⟶ c₂) (s₃ : c₂ ⟶ t ≫ 𝟙 b) (y : F.obj a) :
    (F.map t).toFunctor.map ((F.mapId a).inv.toNatTrans.app y) ≫
      ((F.mapComp (𝟙 a) t).inv.toNatTrans.app y ≫ (F.map₂ s₁).toNatTrans.app y) ≫
      (F.map₂ s₂).toNatTrans.app y ≫
      ((F.map₂ s₃).toNatTrans.app y ≫ (F.mapComp t (𝟙 b)).hom.toNatTrans.app y) =
    (F.mapId b).inv.toNatTrans.app ((F.map t).toFunctor.obj y) := by
  obtain rfl : c₁ = t := (LocallyDiscrete.eq_of_hom s₁).symm.trans (Category.id_comp t)
  obtain rfl : c₁ = c₂ := LocallyDiscrete.eq_of_hom s₂
  obtain rfl : s₁ = (λ_ c₁).hom := Subsingleton.elim _ _
  obtain rfl : s₂ = 𝟙 _ := Subsingleton.elim _ _
  obtain rfl : s₃ = (ρ_ c₁).inv := Subsingleton.elim _ _
  have h₁ : (F.map₂ (λ_ c₁).inv).toNatTrans.app y ≫ (F.map₂ (λ_ c₁).hom).toNatTrans.app y =
      𝟙 _ := by
    rw [← Cat.Hom₂.comp_app, ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id]
    rfl
  have h₂ : (F.map₂ (ρ_ c₁).inv).toNatTrans.app y ≫ (F.map₂ (ρ_ c₁).hom).toNatTrans.app y =
      𝟙 _ := by
    rw [← Cat.Hom₂.comp_app, ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id]
    rfl
  have h₃ : (F.map c₁).toFunctor.map ((F.mapId a).inv.toNatTrans.app y) ≫
      (F.map c₁).toFunctor.map ((F.mapId a).hom.toNatTrans.app y) = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact (congrArg (F.map c₁).toFunctor.map
      ((Cat.Hom.toNatIso (F.mapId a)).inv_hom_id_app y)).trans (CategoryTheory.Functor.map_id _ _)
  rw [Pseudofunctor.mapComp_id_left_inv_app, Pseudofunctor.mapComp_id_right_hom_app, F.map₂_id]
  simp only [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃]
  exact Category.id_comp _

private theorem mapId_hom_pull {C : Type u} [Category.{v} C]
    (F : LocallyDiscrete C ⥤ᵖ Cat.{w, z}) {a b : LocallyDiscrete C} (t : a ⟶ b)
    {c₁ c₂ : a ⟶ b} (s₁ : c₁ ⟶ 𝟙 a ≫ t) (s₂ : c₁ ⟶ c₂) (s₃ : c₂ ⟶ t ≫ 𝟙 b) (y : F.obj a) :
    ((F.map₂ s₁).toNatTrans.app y ≫ (F.mapComp (𝟙 a) t).hom.toNatTrans.app y) ≫
      (F.map t).toFunctor.map ((F.mapId a).hom.toNatTrans.app y) =
    (F.map₂ s₂).toNatTrans.app y ≫
      ((F.map₂ s₃).toNatTrans.app y ≫ (F.mapComp t (𝟙 b)).hom.toNatTrans.app y) ≫
      (F.mapId b).hom.toNatTrans.app ((F.map t).toFunctor.obj y) := by
  obtain rfl : c₁ = t := (LocallyDiscrete.eq_of_hom s₁).trans (Category.id_comp t)
  obtain rfl : c₁ = c₂ := LocallyDiscrete.eq_of_hom s₂
  obtain rfl : s₁ = (λ_ c₁).inv := Subsingleton.elim _ _
  obtain rfl : s₂ = 𝟙 _ := Subsingleton.elim _ _
  obtain rfl : s₃ = (ρ_ c₁).inv := Subsingleton.elim _ _
  have h₁ : (F.map₂ (λ_ c₁).inv).toNatTrans.app y ≫ (F.map₂ (λ_ c₁).hom).toNatTrans.app y =
      𝟙 _ := by
    rw [← Cat.Hom₂.comp_app, ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id]
    rfl
  have h₂ : (F.map₂ (ρ_ c₁).inv).toNatTrans.app y ≫ (F.map₂ (ρ_ c₁).hom).toNatTrans.app y =
      𝟙 _ := by
    rw [← Cat.Hom₂.comp_app, ← F.map₂_comp, Iso.inv_hom_id, F.map₂_id]
    rfl
  have h₃ : (F.map c₁).toFunctor.map ((F.mapId a).inv.toNatTrans.app y) ≫
      (F.map c₁).toFunctor.map ((F.mapId a).hom.toNatTrans.app y) = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact (congrArg (F.map c₁).toFunctor.map
      ((Cat.Hom.toNatIso (F.mapId a)).inv_hom_id_app y)).trans (CategoryTheory.Functor.map_id _ _)
  have h₄ : (F.mapId b).inv.toNatTrans.app ((F.map c₁).toFunctor.obj y) ≫
      (F.mapId b).hom.toNatTrans.app ((F.map c₁).toFunctor.obj y) = 𝟙 _ :=
    (Cat.Hom.toNatIso (F.mapId b)).inv_hom_id_app _
  rw [Pseudofunctor.mapComp_id_left_hom_app, Pseudofunctor.mapComp_id_right_hom_app, F.map₂_id]
  simp only [reassoc_of% h₁, reassoc_of% h₂, h₃, h₄]
  exact (Category.comp_id _).symm

/-- Naturality of the label isomorphism under pullback of the label and the point. -/
@[blueprint "trivial_action_label_iso_pullback"]
theorem trivialActionLabelIso_hom_pull {C : Type u} [Category.{v} C]
    (P : Cᵒᵖ ⥤ GrpCat.{r})
    (F Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (q : (trivialCoherentAction P F).action ⟶
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z)
    {U' U : C} (t : U' ⟶ U) (g : P.obj (op U)) (y : F.obj ⟨op U⟩) :
    (q.naturality ((show
          ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩).as ⟶
          ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U'⟩).as from
          ⟨t.op, 𝟙 _⟩).toLoc)).hom.toNatTrans.app y ≫
        (Z.map t.op.toLoc).toFunctor.map (trivialActionLabelIso P F Z q U g y).hom =
      (trivialActionLabelIso P F Z q U' (P.map t.op g) ((F.map t.op.toLoc).toFunctor.obj y)).hom ≫
        (q.naturality ((show
          ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩).as ⟶
          ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U'⟩).as from
          ⟨t.op, 𝟙 _⟩).toLoc)).hom.toNatTrans.app y := by
  let d := (P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩
  let d' := (P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U'⟩
  let f : d ⟶ d := (show d.as ⟶ d.as from ⟨𝟙 (op U), g⟩).toLoc
  let f' : d' ⟶ d' := (show d'.as ⟶ d'.as from ⟨𝟙 (op U'), P.map t.op g⟩).toLoc
  let b : d ⟶ d' := (show d.as ⟶ d'.as from ⟨t.op, 𝟙 _⟩).toLoc
  let c : d ⟶ d' := (show d.as ⟶ d'.as from ⟨t.op, P.map t.op g⟩).toLoc
  have h₁ : f ≫ b = c := by
    rw [← Quiver.Hom.comp_toLoc]
    congr 1
    refine CategoryTheory.Grothendieck.ext _ _ (Category.id_comp _) ?_
    simp only [CategoryTheory.Grothendieck.comp_fiber, CategoryTheory.Category.id_comp,
      CategoryTheory.Category.comp_id, eqToHom_refl]
    rfl
  have h₂ : b ≫ f' = c := by
    rw [← Quiver.Hom.comp_toLoc]
    congr 1
    refine CategoryTheory.Grothendieck.ext _ _ (Category.comp_id _) ?_
    simp
  rw [trivialActionLabelIso_hom, trivialActionLabelIso_hom]
  exact loop_naturality_pull q f b f' (eqToHom (h₁.trans h₂.symm)) y ((F.mapId ⟨op U⟩).inv.toNatTrans.app y)
    ((F.mapId ⟨op U'⟩).inv.toNatTrans.app ((F.map t.op.toLoc).toFunctor.obj y))
    (mapId_inv_pull F t.op.toLoc _ _ _ y)
    ((Z.mapId ⟨op U⟩).hom.toNatTrans.app _) (Z.mapId ⟨op U'⟩).hom
    (mapId_hom_pull Z t.op.toLoc _ _ _ _)

end HodgeAtoms.Stack
