module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square

/-!
# The square of a chart of a quotient stack, with its base components

The chart of a realized cone is a square of total categories, assembled from the equivalence of the
ambient stack with a quotient stack, a change of site, and the trivial-torsor charts. This file
assembles such a square from abstract functors and computes its base components.
-/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (forget map mapCompIso)

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- The arrows of the square: the middle comparison cancels by naturality. -/
private theorem comp_square_law {Z : Type*} [Category* Z] {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ v : Z}
    (t : a₀ ⟶ a₁) (f : a₁ ⟶ a₂) (k : a₂ ⟶ a₃) (e₁ : a₃ ⟶ b₂) (e₂ : b₂ ⟶ v)
    (s₁ : a₁ ⟶ b₁) (s₂ : a₂ ⟶ b₂) (m : b₁ ⟶ b₂) (h : b₁ ⟶ b₃) (r : b₃ ⟶ v)
    (n : a₀ ⟶ b₀) (c : b₀ ⟶ b₃) (hk : k ≫ e₁ = s₂) (hf : f ≫ s₂ = s₁ ≫ m)
    (hm : m ≫ e₂ = h ≫ r) (ht : t ≫ s₁ ≫ h = n ≫ c) :
    (t ≫ f ≫ k) ≫ e₁ ≫ e₂ = n ≫ c ≫ r := by
  have h₁ : k ≫ e₁ ≫ e₂ = s₂ ≫ e₂ := by rw [← Category.assoc, hk]
  have h₂ : f ≫ s₂ ≫ e₂ = s₁ ≫ h ≫ r := by
    rw [← Category.assoc, hf, Category.assoc, hm]
  rw [Category.assoc, Category.assoc, h₁, h₂, ← Category.assoc n, ← ht, Category.assoc,
    Category.assoc]

/-- A square of total categories made of a comparison `τ` of an equivalence with a change of site
`Φ`, a commuting square over the first site and a square of charts has base components which are
the composite of the base components of the parts. -/
theorem exists_total_square {T W E X Z : Type*} [Category* T] [Category* W] [Category* E]
    [Category* X] [Category* Z] {H : X ⥤ Z}
    {Q S : LocallyDiscrete Xᵒᵖ ⥤ᵖ Cat} {Q' S' P : LocallyDiscrete Zᵒᵖ ⥤ᵖ Cat}
    {q : T ⥤ W} {w : W ⥤ E} {m : E ⥤ P.CoGrothendieck} {ε : W ⥤ Q.CoGrothendieck}
    {Φ : Q.CoGrothendieck ⥤ Q'.CoGrothendieck} {γ : Q' ⟶ P} {χ : S ⟶ Q} {χ' : S' ⟶ Q'}
    {s : T ⥤ S.CoGrothendieck} {s' : S.CoGrothendieck ⥤ S'.CoGrothendieck}
    (τ : w ⋙ m ≅ ε ⋙ Φ ⋙ map γ) (comm : q ⋙ ε ≅ s ⋙ map χ) (κ : map χ ⋙ Φ ≅ s' ⋙ map χ')
    (β : Φ ⋙ forget Q' ≅ forget Q ⋙ H) (hs' : s' ⋙ forget S' = forget S ⋙ H)
    (hκ : ∀ z, (κ.hom.app z).base ≫ eqToHom (Functor.congr_obj hs' z) =
      β.hom.app ((map χ).obj z))
    {A : W ⥤ X} {B : T ⥤ X} (hs : s ⋙ forget S = B) (hε : ε ⋙ forget Q ≅ A)
    (tri : ∀ y, A.obj (q.obj y) ⟶ B.obj y)
    (hcomm : ∀ y, (forget Q).map (comm.hom.app y) ≫ eqToHom (Functor.congr_obj hs y) =
      hε.hom.app (q.obj y) ≫ tri y)
    {p : E ⥤ Z} (hm : m ⋙ forget P ≅ p) (cell : ∀ a, p.obj (w.obj a) ⟶ H.obj (A.obj a))
    (hτ : ∀ a, (τ.hom.app a).base ≫ β.hom.app (ε.obj a) ≫ H.map (hε.hom.app a) =
      hm.hom.app (w.obj a) ≫ cell a)
    (hs'' : (s ⋙ s') ⋙ forget S' = B ⋙ H) :
    ∃ square : (q ⋙ w) ⋙ m ≅ (s ⋙ s') ⋙ map χ' ⋙ map γ, ∀ y,
      (square.hom.app y).base ≫ eqToHom (Functor.congr_obj hs'' y) =
        hm.hom.app (w.obj (q.obj y)) ≫ cell (q.obj y) ≫ H.map (tri y) := by
  let i₁ : (q ⋙ w) ⋙ m ≅ (q ⋙ ε) ⋙ Φ ⋙ map γ := Functor.isoWhiskerLeft q τ
  let i₂ : (q ⋙ ε) ⋙ Φ ⋙ map γ ≅ s ⋙ (map χ ⋙ Φ) ⋙ map γ :=
    Functor.isoWhiskerRight comm (Φ ⋙ map γ)
  let i₃ : s ⋙ (map χ ⋙ Φ) ⋙ map γ ≅ (s ⋙ s') ⋙ map χ' ⋙ map γ :=
    Functor.isoWhiskerLeft s (Functor.isoWhiskerRight κ (map γ))
  refine ⟨i₁ ≪≫ i₂ ≪≫ i₃, fun y => ?_⟩
  have he : eqToHom (Functor.congr_obj hs'' y) = eqToHom (Functor.congr_obj hs' (s.obj y)) ≫
      H.map (eqToHom (Functor.congr_obj hs y)) := by
    rw [eqToHom_map]
    exact (eqToHom_trans _ _).symm
  have hβ : (Φ.map (comm.hom.app y)).base ≫ β.hom.app ((map χ).obj (s.obj y)) =
      β.hom.app (ε.obj (q.obj y)) ≫ H.map ((forget Q).map (comm.hom.app y)) :=
    β.hom.naturality (comm.hom.app y)
  have hc : H.map ((forget Q).map (comm.hom.app y)) ≫
      H.map (eqToHom (Functor.congr_obj hs y)) =
        H.map (hε.hom.app (q.obj y)) ≫ H.map (tri y) :=
    (H.map_comp _ _).symm.trans ((congrArg H.map (hcomm y)).trans (H.map_comp _ _))
  refine (congrArg (((i₁ ≪≫ i₂ ≪≫ i₃).hom.app y).base ≫ ·) he).trans ?_
  exact comp_square_law (τ.hom.app (q.obj y)).base (Φ.map (comm.hom.app y)).base
    (κ.hom.app (s.obj y)).base _ _ _ _ _ _ _ _ _ (hκ (s.obj y)) hβ hc (hτ (q.obj y))

section

universe w w'

variable {C : Type*} [Category* C] {V W E M X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}}

/-- The functor on total categories of a composite, on arrows. -/
private theorem map_comp_map (α : V ⟶ W) (β : W ⟶ X) {x y : V.CoGrothendieck} (f : x ⟶ y) :
    (map (α ≫ β)).map f = (map β).map ((map α).map f) :=
  (Category.comp_id _).symm.trans
    (((mapCompIso α β).hom.naturality f).trans (Category.id_comp _))

/-- A triangle pasted with a square of strong transformations, with the components of the pasted
two-cell on total categories. -/
theorem exists_total_triangle (q : V ⟶ W) (w : W ⟶ E) (p : E ⟶ M) (pW : W ⟶ X) (g : X ⟶ M)
    (π : V ⟶ X) (cell : w ≫ p ≅ pW ≫ g) (tri : q ≫ pW ≅ π) :
    ∃ θ : (q ≫ w) ≫ p ≅ π ≫ g, ∀ y, (totalModificationComponent θ y).hom =
      (totalModificationComponent cell ((map q).obj y)).hom ≫
        (map g).map (totalModificationComponent tri y).hom := by
  let c (y : V.CoGrothendieck) : (map ((q ≫ w) ≫ p)).obj y ≅ (map (π ≫ g)).obj y :=
    totalModificationComponent cell ((map q).obj y) ≪≫
      (map g).mapIso (totalModificationComponent tri y)
  have hc {x y : V.CoGrothendieck} (f : x ⟶ y) :
      (map ((q ≫ w) ≫ p)).map f ≫ (c y).hom = (c x).hom ≫ (map (π ≫ g)).map f := by
    have h₁ : (map ((q ≫ w) ≫ p)).map f = (map (w ≫ p)).map ((map q).map f) :=
      (map_comp_map (q ≫ w) p f).trans ((congrArg (map p).map (map_comp_map q w f)).trans
        (map_comp_map w p ((map q).map f)).symm)
    have h₂ : (map (pW ≫ g)).map ((map q).map f) = (map g).map ((map (q ≫ pW)).map f) :=
      (map_comp_map pW g ((map q).map f)).trans
        (congrArg (map g).map (map_comp_map q pW f).symm)
    have h₃ := totalModificationComponent_naturality cell ((map q).map f)
    have h₄ : (map g).map ((map (q ≫ pW)).map f) ≫
        (map g).map (totalModificationComponent tri y).hom =
          (map g).map (totalModificationComponent tri x).hom ≫ (map (π ≫ g)).map f :=
      ((map g).map_comp _ _).symm.trans ((congrArg (map g).map
        (totalModificationComponent_naturality tri f)).trans (((map g).map_comp _ _).trans
          (congrArg ((map g).map (totalModificationComponent tri x).hom ≫ ·)
            (map_comp_map π g f).symm)))
    refine (congrArg (· ≫ (c y).hom) h₁).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ (map g).map (totalModificationComponent tri y).hom) h₃).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((totalModificationComponent cell ((map q).obj x)).hom ≫ ·)
      ((congrArg (· ≫ (map g).map (totalModificationComponent tri y).hom) h₂).trans h₄)).trans ?_
    exact (Category.assoc _ _ _).symm
  obtain ⟨θ, hθ⟩ := exists_strongTransIso_of_total ((q ≫ w) ≫ p) (π ≫ g)
    (NatIso.ofComponents c hc) (fun x => by
      have h₁ : (totalModificationComponent cell ((map q).obj x)).hom.base = 𝟙 x.base := by
        rw [totalModificationComponent_hom]
        rfl
      have h₂ : (totalModificationComponent tri x).hom.base = 𝟙 x.base := by
        rw [totalModificationComponent_hom]
        rfl
      exact (congrArg₂ (fun a b : x.base ⟶ x.base => a ≫ b) h₁ h₂).trans (Category.comp_id _))
  exact ⟨θ, fun y => (totalModificationComponent_hom θ y).trans (hθ y.base y.fiber)⟩

/-- The square of a chart of a quotient stack: the bundle `V` maps to the ambient stack `W`, which is
identified over `g` with a stack `E` over `M`. The square of total categories exists, and its base
components are the ones of the model of `E` followed by the pasted two-cell. -/
theorem exists_chart_total_square {q : V ⟶ W} {w : W ⟶ E} {p : E ⟶ M} {pW : W ⟶ X} {g : X ⟶ M}
    {π : V ⟶ X} (cell : w ≫ p ≅ pW ≫ g) (tri : q ≫ pW ≅ π)
    {Z : Type*} [Category* Z] {bc : M.CoGrothendieck ⥤ Z}
    {Q S : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat} {Q' S' P : LocallyDiscrete Zᵒᵖ ⥤ᵖ Cat}
    {m : E.CoGrothendieck ⥤ P.CoGrothendieck} {ε : W.CoGrothendieck ⥤ Q.CoGrothendieck}
    {Φ : Q.CoGrothendieck ⥤ Q'.CoGrothendieck} {γ : Q' ⟶ P} {χ : S ⟶ Q} {χ' : S' ⟶ Q'}
    {s : V.CoGrothendieck ⥤ S.CoGrothendieck} {s' : S.CoGrothendieck ⥤ S'.CoGrothendieck}
    (τ : map w ⋙ m ≅ ε ⋙ Φ ⋙ map γ) (comm : map q ⋙ ε ≅ s ⋙ map χ)
    (κ : map χ ⋙ Φ ≅ s' ⋙ map χ') (β : Φ ⋙ forget Q' ≅ forget Q ⋙ map g ⋙ bc)
    (hs' : s' ⋙ forget S' = forget S ⋙ map g ⋙ bc)
    (hκ : ∀ z, (κ.hom.app z).base ≫ eqToHom (Functor.congr_obj hs' z) =
      β.hom.app ((map χ).obj z))
    (hs : s ⋙ forget S = map π) (hε : ε ⋙ forget Q ≅ map pW)
    (hcomm : ∀ y, (forget Q).map (comm.hom.app y) ≫ eqToHom (Functor.congr_obj hs y) =
      hε.hom.app ((map q).obj y) ≫ (totalModificationComponent tri y).hom)
    (hm : m ⋙ forget P ≅ map p ⋙ bc)
    (hτ : ∀ a, (τ.hom.app a).base ≫ β.hom.app (ε.obj a) ≫ (map g ⋙ bc).map (hε.hom.app a) =
      hm.hom.app ((map w).obj a) ≫ bc.map (totalModificationComponent cell a).hom) :
    ∃ (hOver : (q ≫ w) ≫ p ≅ π ≫ g) (hSource : (s ⋙ s') ⋙ forget S' = map (π ≫ g) ⋙ bc)
      (square : map (q ≫ w) ⋙ m ≅ (s ⋙ s') ⋙ map χ' ⋙ map γ), ∀ y,
      (square.hom.app y).base ≫ eqToHom (Functor.congr_obj hSource y) =
        hm.hom.app ((map (q ≫ w)).obj y) ≫ bc.map (totalModificationComponent hOver y).hom := by
  obtain ⟨θ, hθ⟩ := exists_total_triangle q w p pW g π cell tri
  have hs₁ : (s ⋙ s') ⋙ forget S' = map π ⋙ map g ⋙ bc :=
    (congrArg (s ⋙ ·) hs').trans (congrArg (· ⋙ map g ⋙ bc) hs)
  have hs₂ : (s ⋙ s') ⋙ forget S' = map (π ≫ g) ⋙ bc :=
    hs₁.trans (congrArg (· ⋙ bc) (Pseudofunctor.CoGrothendieck.map_comp_eq π g).symm)
  obtain ⟨sq, hsq⟩ := exists_total_square (q := map q) (w := map w) (A := map pW)
    (p := map p ⋙ bc) τ comm κ β hs' hκ hs hε (fun y => (totalModificationComponent tri y).hom)
    hcomm hm (fun a => bc.map (totalModificationComponent cell a).hom) hτ hs₁
  refine ⟨θ, hs₂, Functor.isoWhiskerRight (mapCompIso q w) m ≪≫ sq, fun y => ?_⟩
  have h₁ : ((Functor.isoWhiskerRight (mapCompIso q w) m ≪≫ sq).hom.app y).base =
      (sq.hom.app y).base := by
    have h : m.map ((mapCompIso q w).hom.app y) = 𝟙 _ := m.map_id _
    exact congrArg Pseudofunctor.CoGrothendieck.Hom.base
      ((congrArg (· ≫ sq.hom.app y) h).trans (Category.id_comp _))
  refine (congrArg (· ≫ eqToHom (Functor.congr_obj hs₂ y)) h₁).trans ((hsq y).trans ?_)
  refine congrArg (hm.hom.app ((map (q ≫ w)).obj y) ≫ ·) ?_
  exact (bc.map_comp _ _).symm.trans (congrArg bc.map (hθ y).symm)

end

end HodgeAtoms.Stack
