module
public import HodgeAtoms.Nodes.Concepts.presheaf_polynomial_tower_resolution

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_sections
import Mathlib.CategoryTheory.Adjunction.Unique
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe w
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "vars(" A ")" =>
  (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
local notation "pair(" R ")" =>
  (Arrow.leftFunc ⋙ Under.forget R ⋙ forget CommRingCat).prod'
    (Arrow.rightFunc ⋙ Under.forget R ⋙ forget CommRingCat)
local notation "atPair(" i ")" =>
  (((evaluation _ (Type _)).obj i).prod ((evaluation _ (Type _)).obj i))

local notation "ev(" A "," i ")" => (Under.post (X := A) ((evaluation _ _).obj i)).mapArrow
local notation "res(" B "," j "," α ")" =>
  (Under.post (X := B) ((evaluation _ _).obj j) ⋙ Under.map α).mapArrow

/-- A square of section maps on a free stage commutes on both algebras
as soon as it commutes on their two families of variables. -/
theorem bigJFixed_stage_square {C D : Type w} [SmallCategory C] [SmallCategory D]
    (A : Cᵒᵖ ⥤ CommRingCat.{w}) (B : Dᵒᵖ ⥤ CommRingCat.{w})
    {L : (Cᵒᵖ ⥤ Type w) × (Cᵒᵖ ⥤ Type w) ⥤ Arrow (Under A)} (a : L ⊣ vars(A))
    (E : (Cᵒᵖ ⥤ Type w) × (Cᵒᵖ ⥤ Type w)) (Y : Arrow (Under B))
    {i i' : Cᵒᵖ} {j j' : Dᵒᵖ} (u : i ⟶ i') (v : j ⟶ j')
    (α : A.obj i ⟶ B.obj j) (β : A.obj i' ⟶ B.obj j')
    (sq : A.map u ≫ β = α ≫ B.map v) :
    let X := L.obj E
    ∀ (p : ev(A,i).obj X ⟶ res(B,j,α).obj Y)
      (q : ev(A,i').obj X ⟶ res(B,j',β).obj Y),
      let l := X.left.right.map u ≫ q.left.right
      let r := X.right.right.map u ≫ q.right.right
      let s := p.left.right ≫ Y.left.right.map v
      let t := p.right.right ≫ Y.right.right.map v
      (∀ x, l ((a.unit.app E).1.app i x) = s ((a.unit.app E).1.app i x)) →
      (∀ y, r ((a.unit.app E).2.app i y) = t ((a.unit.app E).2.app i y)) →
      l = s ∧ r = t := by
  intro X p q l r s t h k
  let Z := res(B,j',A.map u ≫ β).obj Y
  have left (P : Under A) (Q : Under B)
      (b : P.right.obj i' ⟶ Q.right.obj j') (hb : P.hom.app i' ≫ b = β ≫ Q.hom.app j') :
      P.hom.app i ≫ P.right.map u ≫ b = (A.map u ≫ β) ≫ Q.hom.app j' := by
    rw [← Category.assoc, ← P.hom.naturality, Category.assoc, hb, Category.assoc]
  have right (P : Under A) (Q : Under B)
      (b : P.right.obj i ⟶ Q.right.obj j) (hb : P.hom.app i ≫ b = α ≫ Q.hom.app j) :
      P.hom.app i ≫ b ≫ Q.right.map v = (A.map u ≫ β) ≫ Q.hom.app j' := by
    rw [← Category.assoc, hb, Category.assoc, ← Q.hom.naturality, sq, Category.assoc]
  let f : ev(A,i).obj X ⟶ Z := Arrow.homMk
    (Under.homMk l (left X.left Y.left _ (Under.w q.left)))
    (Under.homMk r (left X.right Y.right _ (Under.w q.right))) (by
      ext1
      have e : q.left.right ≫ Y.hom.right.app j' = X.hom.right.app i' ≫ q.right.right :=
        congrArg (fun z => z.right) q.w
      change (X.left.right.map u ≫ q.left.right) ≫ Y.hom.right.app j' =
        X.hom.right.app i ≫ X.right.right.map u ≫ q.right.right
      rw [Category.assoc,e,← Category.assoc,X.hom.right.naturality, Category.assoc])
  let g : ev(A,i).obj X ⟶ Z := Arrow.homMk
    (Under.homMk s (right X.left Y.left _ (Under.w p.left)))
    (Under.homMk t (right X.right Y.right _ (Under.w p.right))) (by
      ext1
      have e : p.left.right ≫ Y.hom.right.app j = X.hom.right.app i ≫ p.right.right :=
        congrArg (fun z => z.right) p.w
      change (p.left.right ≫ Y.left.right.map v) ≫ Y.hom.right.app j' =
        X.hom.right.app i ≫ p.right.right ≫ Y.right.right.map v
      rw [Category.assoc,Y.hom.right.naturality,← Category.assoc,e,Category.assoc])
  have he : f = g := bigJFixed_unit_sections A a E i
    (Prod.ext (by ext x; exact h x) (by ext x; exact k x))
  exact ⟨congrArg (fun z => z.left.right) he, congrArg (fun z => z.right.right) he⟩

end HodgeAtoms.Stack
