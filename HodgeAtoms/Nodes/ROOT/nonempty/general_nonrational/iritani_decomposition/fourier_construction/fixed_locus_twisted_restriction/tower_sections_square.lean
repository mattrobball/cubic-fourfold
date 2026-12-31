module
public import HodgeAtoms.Nodes.Concepts.presheaf_polynomial_tower_resolution

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_square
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

/-- The recursively lifted section maps are natural in the objects of
both sites, provided the original maps and coefficient maps are natural. -/
theorem bigJFixed_tower_square {C D : Type w} [SmallCategory C] [SmallCategory D]
    (A : Cᵒᵖ ⥤ CommRingCat.{w}) (B : Dᵒᵖ ⥤ CommRingCat.{w})
    {L : (Cᵒᵖ ⥤ Type w) × (Cᵒᵖ ⥤ Type w) ⥤ Arrow (Under A)} (a : L ⊣ vars(A))
    {M : (Dᵒᵖ ⥤ Type w) × (Dᵒᵖ ⥤ Type w) ⥤ Arrow (Under B)} (b : M ⊣ vars(B))
    (X : Arrow (Under A)) (Y : Arrow (Under B))
    {i i' : Cᵒᵖ} {j j' : Dᵒᵖ} (u : i ⟶ i') (v : j ⟶ j')
    (α : A.obj i ⟶ B.obj j) (β : A.obj i' ⟶ B.obj j')
    (sq : A.map u ≫ β = α ≫ B.map v) :
    let P := fun n => (a.toComonad.resolutionStage n).obj X
    let Q := fun n => (b.toComonad.resolutionStage n).obj Y
    ∀ (p : ∀ n, ev(A,i).obj (P n) ⟶ res(B,j,α).obj (Q n))
      (q : ∀ n, ev(A,i').obj (P n) ⟶ res(B,j',β).obj (Q n)),
      let l := fun n => a.unit.app (vars(A).obj (P n))
      let r := fun n => b.unit.app (vars(B).obj (Q n))
      (∀ n, atPair(i).map (l n) ≫ pair(A.obj i).map (p (n+1)) =
        pair(A.obj i).map (p n) ≫ atPair(j).map (r n)) →
      (∀ n, atPair(i').map (l n) ≫ pair(A.obj i').map (q (n+1)) =
        pair(A.obj i').map (q n) ≫ atPair(j').map (r n)) →
      let good := fun n =>
        (P n).left.right.map u ≫ (q n).left.right = (p n).left.right ≫ (Q n).left.right.map v ∧
        (P n).right.right.map u ≫ (q n).right.right = (p n).right.right ≫ (Q n).right.right.map v
      good 0 → ∀ n, good n := by
  intro P Q p q l r hp hq good base n
  induction n with
  | zero => exact base
  | succ n ih =>
    apply bigJFixed_stage_square A B a (vars(A).obj (P n)) (Q (n+1)) u v α β sq
      (p (n+1)) (q (n+1))
    · intro x
      let z := (P n).left.right.map u x
      let y := (p n).left.right x
      have hu : (P (n+1)).left.right.map u ((l n).1.app i x) = (l n).1.app i' z :=
        congrArg (fun h => h x) ((l n).1.naturality u).symm
      have hv : (Q (n+1)).left.right.map v ((r n).1.app j y) =
          (r n).1.app j' ((Q n).left.right.map v y) :=
        congrArg (fun h => h y) ((r n).1.naturality v).symm
      have ha : (p (n+1)).left.right ((l n).1.app i x) = (r n).1.app j y :=
        congrArg (fun h => h.1 x) (hp n)
      have hb : (q (n+1)).left.right ((l n).1.app i' z) = (r n).1.app j' ((q n).left.right z) :=
        congrArg (fun h => h.1 z) (hq n)
      have he : (q n).left.right z = (Q n).left.right.map v y := congrArg (fun h => h x) ih.1
      exact (congrArg (fun w => (q (n+1)).left.right w) hu).trans
        (hb.trans ((congrArg (fun w => (r n).1.app j' w) he).trans
          (hv.symm.trans (congrArg (fun w => (Q (n+1)).left.right.map v w) ha.symm))))
    · intro x
      let z := (P n).right.right.map u x
      let y := (p n).right.right x
      have hu : (P (n+1)).right.right.map u ((l n).2.app i x) = (l n).2.app i' z :=
        congrArg (fun h => h x) ((l n).2.naturality u).symm
      have hv : (Q (n+1)).right.right.map v ((r n).2.app j y) =
          (r n).2.app j' ((Q n).right.right.map v y) :=
        congrArg (fun h => h y) ((r n).2.naturality v).symm
      have ha : (p (n+1)).right.right ((l n).2.app i x) = (r n).2.app j y :=
        congrArg (fun h => h.2 x) (hp n)
      have hb : (q (n+1)).right.right ((l n).2.app i' z) = (r n).2.app j' ((q n).right.right z) :=
        congrArg (fun h => h.2 z) (hq n)
      have he : (q n).right.right z = (Q n).right.right.map v y := congrArg (fun h => h x) ih.2
      exact (congrArg (fun w => (q (n+1)).right.right w) hu).trans
        (hb.trans ((congrArg (fun w => (r n).2.app j' w) he).trans
          (hv.symm.trans (congrArg (fun w => (Q (n+1)).right.right.map v w) ha.symm))))

end HodgeAtoms.Stack
