module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import HodgeAtoms.Nodes.def.stack_layer.total_cartesian_square
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public noncomputable section
open CategoryTheory Opposite Pseudofunctor
open Pseudofunctor.CoGrothendieck (map ι)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u v w w'
variable {C : Type u} [Category.{v} C]
  {F G U V : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}}

set_option backward.isDefEq.respectTransparency false in
/-- A vertical isomorphism of total functors that is trivial on the unit and multiplicative on the three faces induces an invertible modification satisfying the corresponding whiskered unit and cocycle equalities. -/
theorem frameTotalLift (α β : F ⟶ G) (e : U ⟶ F) (m r b : V ⟶ F)
    (hu : e.vcomp α = e.vcomp β) (h₁ : m.vcomp α = r.vcomp α)
    (h₂ : r.vcomp β = b.vcomp α) (h₃ : b.vcomp β = m.vcomp β)
    (η : map α ≅ map β) (hv : ∀ x, (η.hom.app x).base = 𝟙 x.base)
    (unit : ∀ x : U.CoGrothendieck, η.hom.app ((map e).obj x) =
      eqToHom (congrArg (fun k : U ⟶ G => (map k).obj x) hu))
    (mul : ∀ x : V.CoGrothendieck, η.hom.app ((map m).obj x) =
      eqToHom (congrArg (fun k : V ⟶ G => (map k).obj x) h₁) ≫
      η.hom.app ((map r).obj x) ≫
      eqToHom (congrArg (fun k : V ⟶ G => (map k).obj x) h₂) ≫
      η.hom.app ((map b).obj x) ≫
      eqToHom (congrArg (fun k : V ⟶ G => (map k).obj x) h₃)) :
    ∃ i : α ≅ β, StrongTrans.whiskerLeft e i.hom = eqToHom (C := U ⟶ G) hu ∧
      StrongTrans.whiskerLeft m i.hom =
        eqToHom (C := V ⟶ G) h₁ ≫ StrongTrans.whiskerLeft r i.hom ≫
        eqToHom (C := V ⟶ G) h₂ ≫ StrongTrans.whiskerLeft b i.hom ≫
        eqToHom (C := V ⟶ G) h₃ := by
  obtain ⟨i, hi⟩ := Stack.exists_strongTransIso_of_total α β η hv
  let E (A : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,w'}) (x : A.CoGrothendieck) : (A ⟶ G) ⥤ G.CoGrothendieck :=
    { obj := fun k => (map k).obj x
      map := fun f => (ι G x.base).map ((f.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)
      map_id := fun k => (ι G x.base).map_id ((k.app ⟨op x.base⟩).toFunctor.obj x.fiber)
      map_comp := fun f g => (ι G x.base).map_comp
        ((f.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)
        ((g.as.app ⟨op x.base⟩).toNatTrans.app x.fiber) }
  have det (A : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,w'}) {p q : A ⟶ G} (f g : p ⟶ q)
      (h : ∀ x, (E A x).map f = (E A x).map g) : f = g := by
    ext T y
    exact (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := G)
      T.as.unop).map_injective (h ⟨T.as.unop, y⟩)
  have hw (A : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,w'}) (x : A.CoGrothendieck) (l : A ⟶ F) :
      (E A x).map (StrongTrans.whiskerLeft l i.hom) = η.hom.app ((map l).obj x) :=
    hi x.base ((l.app ⟨op x.base⟩).toFunctor.obj x.fiber)
  refine ⟨i, det U _ _ (fun x => ?_), det V _ _ (fun x => ?_)⟩
  · rw [hw, eqToHom_map]
    exact unit x
  · simp only [Functor.map_comp, hw, eqToHom_map]
    exact mul x

end HodgeAtoms
