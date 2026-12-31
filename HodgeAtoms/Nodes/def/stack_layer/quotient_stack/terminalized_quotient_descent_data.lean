module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.CategoryTheory.Sites.Descent.DescentData

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- Given a descent datum for the slice quotient stack `[P/G]` along a family `U i ⟶ T`, this
predicate asserts that there is a descent datum for `[Q/G]` along the same family whose local
objects use the same torsors and the unique maps to the terminal object `Q`, and whose transition
morphisms are induced from those of the input datum by replacing `P` with `Q`, with the canonical
pullback isomorphisms inserted. -/
@[expose, blueprint "terminalized_quotient_descent_data"]
def TerminalizedQuotientDescentData
    (G P Q : Over S) [GrpObj G] [ModObj G P] [ModObj G Q]
    (hQ : IsTerminal Q) {T : Over S} {I : Type*} (U : I → Over S) (f : ∀ i, U i ⟶ T)
    (D : (quotientSlice G P).DescentData f) : Prop :=
  let terminalizeObj : {T : Over S} → QuotientStackObj G P T → QuotientStackObj G Q T :=
    fun {T} x =>
      { E := x.E
        π := x.π
        act := x.act
        isTorsor := x.isTorsor
        eps := hQ.from x.E
        isEquivariant := ⟨hQ.hom_ext _ _⟩ }
  let terminalizeHom {T : Over S} {x y : QuotientStackObj G P T} (g : x ⟶ y) :
      terminalizeObj x ⟶ terminalizeObj y :=
    { u := g.u
      overT := g.overT
      isIso := g.isIso
      equivariant := g.equivariant
      commutes := hQ.hom_ext _ _ }
  let terminalizeFunctor (T : Over S) : QuotientStackObj G P T ⥤ QuotientStackObj G Q T :=
    { obj := terminalizeObj
      map := fun g => terminalizeHom g
      map_id := by
        intro x
        apply QuotientStackHom.ext
        rfl
      map_comp := by
        intro x y z g₁ g₂
        apply QuotientStackHom.ext
        rfl }
  let terminalizePullbackIso {T T' : Over S} (t : T' ⟶ T) (x : QuotientStackObj G P T) :
      terminalizeObj ((QuotientStack.pullbackFunctor t).obj x) ≅
        (QuotientStack.pullbackFunctor t).obj (terminalizeObj x) :=
    eqToIso (by
      cases x
      simp [terminalizeObj, QuotientStack.pullbackFunctor, QuotientStack.pullbackObj])
  ∃ DQ : (quotientSlice G Q).DescentData f,
    ∃ hObj : ∀ i, DQ.obj i = terminalizeObj (D.obj i),
    ∀ (Y : Over S) (q : Y ⟶ T) (i₁ i₂ : I)
      (f₁ : Y ⟶ U i₁) (f₂ : Y ⟶ U i₂)
      (hf₁ : f₁ ≫ f i₁ = q) (hf₂ : f₂ ≫ f i₂ = q),
      DQ.hom q f₁ f₂ hf₁ hf₂ =
        ((quotientSlice G Q).map f₁.op.toLoc).toFunctor.map (eqToHom (hObj i₁)) ≫
        (terminalizePullbackIso f₁ (D.obj i₁)).inv ≫
        (terminalizeFunctor Y).map (D.hom q f₁ f₂ hf₁ hf₂) ≫
        (terminalizePullbackIso f₂ (D.obj i₂)).hom ≫
        ((quotientSlice G Q).map f₂.op.toLoc).toFunctor.map (eqToHom (hObj i₂).symm)

end HodgeAtoms.Stack
