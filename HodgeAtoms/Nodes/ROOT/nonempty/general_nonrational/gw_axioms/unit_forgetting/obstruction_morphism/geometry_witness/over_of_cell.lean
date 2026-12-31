module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Given a morphism `a : M ⟶ B` of stacks over `S`, a morphism `π : C ⟶ B` over `S`, and a
morphism `d : M.X ⟶ C.X` of the underlying stacks in groupoids whose composite with `π.left` is
isomorphic to `a.left`, there is a morphism `M ⟶ C` over `S` with underlying morphism `d`. -/
theorem forgettingRightLeg_over {S : Scheme.{0}} {M C B : StackOver S}
    (a : StackOver.Hom M B) (π : StackOver.Hom C B)
    (d : StackInGroupoids.Hom M.X C.X)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := B.X.toSchPseudofunctor))
      a.left (d ≫ π.left)) :
    ∃ d' : StackOver.Hom M C, d'.left = d := by
  have hw : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (a.left ≫ B.toBase) ((d ≫ π.left) ≫ B.toBase) :=
    Bicategory.whiskerRightIso (a := M.X.toSchPseudofunctor)
      (b := B.X.toSchPseudofunctor)
      (c := (schemeStack S).toSchPseudofunctor)
      (f := a.left) (g := d ≫ π.left) e B.toBase
  have he : a.left ≫ B.toBase = (d ≫ π.left) ≫ B.toBase :=
    HodgeAtoms.hom_schemeStack_eq_of_iso hw
  have hπ : π.left ≫ B.toBase = C.toBase := by
    simpa only [StackOver.toOver, CategoryTheory.Over.mk_hom] using Over.w π
  have ha : a.left ≫ B.toBase = M.toBase := by
    simpa only [StackOver.toOver, CategoryTheory.Over.mk_hom] using Over.w a
  let d₀ : M.X ⟶ C.X := d
  have hd : d₀ ≫ C.toBase = M.toBase :=
    (congrArg (fun x => d₀ ≫ x) hπ.symm).trans
      (((Category.assoc (obj := StackInGroupoids) d₀ π.left B.toBase).symm).trans
        (he.symm.trans ha))
  exact ⟨Over.homMk d₀ hd, rfl⟩

end HodgeAtoms.Stack
