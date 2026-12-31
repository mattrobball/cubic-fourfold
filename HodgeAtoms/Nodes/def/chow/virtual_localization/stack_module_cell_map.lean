module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {W F Z X : StackInGroupoids.{u}}
    (pW : W.toSchPseudofunctor ⟶ F.toSchPseudofunctor)
    (f : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (w : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (pZ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (cell : pW ≫ f ≅ w ≫ pZ)

/-- The components of the cell of a square are natural. -/
theorem squareCellComponent_naturality
    {y' y : Pseudofunctor.CoGrothendieck W.toSchPseudofunctor} (k : y' ⟶ y) :
    (Pseudofunctor.CoGrothendieck.map f).map ((Pseudofunctor.CoGrothendieck.map pW).map k) ≫
        squareCellComponent pW f w pZ cell y =
      squareCellComponent pW f w pZ cell y' ≫
        (Pseudofunctor.CoGrothendieck.map pZ).map ((Pseudofunctor.CoGrothendieck.map w).map k) := by
  have h1 := (Pseudofunctor.CoGrothendieck.mapCompIso pW f).inv.naturality k
  have h2 := totalModificationComponent_naturality cell k
  have h3 := (Pseudofunctor.CoGrothendieck.mapCompIso w pZ).hom.naturality k
  simp only [Functor.comp_map] at h1 h3
  unfold squareCellComponent
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc, ← Category.assoc,
    Category.assoc _ _ (totalModificationComponent cell y).hom, h2]
  simp only [Category.assoc, h3]

/-- Let `D` be a finite locally free module on `X`. A map from the pullback of `D` along `w` and
`pZ` to its pullback along `pW` and `f` is the one given by the invertible modification of the
square if it restricts sections of `D` along the components of the modification. -/
@[blueprint "is_stack_module_cell_map"]
def IsStackModuleCellMap (D : StackFiniteLocallyFreeModule X)
    (t : (stackFiniteLocallyFree_pullback w (stackFiniteLocallyFree_pullback pZ D)).carrier ⟶
      (stackFiniteLocallyFree_pullback pW (stackFiniteLocallyFree_pullback f D)).carrier) : Prop :=
  ∀ (y : Pseudofunctor.CoGrothendieck W.toSchPseudofunctor)
    (x : D.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map pZ).obj
      ((Pseudofunctor.CoGrothendieck.map w).obj y)))),
    (show D.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map f).obj
        ((Pseudofunctor.CoGrothendieck.map pW).obj y))) from
      (t.val.app (op y)).hom x) =
    (D.carrier.val.map (squareCellComponent pW f w pZ cell y).op).hom x

/-- Unfolding of `IsStackModuleCellMap` to its pointwise section condition. -/
theorem isStackModuleCellMap_iff (D : StackFiniteLocallyFreeModule X)
    (t : (stackFiniteLocallyFree_pullback w (stackFiniteLocallyFree_pullback pZ D)).carrier ⟶
      (stackFiniteLocallyFree_pullback pW (stackFiniteLocallyFree_pullback f D)).carrier) :
    IsStackModuleCellMap pW f w pZ cell D t ↔
    ∀ (y : Pseudofunctor.CoGrothendieck W.toSchPseudofunctor)
      (x : D.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map pZ).obj
        ((Pseudofunctor.CoGrothendieck.map w).obj y)))),
      (show D.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map f).obj
          ((Pseudofunctor.CoGrothendieck.map pW).obj y))) from
        (t.val.app (op y)).hom x) =
      (D.carrier.val.map (squareCellComponent pW f w pZ cell y).op).hom x :=
  Iff.rfl

end HodgeAtoms.Stack
