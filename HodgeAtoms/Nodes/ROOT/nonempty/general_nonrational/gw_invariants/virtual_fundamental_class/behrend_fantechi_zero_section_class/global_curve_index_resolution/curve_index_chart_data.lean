module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

local notation "Cell(" A "," B ";" u "," v ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A)
    (G := StackInGroupoids.toSchPseudofunctor B)) u v

/-- For `f : U → X` and a scheme `T` over `X` via `t`, the data `(D, p, q, α)` present the
2-fibre product `U ×_X T`: there is a 2-cartesian square for `f` and `t` whose apex is the
scheme stack `schemeStack D`, whose projections are `q` and the induced stack morphism
`schemeStackMap p`, and whose 2-cell is `α : f ∘ q ≅ t ∘ p`. -/
def curveChartPresents {U X : StackInGroupoids.{0}} (f : StackInGroupoids.Hom U X)
    {D T : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack T) X) (p : D ⟶ T)
    (q : StackInGroupoids.Hom (schemeStack D) U)
    (α : Cell(schemeStack D,X; q.vcomp f,(schemeStackMap p).vcomp t)) : Prop :=
  ∃ C : TwoCartesianSquare f t,
    C.apex = (schemeStack D).toSchPseudofunctor ∧
      HEq C.fst q ∧ HEq C.snd (schemeStackMap p) ∧ HEq C.comm α



end HodgeAtoms.Stack
