module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

variable {t : ℕ} {Q : StackOver (Spec (CommRingCat.of K))}
  {q : StackOver.Hom Q
    (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))))
      (Over.mk (𝟙 (Spec (CommRingCat.of K)))))}
  {v d b : ℤ} {r₁ r₀ : ℕ}
  {D : EdidinGrahamRelativeMixedSpaces q} {h : EdidinGrahamChowComparisons q v d}


theorem shiftedChowFlatPullback {X Y : StackOver S} (hX : DM X) (hY : DM Y)
    (g : StackOver.Hom X Y) (flat : IsFlatMorphismDMStacks g.left) (s : ℕ)
    (pure : IsPureRelativeDimensionDMStacks g.left s) {i i' j j' : ℤ}
    (e : i = i') (f : i' + s = j') (c : i + s = j) (c' : j = j')
    (x : rationalChowGroup Y.X i) :
    rationalChowReindex (X := X.X) f
      (rationalChowFlatPullback hX hY g flat s pure i' (rationalChowReindex (X := Y.X) e x)) =
    rationalChowReindex (X := X.X) c'
      (rationalChowReindex (X := X.X) c (rationalChowFlatPullback hX hY g flat s pure i x)) := by
  subst i'
  subst j
  subst j'
  rfl


end HodgeAtoms.Stack
