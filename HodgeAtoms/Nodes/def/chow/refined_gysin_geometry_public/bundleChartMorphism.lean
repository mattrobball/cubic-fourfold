module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u




/-- The scheme morphism `S ⟶ Spec_U(Sym (E|_U)^∨)` classified by the universal section of a
stack vector bundle `V` at a test-scheme point `y` of `V.total` lying over a test point `u` of
the base stack via `a : (map V.proj).obj y ⟶ u`. -/
def bundleChartMorphism {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X} {d : ℕ}
    {E : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d E)
    {u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
    {y : Pseudofunctor.CoGrothendieck V.total.toSchPseudofunctor}
    (a : (Pseudofunctor.CoGrothendieck.map V.proj).obj y ⟶ u) :
    Over.mk a.base ⟶
      (MorphismProperty.Over.forget _ _ u.base).obj
        ((totalSpaceScheme u.base).obj (E.pullback u)) :=
  let w : Over u := Over.mk a
  let q : Over u.base := Over.mk a.base
  let s := (E.pullbackIso u).hom.app (op w) (V.universal.1 (op y))
  let M := (Scheme.Modules.pullback q.hom).obj (E.pullback u).obj
  (totalSpaceHomEquiv (E.pullback u) q).symm ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M).symm s)




end HodgeAtoms.Stack
