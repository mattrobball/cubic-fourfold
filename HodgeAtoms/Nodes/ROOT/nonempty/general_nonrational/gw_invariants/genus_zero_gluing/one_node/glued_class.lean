module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_theory
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- **The virtual class of the maps from the glued curves, over the curves of the two pieces.** Let `Q`
carry stable maps `x`, `y` and `g` to `Y`. Let `D` be the product of the stacks of prestable curves of the
two pieces and `q : Q ⟶ D` the two curves of `x` and `y`. The class `c` is the Behrend–Fantechi class of
an obstruction theory on `q` whose complex is the pullback along `g` of the obstruction complex of the
stable maps. -/
structure IsGluedVirtualClass {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ}
    {Q : StackOver (Spec (.of ℂ))} (x : StackOver.Hom Q M(Y,n₁,β₁)) (y : StackOver.Hom Q M(Y,n₂,β₂))
    (g : StackOver.Hom Q M(Y,k,β)) {m : ℤ} (c : rationalChowGroup Q.X m) : Prop where
  exists_theory : ∃ (T₁ : PrestableTheory Y n₁ β₁) (T₂ : PrestableTheory Y n₂ β₂) (T : PrestableTheory Y k β)
    (D : StackOver (Spec (.of ℂ))) (b : ℤ) (hD : SmoothAlgebraicStackOfDimension D b)
    (a₁ : StackOver.Hom D T₁.base) (a₂ : StackOver.Hom D T₂.base)
    (_ : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (hQ : IsSeparatedDMFiniteType Q) (q : StackOver.Hom Q D)
    (_ : Nonempty (Cell(Q.X, T₁.B; q.left.vcomp a₁.left, x.left.vcomp T₁.p)))
    (_ : Nonempty (Cell(Q.X, T₂.B; q.left.vcomp a₂.left, y.left.vcomp T₂.p)))
    (E : RelativePerfectObstructionTheory (X := Q.X) (Y := D.X) q.left hQ.1 hD.1)
    (_ : Nonempty (@Iso (DerivedCategory.{1} (DifferentialStackModules Q.X)) inferInstance
      (DerivedCategory.Q.obj E.resolution)
      ((dmStackDerivedPullback g.left T.theory.hM hQ.1).obj
        (DerivedCategory.Q.obj T.theory.pot.resolution))))
    (r₁ r₀ : ℕ) (W : BehrendFantechiConeWitness (E := E) hQ hD q r₁ r₀) (hd : b + (r₀ : ℤ) - r₁ = m),
    c = rationalChowReindex hd (behrendFantechiVirtualClass hQ hD q E W)

end HodgeAtoms
