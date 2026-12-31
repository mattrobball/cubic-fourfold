module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.two_fibre_product_space_base_change

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans


universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Given space representations of the two-fibre products for a test map and its precomposition by a scheme map a, transported to algebraic spaces with compatible projections, a map over a satisfying the base change equation for the identity comparison exhibits their pullback square. -/
theorem spaceRepBaseChange_isPullback
    {E K : StackInGroupoids.{u}} (f : StackInGroupoids.Hom E K)
    {U V : Scheme.{u}} (a : U ⟶ V) (g : StackInGroupoids.Hom (schemeStack V) K)
    {X Y : AlgSpace.{u}} (p : X ⟶ AlgSpace.ofScheme.obj U) (q : Y ⟶ AlgSpace.ofScheme.obj V)
    (r : StackInGroupoids.Hom (ofAlgSpace X) (twoFibreProductStack f ((schemeStackMap a).vcomp g)))
    (t : StackInGroupoids.Hom (ofAlgSpace Y) (twoFibreProductStack f g))
    (R : SpaceRep f ((schemeStackMap a).vcomp g)) (hX : X = ⟨R.space, R.isAlgebraicSpace⟩)
    (hr : r = (by
      have h : (ofAlgSpace X).toSchPseudofunctor =
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space := by
        cases hX
        rfl
      exact Eq.ndrec (motive := fun F₀ : SchPseudofunctor.{u} =>
        Pseudofunctor.StrongTrans F₀ (TauCeti.Stack.twoFiberProduct f ((schemeStackMap a).vcomp g)))
        R.bicategoricalEquivalence.hom h.symm))
    (S : SpaceRep f g) (hY : Y = ⟨S.space, S.isAlgebraicSpace⟩)
    (ht : t = (by
      have h : (ofAlgSpace Y).toSchPseudofunctor =
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S.space := by
        cases hY
        rfl
      exact Eq.ndrec (motive := fun F₀ : SchPseudofunctor.{u} =>
        Pseudofunctor.StrongTrans F₀ (TauCeti.Stack.twoFiberProduct f g))
        S.bicategoricalEquivalence.hom h.symm))
    (ep : Cell(ofAlgSpace X, schemeStack U; r.vcomp (TauCeti.Stack.twoFiberProduct.snd f ((schemeStackMap a).vcomp g)),
      algebraicSpaceStackMap p))
    (eq : Cell(ofAlgSpace Y, schemeStack V; t.vcomp (TauCeti.Stack.twoFiberProduct.snd f g), algebraicSpaceStackMap q))
    (c : X ⟶ Y) (w : c ≫ q = p ≫ AlgSpace.ofScheme.map a)
    (bc : isTwoFibreProductBaseChangeMap f ((schemeStackMap a).vcomp g) g a (Iso.refl _)
      p q r t ep eq c w) :
    IsPullback c p q (AlgSpace.ofScheme.map a) := by
  obtain ⟨e, he⟩ := spaceRep_exists_bicategoricalEquivalence f ((schemeStackMap a).vcomp g) R X hX r hr
  obtain ⟨i, hi⟩ := spaceRep_exists_bicategoricalEquivalence f g S Y hY t ht
  exact isPullbackOfTwoFibreBaseChange f a g p q r t e i he hi ep eq c w bc

end HodgeAtoms.Stack
