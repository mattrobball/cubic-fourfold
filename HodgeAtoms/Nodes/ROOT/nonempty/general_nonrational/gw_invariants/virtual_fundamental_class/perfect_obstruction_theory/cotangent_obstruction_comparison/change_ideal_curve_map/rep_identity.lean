module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.two_fibre_product_space_base_change

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- For a space representation transported to an algebraic space X, an endomorphism over the identity satisfying the two-fibre-product base change equation for the canonical unitor is the identity. -/
theorem spaceRepBaseChange_id
    {E K : StackInGroupoids.{u}} (f : StackInGroupoids.Hom E K)
    {T : Scheme.{u}} (g : StackInGroupoids.Hom (schemeStack T) K)
    {X : AlgSpace.{u}} (p : X ⟶ AlgSpace.ofScheme.obj T)
    (r : StackInGroupoids.Hom (ofAlgSpace X) (twoFibreProductStack f g))
    (R : SpaceRep f g) (hX : X = ⟨R.space, R.isAlgebraicSpace⟩)
    (hr : r = (by
      have h : (ofAlgSpace X).toSchPseudofunctor =
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space := by
        cases hX
        rfl
      exact Eq.ndrec (motive := fun F₀ : SchPseudofunctor.{u} =>
        Pseudofunctor.StrongTrans F₀ (TauCeti.Stack.twoFiberProduct f g))
        R.bicategoricalEquivalence.hom h.symm))
    (ep : Cell(ofAlgSpace X, schemeStack T; r.vcomp (TauCeti.Stack.twoFiberProduct.snd f g), algebraicSpaceStackMap p))
    (c : X ⟶ X) (w : c ≫ p = p ≫ AlgSpace.ofScheme.map (𝟙 T))
    (bc : isTwoFibreProductBaseChangeMap f g g (𝟙 T)
      (eqToIso (congrArg (fun s => s.vcomp g) schemeStackMap_id_eq) ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g)
      p p r r ep ep c w) : c = 𝟙 X := by
  obtain ⟨e, he⟩ := spaceRep_exists_bicategoricalEquivalence f g R X hX r hr
  exact twoFibreBaseChangeAlongId f g p r e he ep c w bc

end HodgeAtoms.Stack
