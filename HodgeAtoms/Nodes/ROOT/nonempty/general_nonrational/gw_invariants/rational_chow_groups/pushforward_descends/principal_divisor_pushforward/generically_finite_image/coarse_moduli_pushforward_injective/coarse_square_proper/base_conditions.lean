module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_square_proper.base_conditions.quasi_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_square_proper.base_conditions.locally_finite_type

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

@[blueprint "coarse_square_proper.base_conditions"]
theorem coarseSquare_proper_baseConditions {K : Type u} [Field K]
    {X Z : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (M' M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM' : IsDeligneMumford (StackOver.ofAlgSpace M').X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M') ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M'))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (π' : StackOver.Hom X (StackOver.ofAlgSpace M'))
    (hCoarse' : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M'.left π'.left)
    (q : StackOver.Hom X Z) (hq : IsProperMorphismDMStacks hX hZ q)
    (π : StackOver.Hom Z (StackOver.ofAlgSpace M))
    (hπ : IsProperMorphismDMStacks hZ hM π)
    (g : StackOver.Hom (StackOver.ofAlgSpace M') (StackOver.ofAlgSpace M))
    (_hcomm : (show X.X.toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace M').X.toSchPseudofunctor from π'.left) ≫ g.left =
      (show X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from q.left) ≫ π.left) :
    let pT : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom
        (schemeStack T) (StackOver.ofAlgSpace M).X),
        dmFiniteTypeProperStacks.points
            (twoFibreProductStack g.left t) →
          dmFiniteTypeProperStacks.points (schemeStack T) := fun T t =>
      Classical.choose (points_map_continuous (X := twoFibreProductStack g.left t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t))
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom
        (schemeStack T) (StackOver.ofAlgSpace M).X)
        (V : Set (dmFiniteTypeProperStacks.points (schemeStack T))),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V →
      @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V →
      @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) (pT T t ⁻¹' V)) ∧
    (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom
        (schemeStack T) (StackOver.ofAlgSpace M).X)
        (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left t)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t))))) ∧
    (∃ (δ : (StackOver.ofAlgSpace M').X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left g.left)
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left g.left ≅
        𝟙 (StackOver.ofAlgSpace M').X.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left g.left ≅
        𝟙 (StackOver.ofAlgSpace M').X.toSchPseudofunctor),
      eA.hom ▷ g.left = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left g.left) g.left).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} g.left g.left).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left g.left) g.left).inv ≫ eB.hom ▷ g.left ∧
      IsProperStack δ) := by
  refine ⟨?_, ?_, ?_⟩
  · let _ : ∀ A : StackInGroupoids.{u}, TopologicalSpace (dmFiniteTypeProperStacks.points A) :=
      dmFiniteTypeProperStacks.pointsTopology
    exact fun T t V hOpen hCompact =>
      (coarseSquare_proper_baseConditions_quasiCompact M' M hM' hM g T t).isCompact_preimage_of_isOpen hOpen hCompact
  · exact coarseSquare_proper_baseConditions_locallyFiniteType M' M hM' hM g
  · have hDiag := Classical.choose_spec
      ((twoFibreProduct_universal.{u, u + 1} g.left g.left
        (StackOver.ofAlgSpace M').X.toSchPseudofunctor).1
        (𝟙 _) (𝟙 _) (Iso.refl _))
    obtain ⟨eA, eB, he⟩ := hDiag
    rw [Iso.refl_hom, Category.comp_id] at he
    exact ⟨relativeStackDiagonal.{u, u + 1} g.left, eA, eB, he,
      coarseMap_separated hM'.2.1 M g⟩

end HodgeAtoms.Stack
