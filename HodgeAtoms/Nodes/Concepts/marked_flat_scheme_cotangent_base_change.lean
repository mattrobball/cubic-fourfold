module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition_child2
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Flat scheme base change uses the modification of the given square. -/
@[blueprint "marked_flat_scheme_cotangent_base_change"]
theorem markedFlatSchemeCotangentBaseChange {X P : StackInGroupoids.{u}} {B U : Scheme.{u}}
    (hX : IsDeligneMumford X) (f : StackInGroupoids.Hom X (schemeStack B))
    (g : StackInGroupoids.Hom P (schemeStack U)) (p : StackInGroupoids.Hom P X)
    (b : U ⟶ B) (hb : Flat b)
    (e : (p ≫ f : P.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅ g ≫ schemeStackMap b)
    (sq : TwoCartesianSquare f (schemeStackMap b)) (apex : sq.apex = P.toSchPseudofunctor)
    (fst : HEq sq.fst p) (snd : HEq sq.snd g) (cell : HEq sq.comm e) :
    ∃ hP : IsDeligneMumford P, ∀ (A : RelativeDmCotangentPresentation f)
      (C : RelativeDmCotangentPresentation g),
      IsIso (RelativeDmCotangentDescent hX hP (schemeStack_isDeligneMumford B).isAlgebraicStack
        (schemeStack_isDeligneMumford U).isAlgebraicStack f g p (schemeStackMap b) e A C).val := by
  have hB := schemeStack_isDeligneMumford B
  obtain ⟨hP, _, _, _, baseChange⟩ := HodgeAtoms.stackCotangentFlatBaseChange hX
    hB.isAlgebraicStack (schemeStack_isDeligneMumford U).isAlgebraicStack f g (schemeStackMap b)
    (scheme_to_DMStack_representable hB U (schemeStackMap b)) p e
    (Or.inl ((native_flat_test_scheme_compatibility b).2 hb)) (by
      intro T
      cases sq with
      | mk _ _ _ P' p' g' e' equiv =>
        dsimp only at apex fst snd cell
        subst P'
        cases fst
        cases snd
        cases cell
        have comp : Pseudofunctor.StrongTrans.isoApp e ⟨op T⟩ =
            { hom := e.hom.as.app ⟨op T⟩
              inv := e.inv.as.app ⟨op T⟩
              hom_inv_id := congrArg (fun m => m.as.app ⟨op T⟩) e.hom_inv_id
              inv_hom_id := congrArg (fun m => m.as.app ⟨op T⟩) e.inv_hom_id } :=
          Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom e ⟨op T⟩)
        erw [← comp]
        exact equiv (op T))
  exact ⟨hP, fun A C => baseChange A C inferInstance inferInstance⟩

end HodgeAtoms.Stack
