module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.compatible_theory_termwise

public section

set_option autoImplicit false

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory


open TauCeti.SheafOfModules (ringCatSheaf)
/-- If a derived arrow realises the original obstruction theory and its
pullback is identified with a prescribed arrow over a Cartesian square,
the prescribed arrow admits a compatible global presentation. -/
theorem RelativePerfectObstructionTheory.exists_compatibleBaseChange_with_arrow
    {X B X' B' : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B'}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'}
    (E : RelativePerfectObstructionTheory p hX hB)
    (g : StackInGroupoids.Hom X' X) (i : StackInGroupoids.Hom B' B)
    (e : (g ≫ p : X'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ p' ≫ i)
    (square : TwoCartesianSquare p i) (apex : square.apex = X'.toSchPseudofunctor)
    (first : HEq square.fst g) (second : HEq square.snd p') (comm : HEq square.comm e)
    (P : RelativeDmCotangentPresentation p) (P' : RelativeDmCotangentPresentation p')
    (A : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) (A' : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))))
    (φ : A ⟶ P.cotangentObject hX hB) (φ' : A' ⟶ P'.cotangentObject hX' hB')
    (h : ∃ (hp : E.presentation = P) (a : DerivedCategory.Q.obj E.resolution ≅ A),
      a.hom ≫ φ = E.morphism ≫ eqToHom (congrArg (fun R => R.cotangentObject hX hB) hp))
    (t : (dmStackDerivedPullback g hX hX').obj A ≅ A')
    (ht : t.hom ≫ φ' = (dmStackDerivedPullback g hX hX').map φ ≫
      (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e P P').val) :
    ∃ E' : RelativePerfectObstructionTheory p' hX' hB',
      E.IsBaseChangeCompatible E' g i e ∧
      ∃ (hp : E'.presentation = P') (a : DerivedCategory.Q.obj E'.resolution ≅ A'),
        a.hom ≫ φ' = E'.morphism ≫ eqToHom (congrArg (fun R => R.cotangentObject hX' hB') hp) := by
  obtain ⟨hp, a, ha⟩ := h
  subst P
  obtain ⟨E', hp', hc, -⟩ := E.exists_compatibleBaseChange_termwise (hX' := hX') (hB' := hB')
    g i e square apex first second comm P'
  subst P'
  refine ⟨E', hc, rfl, ?_⟩
  obtain ⟨c, hc⟩ := hc
  let J := dmStackDerivedPullback g hX hX'
  refine ⟨c.symm ≪≫ J.mapIso a ≪≫ t, ?_⟩
  simp only [eqToHom_refl, Category.comp_id] at ha ⊢
  change (c.inv ≫ J.map a.hom ≫ t.hom) ≫ φ' = E'.morphism
  rw [Category.assoc, Category.assoc, ht, ← Category.assoc (J.map a.hom),
    ← J.map_comp, ha, ← hc, Iso.inv_hom_id_assoc]

end HodgeAtoms.Stack
