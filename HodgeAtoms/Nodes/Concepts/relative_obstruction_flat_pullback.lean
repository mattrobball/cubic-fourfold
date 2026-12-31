module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Over arbitrary base schemes, a compatible comparison over a representable flat 2-cartesian square is a full pullback datum; flat base change identifies the full relative cotangent complexes. -/
@[blueprint "relative_obstruction_flat_pullback"]
theorem RelativePerfectObstructionTheory.nonempty_pullback_of_flat
    {X B X' B' : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B'}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'}
    (E : RelativePerfectObstructionTheory p hX hB)
    (E' : RelativePerfectObstructionTheory p' hX' hB')
    (g : StackInGroupoids.Hom X' X) (i : StackInGroupoids.Hom B' B)
    (e : (g ≫ p : X'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ p' ≫ i)
    (square : TwoCartesianSquare p i) (apex : square.apex = X'.toSchPseudofunctor)
    (first : HEq square.fst g) (second : HEq square.snd p') (comm : HEq square.comm e)
    (baseFlat : IsRepresentableWith (HoldsViaSome @Flat) i)
    (compatible : E.IsBaseChangeCompatible E' g i e) :
    Nonempty (E.Pullback E' g i e) := by
  have baseRepresentable : IsRepresentableWith (fun _ _ _ => True) i :=
    ⟨baseFlat.1, baseFlat.2.1, fun U v =>
      let ⟨R, _⟩ := baseFlat.2.2 U v
      ⟨R, trivial⟩⟩
  obtain ⟨_, _, _, _, cotangentIso⟩ :=
    HodgeAtoms.stackCotangentFlatBaseChange hX hB hB' p p'
      i baseRepresentable g e (.inr baseFlat) (by
        intro T
        cases square with
        | mk _ _ _ P f₁ f₂ α equivalence =>
          dsimp only at apex first second comm
          subst P
          cases first
          cases second
          cases comm
          have componentEq : Pseudofunctor.StrongTrans.isoApp e ⟨op T⟩ =
              { hom := e.hom.as.app ⟨op T⟩
                inv := e.inv.as.app ⟨op T⟩
                hom_inv_id := congrArg (fun m => m.as.app ⟨op T⟩) e.hom_inv_id
                inv_hom_id := congrArg (fun m => m.as.app ⟨op T⟩) e.inv_hom_id } :=
            Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom e ⟨op T⟩)
          erw [← componentEq]
          exact equivalence (op T))
  obtain ⟨comparison, commutes⟩ := compatible
  exact ⟨⟨cotangentIso E.presentation E'.presentation inferInstance inferInstance,
    comparison, commutes⟩⟩

end HodgeAtoms.Stack
