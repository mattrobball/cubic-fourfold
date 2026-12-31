module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_moduli_space_exists
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space_public.integral_coarse_moduli_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.integralCoarseSpace_exists_dense_affine_open

/-!
# The function field of an integral closed substack

New-layer restatement (stacks over a base scheme `S`, any universe `u`; algebraic spaces are
TauCeti's `AlgSpace`) of the old file `…/cycle_pushforward/substack_function_field.lean` (stated
there over `Spec ℂ` at universe 0). Nothing here uses the complex numbers. The coarse space is
chosen from `coarseModuliSpace_exists` over a separated Noetherian base. The old `ℂ`-algebra
isomorphism of function fields becomes a ring isomorphism, determined by its compatibility with the
two open immersions.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory



/-- For an integral closed substack `W` of a stack `X` over a separated Noetherian scheme `S`: a chosen
coarse moduli space `M` of `W` (an algebraic space over `S` with a morphism `π_W : W ⟶ M` over
`S`, from `coarseModuliSpace_exists`), a chosen nonempty integral affine scheme `V` with a
representable open immersion `j : h_V ⟶ M` of dense range on points, together with the witnesses
that `W` is Deligne--Mumford, separated and of finite type over `S` and that `(M, π_W)` is a coarse
moduli space of `W`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_dense_affine_open"]
def selectedCoarseDenseAffineOpen {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S]
    [IsLocallyNoetherian S] (X : StackOver S)
    (W : IntegralClosedSubstack X) :
    Σ (M : Over (AlgSpace.ofScheme.obj S)),
      Σ (π_W : StackOver.Hom (W.W.toStackOver X) (StackOver.ofAlgSpace M)),
        Σ (V : Scheme.{u}),
          Σ (j : yoneda.obj V ⟶ M.left.obj),
            PSigma fun (hDM : IsDeligneMumford W.W.toStack) =>
              PSigma fun (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X)) =>
                PSigma fun (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack
                    (W.W.toStackOver X)) =>
                  PSigma fun (_hCoarse : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep
                      hFT M.left π_W.left) =>
                    {_hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V //
                      (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j)} := by
  classical
  have hSubstack := closedSubstack_inherits_stack_properties X W
  have hCoarseExist := coarseModuliSpace_exists (W.W.toStackOver X)
    hSubstack.1 hSubstack.2.1 hSubstack.2.2
  let M := Classical.choose hCoarseExist
  have hπExists := Classical.choose_spec hCoarseExist
  let π_W := Classical.choose hπExists
  have hCoarse := (Classical.choose_spec hπExists).2.2
  have hCoarseForIntegral :
      ∃ (hDM : IsDeligneMumford W.W.toStack)
        (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
        (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
        (π_W : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M.left)),
        coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M.left π_W :=
    ⟨hSubstack.1, hSubstack.2.1, hSubstack.2.2, π_W.left, hCoarse⟩
  have hIntegral := integral_coarse_moduli_space X W M.left hCoarseForIntegral
  have hOpenExists := integralCoarseSpace_exists_dense_affine_open X W M.left
    hCoarseForIntegral hIntegral
  let V := Classical.choose hOpenExists
  have hV := Classical.choose_spec hOpenExists
  let j := Classical.choose hV.2.2.2
  have hj := Classical.choose_spec hV.2.2.2
  exact ⟨M, π_W, V, j, hSubstack.1, hSubstack.2.1, hSubstack.2.2, hCoarse,
    ⟨⟨hV.1, hV.2.1, hV.2.2.1⟩, hj.1, hj.2⟩⟩





section CoarsePairGerm



end CoarsePairGerm




/- The pointwise range statement is separated as a child: it is the stack-to-coarse-space
   compatibility needed before applying the open immersion argument below. -/


end HodgeAtoms.Stack
