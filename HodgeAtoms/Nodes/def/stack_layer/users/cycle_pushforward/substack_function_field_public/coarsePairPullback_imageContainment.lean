module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_etale_subcategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The function field of an integral closed substack

New-layer restatement (stacks over a base scheme `S`, any universe `u`; algebraic spaces are
TauCeti's `AlgSpace`) of the old file `…/cycle_pushforward/substack_function_field.lean` (stated
there over `Spec ℂ` at universe 0). Nothing here uses the complex numbers. The coarse space is
chosen from `coarseModuliSpace_exists` over a separated Noetherian base. The old `ℂ`-algebra
isomorphism of function fields becomes a ring isomorphism, determined by its compatibility with the
two open immersions.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory








section CoarsePairGerm

variable {B : Scheme.{u}} (X : StackOver B) (W : IntegralClosedSubstack X)


end CoarsePairGerm




/- The pointwise range statement is separated as a child: it is the stack-to-coarse-space
   compatibility needed before applying the open immersion argument below. -/

/-- In the setting of `coarsePairPointPreimage_open_dense`, let `A` be the open dense set of
points of `|W|` lying over the image of `U`. For every étale object `(V', v)` of `W` lying over
`A`, every scheme `T` and every morphism `g : h_T ⟶ V'`, the projection to `T` of the represented
pullback of the open immersion `h_U ⟶ M` along `π ∘ v ∘ g : h_T ⟶ M` is surjective (its range
contains that of the identity of `T`). -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_pullback_image_containment"]
theorem coarsePairPullback_imageContainment {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (hd : DenseRange (Points.map j))
    (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i : U.1 ⟶ V) [IsOpenImmersion i]
    (hOpenDense : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j)) ∧
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j)))
    (hJ : (@IsOpenImmersion).presheaf (yoneda.map i ≫ j))
    (S : denseOpenEtaleSubcategory W.W.toStack
      ⟨coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j), hOpenDense⟩)
    (T : Scheme.{u}) (g : yoneda.obj T ⟶ S.1.V.obj) :
    Set.range (𝟙 T) ⊆
      Set.range (hJ.rep.snd (g ≫ homOfStrongTrans (X := S.1.V.obj) (Y := M.obj)
        (S.1.v.vcomp π))) := by
  classical
  intro x hx
  obtain ⟨t, rfl⟩ := hx
  let jU : yoneda.obj U.1 ⟶ M.obj := yoneda.map i ≫ j
  let c : yoneda.obj T ⟶ M.obj :=
    g ≫ homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π)
  have hpoint : Points.map c (schemePoint T t) ∈ Set.range (Points.map jU) := by
    exact coarsePairPullback_pointMembership X W M π V j U i hOpenDense S T g t
  have hFieldSub : ∀ {A : Scheme.{u}} (hA : IsSpecOfField A),
      Subsingleton A ∧ Nonempty A := by
    intro A hA
    obtain ⟨K, hK, ⟨e⟩⟩ := hA
    let _ := hK.toField
    let e : A ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  have hpre : ∀ y : T,
      Points.map c (schemePoint T y) ∈ Set.range (Points.map jU) →
        y ∈ Set.range (hJ.rep.snd c) := by
    intro y hy
    obtain ⟨q, hq⟩ := hy
    revert hq
    refine Points.ind ?_ q
    intro a hq
    let xy : Spec (T.residueField y) ⟶ T := T.fromSpecResidueField y
    obtain ⟨L, hL, iL, kL, he⟩ :=
      (points_mk_eq_iff (X := M.obj)
        (a := ⟨a.S, a.isSpecOfField, jU.app _ a.x⟩)
        (b := ⟨Spec (T.residueField y),
          ⟨T.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, c.app _ xy⟩)).1
        (by simpa only [schemePoint_eq, Points.map_mk, xy] using hq)
    have hEq : jU.app (op L) (iL ≫ a.x) = c.app (op L) (kL ≫ xy) := by
      calc jU.app (op L) (iL ≫ a.x)
          = jU.app (op L) ((yoneda.obj U.1).map iL.op a.x) := by simp
        _ = M.obj.map iL.op (jU.app (op a.S) a.x) := by
            simpa using (jU.naturality_apply iL.op a.x)
        _ = M.obj.map kL.op (c.app _ xy) := he
        _ = c.app (op L) ((yoneda.obj T).map kL.op xy) := by
            simpa using (c.naturality_apply kL.op xy).symm
        _ = c.app (op L) (kL ≫ xy) := by simp
    have hnat : yoneda.map (iL ≫ a.x) ≫ jU = yoneda.map (kL ≫ xy) ≫ c := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map,
        yonedaEquiv_yoneda_map]
      exact hEq
    let ℓ : L ⟶ hJ.rep.pullback c := hJ.rep.lift' (iL ≫ a.x) (kL ≫ xy) hnat
    let pL : L := Classical.choice (hFieldSub hL).2
    refine ⟨ℓ pL, ?_⟩
    rw [← Scheme.Hom.comp_apply ℓ (hJ.rep.snd c),
      hJ.rep.lift'_snd (iL ≫ a.x) (kL ≫ xy) hnat, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply y (kL pL)
  exact hpre t hpoint

end HodgeAtoms.Stack
