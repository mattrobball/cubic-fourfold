module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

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

/-- Let `W` be an integral closed substack of a stack `X` over `B`, `(M, π)` a coarse moduli space
of `W`, `V` a nonempty integral affine scheme with a representable open immersion `j : h_V ⟶ M`
of dense range on points, `U` a nonempty affine scheme and `i : U ⟶ V` an open immersion, such
that the set `A` of points of `|W|` lying over the image of `U` is open and dense, and such that
for every étale object `(V', v)` of `W` over `A` every morphism `h_T ⟶ V'` from a scheme lands, after
`π ∘ v`, in the image of `h_U`. Then a global function `s` on `U` gives a rational section of the
structure sheaf `O_W`: on each étale object `(V', v)` over `A`, the pullback of `s` along the
induced morphism `V' ⟶ h_U`, sheafified. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_section_to_rational_germ"]
def coarsePairSectionToRationalGerm (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (_hCoarse : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (_hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (_hDense : DenseRange (Points.map j))
    (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i : U.1 ⟶ V) [IsOpenImmersion i]
    (hOpenDense : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j)) ∧
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        (coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j)))
    (hRange : ∀ (hJ : (@IsOpenImmersion).presheaf (yoneda.map i ≫ j))
      (S : denseOpenEtaleSubcategory W.W.toStack
        ⟨coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j), hOpenDense⟩)
      (T : Scheme.{u}) (g : yoneda.obj T ⟶ S.1.V.obj),
      Set.range (𝟙 T) ⊆
        Set.range (hJ.rep.snd (g ≫ homOfStrongTrans (X := S.1.V.obj) (Y := M.obj)
          (S.1.v.vcomp π)))) :
    globalFunctions (yoneda.obj U.1) →
      rationalSection W.W.toStack
        (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor)) := by
  classical
  let F := W.W.toStack
  let jU : yoneda.obj U.1 ⟶ M.obj := yoneda.map i ≫ j
  have hi : (@IsOpenImmersion).presheaf (yoneda.map i) :=
    MorphismProperty.relative_map_iff.mpr (inferInstance : IsOpenImmersion i)
  have hJU : (@IsOpenImmersion).presheaf jU :=
    MorphismProperty.comp_mem _ _ _ hi hj
  letI : Mono jU := by
    apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hJU
    intro B C f hf
    exact (inferInstance : Mono f)
  let A : {s : Set (dmFiniteTypeProperStacks.points F) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology F) s ∧
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology F) s} :=
    ⟨coarseOpenPointPreimage (M := M.obj) π jU, hOpenDense⟩
  letI : Category (denseOpenEtaleSubcategory F A) :=
    CategoryTheory.ObjectProperty.FullSubcategory.category _
  have imageContainment (S : denseOpenEtaleSubcategory F A) :
      Subfunctor.range (homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π)) ≤
        Subfunctor.range jU := by
    intro T y hy
    obtain ⟨x, rfl⟩ := hy
    let c := homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π)
    let g : yoneda.obj T.unop ⟶ M.obj := yonedaEquiv.symm x ≫ c
    let : IsOpenImmersion (hJU.rep.snd g) := hJU.property_snd g
    let l := IsOpenImmersion.lift (hJU.rep.snd g) (𝟙 T.unop)
      (hRange hJU S T.unop (yonedaEquiv.symm x))
    have hl : l ≫ hJU.rep.snd g = 𝟙 T.unop :=
      IsOpenImmersion.lift_fac _ _ _
    have hfac : yoneda.map (l ≫ hJU.rep.fst' g) ≫ jU = g := by
      rw [Functor.map_comp, Category.assoc, hJU.rep.map_fst', hJU.rep.w,
        ← Functor.map_comp_assoc, hl, yoneda.map_id, Category.id_comp]
    refine ⟨l ≫ hJU.rep.fst' g, ?_⟩
    have h := congrArg yonedaEquiv hfac
    simpa only [g, yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]
      using h
  let lift : ∀ S : denseOpenEtaleSubcategory F A, S.1.V.obj ⟶ yoneda.obj U.1 := fun S =>
    Subfunctor.lift (homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π))
      (imageContainment S) ≫ inv (Subfunctor.toRange jU)
  have inv_fac : inv (Subfunctor.toRange jU) ≫ jU = (Subfunctor.range jU).ι := by
    calc
      inv (Subfunctor.toRange jU) ≫ jU =
          inv (Subfunctor.toRange jU) ≫
            (Subfunctor.toRange jU ≫ (Subfunctor.range jU).ι) :=
        congrArg (fun k => inv (Subfunctor.toRange jU) ≫ k) (Subfunctor.toRange_ι jU).symm
      _ = (Subfunctor.range jU).ι := IsIso.inv_hom_id_assoc _ _
  have lift_fac (S : denseOpenEtaleSubcategory F A) :
      lift S ≫ jU = homOfStrongTrans (X := S.1.V.obj) (Y := M.obj) (S.1.v.vcomp π) := by
    dsimp only [lift]
    rw [Category.assoc, inv_fac, Subfunctor.lift_ι]
  have liftNatural : ∀ {S S' : denseOpenEtaleSubcategory F A} (f : S ⟶ S'),
      (EtaleSiteHom.φ f.hom).hom ≫ lift S' = lift S := by
    intro S S' f
    apply (cancel_mono jU).mp
    rw [Category.assoc, lift_fac, lift_fac]
    ext T x
    exact (hom_eq M.obj ((π.app ⟨T⟩).toFunctor.map ((EtaleSiteHom.α f.hom T x).hom))).symm
  intro s
  let representative : rationalSectionRepresentative F
      (SheafOfModules.unit (structureSheaf F.toSchPseudofunctor)) := by
    refine rationalSectionRepresentative.mk A ?_
    refine ⟨fun U =>
      (toSheafify (etaleTopology F.toSchPseudofunctor)
        (structurePresheaf F.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
          (op U.unop.1) (globalFunctionsMap (lift U.unop) s), ?_⟩
    intro U U' f
    change (structureSheaf F.toSchPseudofunctor).obj.map f.unop.hom.op
        ((toSheafify (etaleTopology F.toSchPseudofunctor)
          (structurePresheaf F.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app
            (op U.unop.1) (globalFunctionsMap (lift U.unop) s)) = _
    erw [← NatTrans.naturality_apply
      (toSheafify (etaleTopology F.toSchPseudofunctor)
        (structurePresheaf F.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat))]
    congr 1
    change globalFunctionsMap (EtaleSiteHom.φ f.unop.hom).hom
        (globalFunctionsMap (lift U.unop) s) = globalFunctionsMap (lift U'.unop) s
    rw [globalFunctionsMap_comp_apply]
    exact congrArg (fun k => globalFunctionsMap k s) (liftNatural f.unop)
  exact rationalSection.mk representative

end CoarsePairGerm




/- The pointwise range statement is separated as a child: it is the stack-to-coarse-space
   compatibility needed before applying the open immersion argument below. -/


end HodgeAtoms.Stack
