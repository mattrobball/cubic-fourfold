module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen.api

/-!
# The selected dense affine open of a coarse space is locally of finite type

Step of the normalization of integral closed substacks (Chow quotient). Follows from
`coarseModuliSpace_exists` (the chosen coarse space of a separated, quasi-compact, locally
Noetherian base is separated of finite type over the base) together with
`selectedCoarseDenseAffineOpen` (the selected `V` is an open in that coarse space).

New-layer restatement (stacks over a base scheme `S`, any universe `u`; algebraic spaces are
TauCeti's `AlgSpace`) of the old `coarseDenseAffine_locallyOfFiniteType` (stated there over `Spec ℂ`
at universe 0; nothing in it uses the complex numbers). The base is separated, quasi-compact and
locally Noetherian as required by the construction of the selected coarse space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- For an integral closed substack `W` of a stack `X` over a separated, quasi-compact, locally
Noetherian scheme `S`, any scheme `V` with a representable open immersion `j : h_V ⟶ M` into
the chosen coarse space `M` of `W` is locally of finite type over `S`: the composite structure
morphism `V ⟶ M ⟶ S` (the open immersion followed by the structure map of `M`, read as a
morphism of schemes) is locally of finite type. -/
theorem coarseOpenChart_locallyOfFiniteType {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S]
    [IsLocallyNoetherian S] (X : StackOver S) (W : IntegralClosedSubstack X)
    {V : Scheme.{u}} {j : yoneda.obj V ⟶ (selectedCoarseDenseAffineOpen X W).1.left.obj}
    (hj : (@IsOpenImmersion).presheaf j) :
    LocallyOfFiniteType (yoneda.preimage (j ≫
      (selectedCoarseDenseAffineOpen X W).1.hom.hom)) := by
  let M : Over (AlgSpace.ofScheme.obj S) := (selectedCoarseDenseAffineOpen X W).1
  have hFT_M : dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M) :=
    selectedCoarseDenseAffineOpen_isFiniteTypeStack_fst X W
  have hHolds : HoldsViaSome @LocallyOfFiniteType M.hom.hom := by
    have hQS : QuasiSeparatedSpace S := inferInstance
    exact (((algebraic_space_agreement M).1 inferInstance hQS).mp hFT_M).2
  rcases hHolds with ⟨π, hπFT⟩
  let hr := π.isEtaleAtlas.relativelyRepresentable
  let P : Scheme.{u} := hr.pullback j
  let pV : P ⟶ V := hr.snd j
  let pU : P ⟶ π.U := hr.fst' j
  have hpV_etale : Etale pV := π.isEtaleAtlas.etale_snd j
  have hpV_surj : Surjective pV := π.isEtaleAtlas.surjective_snd j
  have hpU_open : IsOpenImmersion pU := hj.2 π.a (yoneda.map pV) pU (hr.isPullback' j).flip
  have hsq : yoneda.map pU ≫ π.a = yoneda.map pV ≫ j := (hr.isPullback' j).w
  have hcomm : pV ≫ yoneda.preimage (j ≫ M.hom.hom) =
      pU ≫ yoneda.preimage (π.a ≫ M.hom.hom) := by
    apply yoneda.map_injective
    simp only [Functor.map_comp, Functor.map_preimage]
    let q : M.left.obj ⟶ yoneda.obj S := M.hom.hom
    show yoneda.map pV ≫ j ≫ q = yoneda.map pU ≫ π.a ≫ q
    rw [← Category.assoc, ← hsq, Category.assoc]
  have hcomp : LocallyOfFiniteType (pV ≫ yoneda.preimage (j ≫ M.hom.hom)) := by
    rw [hcomm]
    have : LocallyOfFiniteType (yoneda.preimage (π.a ≫ M.hom.hom)) := hπFT
    infer_instance
  exact locallyOfFiniteType_of_etale_surjective_comp P V S pV
    (yoneda.preimage (j ≫ M.hom.hom)) hpV_etale hpV_surj hcomp

/-- For an integral closed substack `W` of a stack `X` over a separated, quasi-compact, locally
Noetherian scheme `S`, the selected dense affine open `V` of the chosen coarse space `M` of `W` is
locally of finite type over `S`: its structure morphism `V ⟶ M ⟶ S` (the open immersion
`h_V ⟶ M` followed by the structure map of `M`, read as a morphism of schemes) is locally of
finite type. -/
@[blueprint "def.stack_layer.users.chow_quotient.coarse_dense_affine_finite_type"]
theorem coarseDenseAffine_locallyOfFiniteType {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S]
    [IsLocallyNoetherian S] (X : StackOver S) (W : IntegralClosedSubstack X) :
    LocallyOfFiniteType (yoneda.preimage ((selectedCoarseDenseAffineOpen X W).2.2.2.1 ≫
      (selectedCoarseDenseAffineOpen X W).1.hom.hom)) :=
  coarseOpenChart_locallyOfFiniteType X W
    (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.2.2.1

end HodgeAtoms.Stack.IntegralSubstack
