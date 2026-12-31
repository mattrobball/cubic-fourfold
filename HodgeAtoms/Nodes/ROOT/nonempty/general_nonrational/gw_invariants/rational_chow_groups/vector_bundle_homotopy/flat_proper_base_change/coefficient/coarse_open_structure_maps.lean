module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Minted sub-step of `coarseOpenDimensionOverField`: structure morphisms
to `Spec K` for schemes presheaf-open-immersed into the selected coarse
spaces of integral closed substacks over `Spec K`, compatible with a
dominant `g : A ⟶ B` over the coarse map `f`. Route: the selected coarse
spaces are algebraic spaces over `Spec K` of finite type (the closed
substacks inherit finite type over `Spec K`); composing `jA`, `jB` with
the structure presheaf maps gives, by Yoneda, `sA`, `sB`, locally of
finite type since a presheaf open immersion into a finite type algebraic
space over `Spec K` is locally of finite type over `Spec K`, and
compatibility is `hgcomm`. -/
@[blueprint "coarse_open_structure_maps"]
theorem coarseOpenStructureMaps {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (A B : Scheme.{u}) (g : A ⟶ B)
    (hA : IsIntegral A) (hB : IsIntegral B)
    (f : (selectedCoarseDenseAffineOpen S W).1 ⟶
      (selectedCoarseDenseAffineOpen X V).1)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (hgcomm : yoneda.map g ≫ jB = jA ≫ f.left.hom) :
    ∃ (sA : A ⟶ Spec (CommRingCat.of K)) (sB : B ⟶ Spec (CommRingCat.of K)),
      LocallyOfFiniteType sA ∧ LocallyOfFiniteType sB ∧ g ≫ sB = sA := by
  classical
  -- Compatibility of `f` with the structure maps to `Spec K` (it is a morphism over `Spec K`).
  have hfO : f.left.hom ≫ (selectedCoarseDenseAffineOpen X V).1.hom.hom =
      (selectedCoarseDenseAffineOpen S W).1.hom.hom := by
    exact congrArg (fun φ => φ.hom) f.w
  -- A presheaf open immersion into a finite type algebraic space over `Spec K` is
  -- locally of finite type over `Spec K`: pull back an etale presentation and descend.
  have key : ∀ {T : Scheme.{u}} {Z : StackOver (Spec (CommRingCat.of K))}
      (W' : IntegralClosedSubstack Z) (jT : yoneda.obj T ⟶ (selectedCoarseDenseAffineOpen Z W').1.left.obj)
      (hjT : (@IsOpenImmersion).presheaf jT),
      LocallyOfFiniteType (yoneda.preimage
        (jT ≫ (selectedCoarseDenseAffineOpen Z W').1.hom.hom)) := by
    intro T Z W' jT hjT
    let M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) :=
      (selectedCoarseDenseAffineOpen Z W').1
    have hFT_M : dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M) :=
      selectedCoarseDenseAffineOpen_isFiniteTypeStack_fst Z W'
    have hHolds : HoldsViaSome @LocallyOfFiniteType M.hom.hom :=
      ((algebraic_space_agreement_finite_type M inferInstance inferInstance).mp hFT_M).2
    rcases hHolds with ⟨π, hπFT⟩
    let hr := π.isEtaleAtlas.relativelyRepresentable
    let P : Scheme.{u} := hr.pullback jT
    let pT : P ⟶ T := hr.snd jT
    let pU : P ⟶ π.U := hr.fst' jT
    have hpT_etale : Etale pT := π.isEtaleAtlas.etale_snd jT
    have hpT_surj : Surjective pT := π.isEtaleAtlas.surjective_snd jT
    have hpU_open : IsOpenImmersion pU := hjT.2 π.a (yoneda.map pT) pU (hr.isPullback' jT).flip
    have hsq : yoneda.map pU ≫ π.a = yoneda.map pT ≫ jT := (hr.isPullback' jT).w
    have hcomm : pT ≫ yoneda.preimage (jT ≫ M.hom.hom) =
        pU ≫ yoneda.preimage (π.a ≫ M.hom.hom) := by
      apply yoneda.map_injective
      simp only [Functor.map_comp, Functor.map_preimage]
      let q : M.left.obj ⟶ yoneda.obj (Spec (CommRingCat.of K)) := M.hom.hom
      show yoneda.map pT ≫ jT ≫ q = yoneda.map pU ≫ π.a ≫ q
      rw [← Category.assoc, ← hsq, Category.assoc]
    have hcomp : LocallyOfFiniteType (pT ≫ yoneda.preimage (jT ≫ M.hom.hom)) := by
      rw [hcomm]
      have : LocallyOfFiniteType (yoneda.preimage (π.a ≫ M.hom.hom)) := hπFT
      infer_instance
    exact locallyOfFiniteType_of_etale_surjective_comp P T (Spec (CommRingCat.of K)) pT
      (yoneda.preimage (jT ≫ M.hom.hom)) hpT_etale hpT_surj hcomp
  refine ⟨yoneda.preimage (jA ≫ (selectedCoarseDenseAffineOpen S W).1.hom.hom),
    yoneda.preimage (jB ≫ (selectedCoarseDenseAffineOpen X V).1.hom.hom),
    key W jA hjA, key V jB hjB, ?_⟩
  apply yoneda.map_injective
  simp only [Functor.map_comp, Functor.map_preimage]
  show yoneda.map g ≫ jB ≫ (selectedCoarseDenseAffineOpen X V).1.hom.hom =
    jA ≫ (selectedCoarseDenseAffineOpen S W).1.hom.hom
  rw [← Category.assoc, hgcomm, Category.assoc, hfO]

end HodgeAtoms.Stack
