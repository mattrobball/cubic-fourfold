module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_factor_over
import HodgeAtoms.Nodes.«def».chow.pushforward_div_norm.coheight_one
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_r_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_coarse_common_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_common_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry_public.open_immersion_chart_geometry

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The morphism `r : W ⟶ W̄` is the inclusion of a dense open, so restriction of rational
functions is an isomorphism of function fields, and it is the pullback along `r` on common
dominant charts into the selected coarse dense affine opens. -/
@[blueprint "localization_open_function_field_iso"]
theorem localizationOpenFunctionFieldIso
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (Wbar : IntegralClosedSubstack X)
    (r : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1) (Wbar.W.toStackOver X))
    (hcart : Nonempty (TwoCartesianSquareAt (Wbar.W.inclusionOver X).left
      (Z₀.openComplement X).2.left r.left (W.W.inclusionOver (Z₀.openComplement X).1).left)) :
    ∃ e : substackFunctionField X Wbar ≃+* substackFunctionField (Z₀.openComplement X).1 W,
      SubstackFunctionFieldPullback X (Z₀.openComplement X).1 Wbar W r e.toRingHom := by
  classical
  let a := selectedCoarseDenseAffineOpen X Wbar
  let b := selectedCoarseDenseAffineOpen (Z₀.openComplement X).1 W
  have haDM : IsDeligneMumford (Wbar.W.toStackOver X).X := a.2.2.2.2.1
  have haSep : dmFiniteTypeProperStacks.IsSeparatedStack (Wbar.W.toStackOver X) :=
    a.2.2.2.2.2.1
  have haFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (Wbar.W.toStackOver X) :=
    a.2.2.2.2.2.2.1
  have haCoarse : coarseModuliSpaceDMStack (Wbar.W.toStackOver X) haDM haSep haFT
      a.1.left a.2.1.left := a.2.2.2.2.2.2.2.1
  have hbDM : IsDeligneMumford (W.W.toStackOver (Z₀.openComplement X).1).X := b.2.2.2.2.1
  have hbSep : dmFiniteTypeProperStacks.IsSeparatedStack
      (W.W.toStackOver (Z₀.openComplement X).1) := b.2.2.2.2.2.1
  have hbFT : dmFiniteTypeProperStacks.IsFiniteTypeStack
      (W.W.toStackOver (Z₀.openComplement X).1) := b.2.2.2.2.2.2.1
  have hbCoarse : coarseModuliSpaceDMStack (W.W.toStackOver (Z₀.openComplement X).1)
      hbDM hbSep hbFT b.1.left b.2.1.left := b.2.2.2.2.2.2.2.1
  haveI : AlgebraicGeometry.IsIntegral a.2.2.1 := (selectedCoarseDenseAffineOpen_properties X Wbar).2.2
  haveI : AlgebraicGeometry.IsIntegral b.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties (Z₀.openComplement X).1 W).2.2
  have haJ : (@IsOpenImmersion).presheaf a.2.2.2.1 := a.2.2.2.2.2.2.2.2.2.1
  have hbJ : (@IsOpenImmersion).presheaf b.2.2.2.1 := b.2.2.2.2.2.2.2.2.2.1
  -- The coarse morphism induced by `r`, from the universal property.
  let rW : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1)
      (StackOver.ofAlgSpace a.1) :=
    show StackOver.toOver (W.W.toStackOver (Z₀.openComplement X).1) ⟶
        StackOver.toOver (StackOver.ofAlgSpace a.1) from
      (show StackOver.toOver (W.W.toStackOver (Z₀.openComplement X).1) ⟶
          StackOver.toOver (Wbar.W.toStackOver X) from r) ≫
        (show StackOver.toOver (Wbar.W.toStackOver X) ⟶
          StackOver.toOver (StackOver.ofAlgSpace a.1) from a.2.1)
  let cdata := coarseModuliFactorOver (X := W.W.toStackOver (Z₀.openComplement X).1)
    (A := a.1) ⟨hbDM, hbSep, hbFT⟩ b.2.1 hbCoarse rW
  let c : b.1 ⟶ a.1 := cdata.1
  have hcmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (b.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
      (r.left.vcomp a.2.1.left)) := cdata.2
  -- The common dense open of the coarse spaces lying over `V̄`.
  obtain ⟨O, ι, hιopen, hOne, jU, hjUopen, hjUdense, hjUeq⟩ :=
    localizationOpenCoarseCommonOpen X Z₀ W Wbar r hcart c hcmod
  -- Irreducibility of the coarse point space of `W`, via the coarse homeomorphism.
  obtain ⟨eW, -⟩ := coarseMap_pointsHomeomorph ⟨hbDM, hbSep, hbFT⟩ b.1 b.2.1 hbCoarse
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (W.W.toStackOver (Z₀.openComplement X).1).X) :=
    dmFiniteTypeProperStacks.pointsTopology (W.W.toStackOver (Z₀.openComplement X).1).X
  haveI : IrreducibleSpace (Points b.1.left.obj) := eW.irreducibleSpace_iff.mp W.irreducible
  have hdW : DenseRange (Points.map b.2.2.2.1) := by
    obtain ⟨v⟩ := (selectedCoarseDenseAffineOpen_properties (Z₀.openComplement X).1 W).2.1
    exact (presheafOpen_range_isOpen _ hbJ).dense
      ⟨Points.map _ (schemePoint _ v), schemePoint _ v, rfl⟩
  -- The common chart: pullback of the dense open immersion of `V` along `jU`.
  let U : Scheme.{u} := hbJ.rep.pullback jU
  let i : U ⟶ b.2.2.1 := hbJ.rep.fst' jU
  let js : U ⟶ O := hbJ.rep.snd jU
  let j : U ⟶ a.2.2.1 := js ≫ ι
  have hiopen : IsOpenImmersion i := by
    show IsOpenImmersion (hbJ.rep.fst' jU)
    rw [← hbJ.rep.symmetry_snd (g := jU) hjUopen.rep]
    have := hjUopen.property_snd b.2.2.2.1
    infer_instance
  have hjopenjs : IsOpenImmersion js := hbJ.property_snd jU
  have hjopen : IsOpenImmersion j := by
    haveI : IsOpenImmersion js := hjopenjs
    haveI : IsOpenImmersion ι := hιopen
    infer_instance
  have hidense : DenseRange i := by
    show DenseRange (hbJ.rep.fst' jU)
    have hdenseOther : DenseRange (hjUopen.rep.snd b.2.2.2.1) :=
      pullbackSnd_denseRange jU hjUopen b.2.2.2.1 hbJ hjUdense
    have hsymSurj : Function.Surjective (hbJ.rep.symmetry (g := jU) hjUopen.rep) :=
      (Scheme.Hom.homeomorph (hbJ.rep.symmetry (g := jU) hjUopen.rep)).surjective
    have hfeq : ⇑(hbJ.rep.symmetry (g := jU) hjUopen.rep ≫ hjUopen.rep.snd b.2.2.2.1) =
        ⇑(hjUopen.rep.snd b.2.2.2.1) ∘ ⇑(hbJ.rep.symmetry (g := jU) hjUopen.rep) :=
      funext fun x => Scheme.Hom.comp_apply _ _ x
    unfold DenseRange at hdenseOther ⊢
    rw [← hbJ.rep.symmetry_snd (g := jU) hjUopen.rep, hfeq, Set.range_comp,
      hsymSurj.range_eq, Set.image_univ]
    exact hdenseOther
  have hjdensejs : DenseRange js := pullbackSnd_denseRange b.2.2.2.1 hbJ jU hjUopen hdW
  have hιdense : DenseRange ι :=
    hιopen.isOpen_range.dense ⟨ι (Classical.choice hOne), Classical.choice hOne, rfl⟩
  have hjdense : DenseRange j :=
    hιdense.comp hjdensejs (AlgebraicGeometry.Scheme.Hom.continuous ι)
  haveI : Nonempty U := hidense.nonempty
  have hUint : AlgebraicGeometry.IsIntegral U := isIntegral_of_isOpenImmersion i
  have hchart : yoneda.map i ≫ b.2.2.2.1 ≫ c.left.hom = yoneda.map j ≫ a.2.2.2.1 := by
    show yoneda.map (hbJ.rep.fst' jU) ≫ b.2.2.2.1 ≫ c.left.hom =
      yoneda.map (hbJ.rep.snd jU ≫ ι) ≫ a.2.2.2.1
    have hw : yoneda.map (hbJ.rep.fst' jU) ≫ b.2.2.2.1 =
        yoneda.map (hbJ.rep.snd jU) ≫ jU := by
      simpa [hbJ.rep.map_fst' jU] using hbJ.rep.w jU
    calc yoneda.map (hbJ.rep.fst' jU) ≫ b.2.2.2.1 ≫ c.left.hom
        = (yoneda.map (hbJ.rep.fst' jU) ≫ b.2.2.2.1) ≫ c.left.hom :=
          (Category.assoc _ _ _).symm
      _ = (yoneda.map (hbJ.rep.snd jU) ≫ jU) ≫ c.left.hom := by rw [hw]
      _ = yoneda.map (hbJ.rep.snd jU) ≫ (jU ≫ c.left.hom) := Category.assoc _ _ _
      _ = yoneda.map (hbJ.rep.snd jU) ≫ (yoneda.map ι ≫ a.2.2.2.1) := by rw [hjUeq]
      _ = yoneda.map (hbJ.rep.snd jU ≫ ι) ≫ a.2.2.2.1 := by
          simp [yoneda.map_comp, Category.assoc]
  haveI : IsOpenImmersion i := hiopen
  haveI : IsOpenImmersion j := hjopen
  haveI : AlgebraicGeometry.IsIntegral U := hUint
  have hidom : IsDominant i := ⟨hidense⟩
  have hjdom : IsDominant j := ⟨hjdense⟩
  haveI : IsDominant i := hidom
  haveI : IsDominant j := hjdom
  have hiso : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) :=
    HodgeAtoms.AlgebraicCycle.NormPushforward.isIso_functionFieldMap_of_isOpenImmersion i
  have hjiso : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap j) :=
    HodgeAtoms.AlgebraicCycle.NormPushforward.isIso_functionFieldMap_of_isOpenImmersion j
  let ecat : substackFunctionField X Wbar ≅
      substackFunctionField (Z₀.openComplement X).1 W :=
    (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap j)).trans
      (asIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap i)).symm
  refine ⟨ecat.commRingCatIsoToRingEquiv, ?_⟩
  refine (substackFunctionFieldPullback_def X (Z₀.openComplement X).1 Wbar W r
    ecat.commRingCatIsoToRingEquiv.toRingHom).mpr
    ⟨c, U, i, j, hcmod, hchart, hiopen, hidense, hUint, hidom, hjdom, ?_⟩
  intro _ _ _ x
  have hx : ecat.commRingCatIsoToRingEquiv.toRingHom x =
      @CategoryTheory.inv _ _ _ _
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) hiso
        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap j) x) := rfl
  rw [hx]
  exact CategoryTheory.IsIso.inv_hom_id_apply
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap i)
    ((AlgebraicGeometry.Scheme.Hom.functionFieldMap j) x)

end HodgeAtoms.Stack
