module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_factor_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.components_dominate
import HodgeAtoms.Nodes.«def».chow.pushforward_div_norm.coheight_one
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry_public.representedCommonOpen_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.chart_pullback_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.chart_coarse_dense

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The geometric pullback chart for one reduced inverse-image component: the morphism
`Z → W`, the induced coarse-space morphism, and the common dominant chart into the
selected coarse dense affine opens defining the pullback of rational functions. -/
@[blueprint "flat_pullback_normalized_divisor_local_orders_chart"]
theorem flat_pullback_normalized_divisor_local_orders_chart
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (W : IntegralClosedSubstack Y)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z) :
    let AW := selectedCoarseDenseAffineOpen Y W
    let AZ := selectedCoarseDenseAffineOpen X Z
    have : AlgebraicGeometry.IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties Y W).2.2
    have : AlgebraicGeometry.IsIntegral AZ.2.2.1 := (selectedCoarseDenseAffineOpen_properties X Z).2.2
    ∃ (φ : substackFunctionField Y W →+* substackFunctionField X Z)
      (fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
      (c : AZ.1 ⟶ AW.1)
      (U : Scheme.{u}) (i : U ⟶ AZ.2.2.1) (j : U ⟶ AW.2.2.1),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
        ((ClosedSubstack.inclusionOver X Z.W).left.vcomp f.left)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (AZ.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
        (fZ.left.vcomp AW.2.1.left)) ∧
      yoneda.map i ≫ AZ.2.2.2.1 ≫ c.left.hom = yoneda.map j ≫ AW.2.2.2.1 ∧
      IsOpenImmersion i ∧ DenseRange i ∧ AlgebraicGeometry.IsIntegral U ∧ IsDominant i ∧ IsDominant j ∧
      ∀ [AlgebraicGeometry.IsIntegral U] [IsDominant i] [IsDominant j] (x : substackFunctionField Y W),
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (φ x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap j) x := by
  classical
  -- Step 1: the lift `fZ : Z → W` from containment in the inverse image.
  let fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y) :=
    ClosedSubstack.liftOver Z.W W.W f (by
      intro T w
      exact isContainedInInverseImage_apply hZ.1 T
        (((ClosedSubstack.inclusionOver X Z.W).left.app T).toFunctor.obj w) w.2)
  have hfZmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
      ((ClosedSubstack.inclusionOver X Z.W).left.vcomp f.left)) := by
    have heq : fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left =
        (ClosedSubstack.inclusionOver X Z.W).left.vcomp f.left :=
      ClosedSubstack.lift_comp_inclusion W.W _ _
    exact ⟨heq ▸ Pseudofunctor.StrongTrans.Modification.id _⟩
  let AW := selectedCoarseDenseAffineOpen Y W
  let AZ := selectedCoarseDenseAffineOpen X Z
  have hZdm : IsDeligneMumford (Z.W.toStackOver X).X := AZ.2.2.2.2.1
  have hZsep : dmFiniteTypeProperStacks.IsSeparatedStack (Z.W.toStackOver X) :=
    AZ.2.2.2.2.2.1
  have hZft : dmFiniteTypeProperStacks.IsFiniteTypeStack (Z.W.toStackOver X) :=
    AZ.2.2.2.2.2.2.1
  have hZcoarse : coarseModuliSpaceDMStack (Z.W.toStackOver X) hZdm hZsep hZft
      AZ.1.left AZ.2.1.left := AZ.2.2.2.2.2.2.2.1
  let fZW : StackOver.Hom (Z.W.toStackOver X) (StackOver.ofAlgSpace AW.1) :=
    show StackOver.toOver (Z.W.toStackOver X) ⟶
        StackOver.toOver (StackOver.ofAlgSpace AW.1) from
      (show StackOver.toOver (Z.W.toStackOver X) ⟶
          StackOver.toOver (W.W.toStackOver Y) from fZ) ≫
        (show StackOver.toOver (W.W.toStackOver Y) ⟶
          StackOver.toOver (StackOver.ofAlgSpace AW.1) from AW.2.1)
  let cdata := coarseModuliFactorOver (X := Z.W.toStackOver X) (A := AW.1)
    ⟨hZdm, hZsep, hZft⟩ AZ.2.1 hZcoarse fZW
  let c : AZ.1 ⟶ AW.1 := cdata.1
  have hcmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (AZ.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
      (fZ.left.vcomp AW.2.1.left)) := cdata.2
  -- Step 3: density of the coarse composite, from flatness (child lemma).
  have hgdense : DenseRange (Points.map (AZ.2.2.2.1 ≫ c.left.hom)) :=
    flatPullback_chart_coarse_dense K hX hY f hf W Z hZ fZ hfZmod c hcmod
  -- Step 4: the common chart `U`, the represented pullback (child lemma).
  have : AlgebraicGeometry.IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties Y W).2.2
  have : AlgebraicGeometry.IsIntegral AZ.2.2.1 := (selectedCoarseDenseAffineOpen_properties X Z).2.2
  have hjW : (@IsOpenImmersion).presheaf AW.2.2.2.1 :=
    AW.2.2.2.2.2.2.2.2.2.1
  have hdW : DenseRange (Points.map AW.2.2.2.1) :=
    AW.2.2.2.2.2.2.2.2.2.2
  obtain ⟨U, i, j, hchart, hiopen, hidense, hUint, hidom, hjdom⟩ :=
    chartPullbackOpen_of_dense AZ.2.2.2.1 AW.2.2.2.1 hjW hdW c.left.hom hgdense
  have : IsOpenImmersion i := hiopen
  have : IsDominant i := hidom
  have : IsDominant j := hjdom
  have : AlgebraicGeometry.IsIntegral U := hUint
  have hiso : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) :=
    HodgeAtoms.AlgebraicCycle.NormPushforward.isIso_functionFieldMap_of_isOpenImmersion i
  let φcat : substackFunctionField Y W ⟶ substackFunctionField X Z :=
    AlgebraicGeometry.Scheme.Hom.functionFieldMap j ≫
      @CategoryTheory.inv _ _ _ _ (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) hiso
  let φ : substackFunctionField Y W →+* substackFunctionField X Z := φcat.hom
  have hφ : ∀ [AlgebraicGeometry.IsIntegral U] [IsDominant i] [IsDominant j]
      (x : substackFunctionField Y W),
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (φ x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap j) x := by
    intro _ _ _ x
    exact CategoryTheory.IsIso.inv_hom_id_apply
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap i)
      ((AlgebraicGeometry.Scheme.Hom.functionFieldMap j) x)
  exact ⟨φ, fZ, c, U, i, j, hfZmod, hcmod, hchart, hiopen, hidense, hUint, hidom, hjdom,
    hφ⟩

end HodgeAtoms.Stack
