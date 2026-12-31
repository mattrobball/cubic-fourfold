module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
public import TauCeti.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- A component generic point in an étale pullback chart of an integral closed substack
maps to a generic point of the substack's closed support in the ambient stack. -/
@[blueprint "divisor_chart_generic_point_support"]
theorem divisorChartGenericPoint_isGenericPoint {B : Scheme.{u}} [IsLocallyNoetherian B]
    (S : StackOver B) (D : IntegralClosedSubstack S) :
    ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) S.X)
      (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
      (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
      (Z : Scheme.{u}) (j : Z ⟶ U) (hClosed : AlgebraicGeometry.IsClosedImmersion j)
      (e : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack Z).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver S D.W).left p))
      (hCompat : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (φ : (schemeStack Z).toSchPseudofunctor.obj T),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.inclusionOver S D.W).left p).app T).toFunctor.obj
              ((e.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ j)
      (z : Z) (hGeneric : ∃ C ∈ irreducibleComponents Z, IsGenericPoint z C),
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology S.X)
        (StackPoints.ofScheme p (j z)) (Set.range D.W.pointsMap) := by
  intro U p hEt hSurj Z j hClosed e hCompat z hGeneric
  classical
  have hSm : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    refine ⟨hEt.1, hEt.2.1, ?_⟩
    intro T t
    obtain ⟨R, hR⟩ := hEt.2.2 T t
    obtain ⟨π, hπ⟩ := hR
    refine ⟨R, ⟨π, ?_⟩⟩
    haveI : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact inferInstance
  let A : SmoothAtlas S.X.toSchPseudofunctor := ⟨U, p, hSm, hSurj⟩
  have hAtlas := points_atlas_and_space_agreement.2 A
  have hOpen : IsOpenMap (StackPoints.ofScheme p) := hAtlas.2.1
  have hContinuous : Continuous (StackPoints.ofScheme p) := hAtlas.1
  let f : U ⟶ B := S.str ((p.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
  have hf : LocallyOfFiniteType f := chart_locallyOfFiniteType S D.isFiniteType U p hEt
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian j
  obtain ⟨C, hC, hGenericC⟩ := hGeneric
  obtain ⟨x, hxInterior⟩ :=
    TauCeti.AlgebraicGeometry.nonempty_interior_of_mem_irreducibleComponents hC
  have hxC : x ∈ C := interior_subset hxInterior
  have hzInterior : z ∈ interior C :=
    (hGenericC.specializes hxC).mem_open isOpen_interior hxInterior
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points S.X) :=
    dmFiniteTypeProperStacks.pointsTopology S.X
  have hEmbed := D.W.pointsMap_embedding
  have hRangeClosed := D.W.pointsMap_isClosed_range
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology D.W.toStack
  haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points D.W.toStack) := D.irreducible
  have hRangeIrreducible : IsIrreducible (Set.range D.W.pointsMap) := by
    have hUniv : IsIrreducible
        (Set.univ : Set (dmFiniteTypeProperStacks.points D.W.toStack)) :=
      IrreducibleSpace.isIrreducible_univ _
    simpa only [Set.image_univ] using
      hUniv.image D.W.pointsMap hEmbed.continuous.continuousOn
  let ι := (ClosedSubstack.inclusionOver S D.W).left
  let p' : StackInGroupoids.Hom (schemeStack U) S.toOver.left := p
  let fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ι p'
  let snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ι p'
  let q : StackInGroupoids.Hom (schemeStack Z) D.W.toStack := e.hom ≫ fst
  have hFstEt : IsRepresentableWith (HoldsViaSome @Etale)
      fst :=
    twoFibreProductFst_isRepresentableWith _ _ hEt
  have hFstSurj : IsRepresentableWith (HoldsViaSome @Surjective)
      fst :=
    twoFibreProductFst_isRepresentableWith _ _ hSurj
  have hqEt : IsRepresentableWith (HoldsViaSome @Etale) q :=
    IsRepresentableWith.comp_equivalence e hFstEt
  have hqSurj : IsRepresentableWith (HoldsViaSome @Surjective) q :=
    IsRepresentableWith.comp_equivalence e hFstSurj
  have hqSmooth : IsRepresentableWith (HoldsViaSome @Smooth) q := by
    refine ⟨hqEt.1, hqEt.2.1, ?_⟩
    intro T t
    obtain ⟨R, hR⟩ := hqEt.2.2 T t
    obtain ⟨π, hπ⟩ := hR
    haveI : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, ⟨π, inferInstance⟩⟩
  let A_D : SmoothAtlas D.W.toStack.toSchPseudofunctor := ⟨Z, q, hqSmooth, hqSurj⟩
  have hqAtlas := points_atlas_and_space_agreement.2 A_D
  let jMap : StackInGroupoids.Hom (schemeStack Z) (schemeStack U) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map j)
  let T : LocallyDiscrete Scheme.{u}ᵒᵖ := .mk (op Z)
  let φ : (schemeStack Z).toSchPseudofunctor.obj T := ⟨⟨𝟙 Z⟩⟩
  let x := (e.hom.app T).toFunctor.obj φ
  let a := (ι.app T).toFunctor.obj ((fst.app T).toFunctor.obj x)
  let b := (p.app T).toFunctor.obj ((jMap.app T).toFunctor.obj φ)
  have hab : a ≅ b := by
    have hcomm : a ≅ (p.app T).toFunctor.obj ((snd.app T).toFunctor.obj x) :=
      by
        change (ι.app T).toFunctor.obj x.fst ≅ (p'.app T).toFunctor.obj x.snd
        exact x.iso
    have hsnd : (snd.app T).toFunctor.obj x = (jMap.app T).toFunctor.obj φ := by
      apply congrArg (fun g : Z ⟶ U => (show ULift.{u + 1} (Discrete (Z ⟶ U)) from ⟨⟨g⟩⟩)
        )
      exact hCompat T φ
    simpa [b, hsnd] using hcomm
  have hqComp : D.W.pointsMap (StackPoints.ofScheme q z) =
      StackPoints.ofScheme p (j z) := by
    have hleft : D.W.pointsMap (StackPoints.ofScheme q z) = StackPoints.ofObj a z := rfl
    have hmid : StackPoints.ofObj a z = StackPoints.ofObj b z :=
      coarseGenericPoint_eq_of_iso a b hab z
    have hright : StackPoints.ofObj b z = StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.vcomp jMap p) z := by
      rw [StackPoints.ofScheme_eq_ofObj]
      rfl
    have hpre : StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp jMap p') z =
        StackPoints.ofScheme p (j z) :=
      (StackPoints.ofScheme_precomp p' j z).trans (by rfl)
    exact hleft.trans (hmid.trans (hright.trans hpre))
  let f : Z → dmFiniteTypeProperStacks.points D.W.toStack :=
    dmFiniteTypeProperStacks.pointOfScheme D.W.toStack A_D.U A_D.map
  have hOpenImage : IsOpen (f '' interior C) :=
    hqAtlas.2.1 _ isOpen_interior
  have hneImage : (f '' interior C).Nonempty :=
    ⟨f z, ⟨z, hzInterior, rfl⟩⟩
  have hDenseOpen : Dense (f '' interior C) :=
    hOpenImage.dense hneImage
  have hDenseC : Dense (f '' C) :=
    hDenseOpen.mono (Set.image_mono interior_subset)
  have hGenericQ : @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
      (f z) Set.univ := by
    have hImage := hGenericC.image hqAtlas.1
    simpa [f, hDenseC.closure_eq] using hImage
  have hGenericRange : @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology S.X)
      (D.W.pointsMap (f z)) (Set.range D.W.pointsMap) := by
    simpa only [Set.image_univ, hRangeClosed.closure_eq] using
      hGenericQ.image hEmbed.continuous
  have hpoint : D.W.pointsMap (f z) = StackPoints.ofScheme p (j z) :=
    (congrArg D.W.pointsMap (show f z = StackPoints.ofScheme q z from rfl)).trans hqComp
  simpa only [hpoint] using hGenericRange

end HodgeAtoms.Stack.IntegralSubstack
