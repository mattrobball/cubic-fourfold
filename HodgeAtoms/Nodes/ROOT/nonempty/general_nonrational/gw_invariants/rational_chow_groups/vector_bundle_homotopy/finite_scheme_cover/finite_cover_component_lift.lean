module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.image_dimension_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_point_over_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_component_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Triangulated.Subcategory

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "schemeOverAsStack" Z =>
  StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

open IntegralSubstack

/-- A finite surjective scheme cover lifts integral closed substacks: for every integral closed
substack `W` of `X` there are an integral closed substack `D` of the cover source and a morphism
`r : D ⟶ W` over the base such that `D` has the same dimension as `W`, the composite of `r` with
the inclusion of `W` is isomorphic to the composite of the inclusion of `D` with `p`, and the
image of the map on points of `r` is dense in the point space of `W`. -/
@[blueprint "finite_cover_component_lift"]
theorem finiteCover_componentLift {k : Type u} [Field k]
    (X : StackOver (Spec (CommRingCat.of k)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (Z : Over (Spec (CommRingCat.of k)))
    (p : StackOver.Hom (schemeOverAsStack Z) X)
    (hcover : IsFiniteSurjectiveSchemeCoverDMStack X Z p)
    (hZ : IsDeligneMumford (schemeOverAsStack Z).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (schemeOverAsStack Z) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (schemeOverAsStack Z))
    (hp : IsProperMorphismDMStacks hZ hX p)
    (W : IntegralClosedSubstack X) :
    ∃ (D : IntegralClosedSubstack (schemeOverAsStack Z))
      (r : StackOver.Hom (D.W.toStackOver (schemeOverAsStack Z)) (W.W.toStackOver X)),
      D.dimension = W.dimension ∧
      Nonempty (((show D.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
          r.left) ≫
          (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (W.W.inclusionOver X).left)) ≅
        (show D.W.toStack.toSchPseudofunctor ⟶ (schemeOverAsStack Z).X.toSchPseudofunctor from
          (D.W.inclusionOver (schemeOverAsStack Z)).left) ≫
          (show (schemeOverAsStack Z).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            p.left)) ∧
      @Dense (dmFiniteTypeProperStacks.points W.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        {y | ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points W.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
  classical
  -- The point over the generic point from the previous child.
  obtain ⟨z, η, hzmap, hηgeneric⟩ := finiteCover_point_overGeneric X hX Z p hcover hZ hp W
  -- `T := closure {z}` in the point space of the cover source.
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let T : Set (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) := closure {z}
  have hTclosed : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology (schemeOverAsStack Z).X) T :=
    isClosed_closure
  have hTirr : @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology (schemeOverAsStack Z).X) T :=
    isIrreducible_singleton.closure
  obtain ⟨D, hD⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible
    (schemeOverAsStack Z) hZ T hTclosed hTirr
  -- The composite of restrictions, as a morphism to `X`.
  let φ : StackInGroupoids.Hom D.W.toStack X.X :=
    Pseudofunctor.StrongTrans.vcomp (D.W.inclusionOver (schemeOverAsStack Z)).left p.left
  -- The points-map criterion: every field point of the total cover over `W` lies over `W`.
  have hmemF : ∀ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
      W.W.objects.prop ⟨op a.S⟩ ((φ.app ⟨op a.S⟩).toFunctor.obj a.x) := by
    intro a
    let aZ : StackFieldPoint (schemeOverAsStack Z).X.toSchPseudofunctor :=
      ⟨a.S, a.isSpecOfField,
        ((D.W.inclusionOver (schemeOverAsStack Z)).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩
    have hz_aZ : (Quot.mk _ aZ : dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) ∈ T := by
      apply (hD aZ).1
      exact a.x.property
    -- The continuous points map sends the class of `aZ` into `closure {p z}`.
    set f := Classical.choose (exists_continuous_points_map_mk p.left) with hf
    have hfcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology (schemeOverAsStack Z).X)
        (dmFiniteTypeProperStacks.pointsTopology X.X) f :=
      (Classical.choose_spec (exists_continuous_points_map_mk p.left)).1
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hsub : closure ({z} : Set (dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X)) ⊆
        f ⁻¹' closure {f z} :=
      closure_minimal (Set.singleton_subset_iff.mpr (subset_closure rfl))
        (isClosed_closure.preimage hfcont)
    have himg : f (Quot.mk _ aZ) ∈ closure {f z} := hsub hz_aZ
    -- `f z` is the inclusion of the generic point, whose point-space is in the closed range.
    obtain ⟨ι, hιclosed, hιspec⟩ := W.W.exists_isClosedEmbedding_points
    have hfι : f z = ι η := by
      obtain ⟨a₀, ha₀⟩ := Quot.exists_rep η
      have hs1 : (Classical.choose (exists_continuous_points_map_mk (W.W.inclusionOver X).left))
            (Quot.mk _ a₀) =
          Quot.mk _ ⟨a₀.S, a₀.isSpecOfField,
            ((W.W.inclusionOver X).left.app ⟨op a₀.S⟩).toFunctor.obj a₀.x⟩ :=
        (Classical.choose_spec (exists_continuous_points_map_mk (W.W.inclusionOver X).left)).2 a₀
      have hAIm2 : ι (Quot.mk _ a₀) = Quot.mk _ ⟨a₀.S, a₀.isSpecOfField, a₀.x.obj⟩ := hιspec a₀
      have hsnd :
          (Quot.mk _ ⟨a₀.S, a₀.isSpecOfField,
            ((W.W.inclusionOver X).left.app ⟨op a₀.S⟩).toFunctor.obj a₀.x⟩ :
            dmFiniteTypeProperStacks.points X.X) =
          Quot.mk _ ⟨a₀.S, a₀.isSpecOfField, a₀.x.obj⟩ :=
        Quot.sound ⟨a₀.S, a₀.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
      rw [hzmap, ← ha₀]
      exact hs1.trans (hsnd.trans hAIm2.symm)
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hclrange : closure ({f z} : Set (dmFiniteTypeProperStacks.points X.X)) ⊆
        Set.range ι :=
      closure_minimal (Set.singleton_subset_iff.mpr ⟨η, hfι.symm⟩) hιclosed.isClosed_range
    have himg2 : f (Quot.mk _ aZ) ∈ Set.range ι := hclrange himg
    obtain ⟨b, hb⟩ := himg2
    obtain ⟨y, hy⟩ := Quot.exists_rep b
    have hAIm : ι (Quot.mk _ y) = Quot.mk _ ⟨y.S, y.isSpecOfField, y.x.obj⟩ := hιspec y
    have hAIm2 : f (Quot.mk _ aZ) =
        Quot.mk _ ⟨aZ.S, aZ.isSpecOfField, (p.left.app ⟨op aZ.S⟩).toFunctor.obj aZ.x⟩ :=
      (Classical.choose_spec (exists_continuous_points_map_mk p.left)).2 aZ
    -- The two `X`-field points therefore have the same class.
    have hab : (Quot.mk _ ⟨a.S, a.isSpecOfField,
            (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
          dmFiniteTypeProperStacks.points X.X) =
        Quot.mk _ ⟨y.S, y.isSpecOfField, y.x.obj⟩ := by
      have e0 : (Quot.mk _ ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
          dmFiniteTypeProperStacks.points X.X) =
          Quot.mk _ ⟨aZ.S, aZ.isSpecOfField, (p.left.app ⟨op aZ.S⟩).toFunctor.obj aZ.x⟩ := rfl
      exact e0.trans (hAIm2.symm.trans (hb.symm.trans ((congrArg ι hy.symm).trans hAIm)))
    exact ClosedSubstack.mem_of_points_eq W.W
      ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩
      ⟨y.S, y.isSpecOfField, y.x.obj⟩ hab y.x.property
  -- Lift the restriction of `p` to a morphism `r : D ⟶ W`.
  have hmem := IntegralClosedSubstack.map_mem_of_fieldPoints D φ W.W hmemF
  let r := D.W.liftOver W.W p hmem
  -- The diagram `r ≫ incl_W = incl_D ≫ p` is an iso.
  have hfac := W.W.lift_comp_inclusion φ hmem
  have hcomm : Nonempty (((show D.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
        r.left) ≫
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left)) ≅
      (show D.W.toStack.toSchPseudofunctor ⟶ (schemeOverAsStack Z).X.toSchPseudofunctor from
        (D.W.inclusionOver (schemeOverAsStack Z)).left) ≫
        (show (schemeOverAsStack Z).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          p.left)) := ⟨eqToIso hfac⟩
  -- The image on points is dense: the point `z` is a field point of `D` over the generic point.
  obtain ⟨ι, hιclosed, hιspec⟩ := W.W.exists_isClosedEmbedding_points
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let rz : StackFieldPoint (schemeOverAsStack Z).X.toSchPseudofunctor := Quot.out z
  have hrzD : D.W.objects.prop ⟨op rz.S⟩ rz.x := by
    apply (hD rz).2
    have h1 : (Quot.mk _ rz : dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X) = z :=
      Quot.out_eq z
    rw [h1]
    exact subset_closure rfl
  let aD : StackFieldPoint D.W.toStack.toSchPseudofunctor :=
    ⟨rz.S, rz.isSpecOfField, ⟨rz.x, hrzD⟩⟩
  let ar : StackFieldPoint W.W.toStack.toSchPseudofunctor :=
    ⟨aD.S, aD.isSpecOfField, (r.left.app ⟨op aD.S⟩).toFunctor.obj aD.x⟩
  have hs1 : (Classical.choose (exists_continuous_points_map_mk (W.W.inclusionOver X).left))
      (Quot.mk _ ar) =
      Quot.mk _ ⟨aD.S, aD.isSpecOfField,
        ((W.W.inclusionOver X).left.app ⟨op aD.S⟩).toFunctor.obj
          ((r.left.app ⟨op aD.S⟩).toFunctor.obj aD.x)⟩ :=
    (Classical.choose_spec (exists_continuous_points_map_mk (W.W.inclusionOver X).left)).2 ar
  have hs3 : (Classical.choose (exists_continuous_points_map_mk p.left))
      (Quot.mk _ rz) =
      Quot.mk _ ⟨rz.S, rz.isSpecOfField, (p.left.app ⟨op rz.S⟩).toFunctor.obj rz.x⟩ :=
    (Classical.choose_spec (exists_continuous_points_map_mk p.left)).2 rz
  have ecanon := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (eqToIso hfac) ⟨op aD.S⟩)).app aD.x
  have hfac_app : ((W.W.inclusionOver X).left.app ⟨op aD.S⟩).toFunctor.obj
        ((r.left.app ⟨op aD.S⟩).toFunctor.obj aD.x) ≅ (p.left.app ⟨op rz.S⟩).toFunctor.obj rz.x :=
    ecanon.trans (Iso.refl _)
  have hfull :
      (X.X.toSchPseudofunctor.map (𝟙 rz.S).op.toLoc).toFunctor.obj
        ((r.left.app ⟨op aD.S⟩).toFunctor.obj aD.x).obj ≅
        (X.X.toSchPseudofunctor.map (𝟙 rz.S).op.toLoc).toFunctor.obj
          ((p.left.app ⟨op rz.S⟩).toFunctor.obj rz.x) :=
    (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId ⟨op rz.S⟩)).app _
      ≪≫ hfac_app
      ≪≫ ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId ⟨op rz.S⟩)).app _).symm
  have hmap : ι (Quot.mk _ ar) =
      Quot.mk _ ⟨aD.S, aD.isSpecOfField, ((r.left.app ⟨op aD.S⟩).toFunctor.obj aD.x).obj⟩ :=
    hιspec ar
  have hchoose : (Classical.choose (exists_continuous_points_map_mk (W.W.inclusionOver X).left))
      η = ι η := by
    obtain ⟨a₀, ha₀⟩ := Quot.exists_rep η
    have hs1 : (Classical.choose (exists_continuous_points_map_mk (W.W.inclusionOver X).left))
        (Quot.mk _ a₀) =
        Quot.mk _ ⟨a₀.S, a₀.isSpecOfField,
          ((W.W.inclusionOver X).left.app ⟨op a₀.S⟩).toFunctor.obj a₀.x⟩ :=
      (Classical.choose_spec (exists_continuous_points_map_mk (W.W.inclusionOver X).left)).2 a₀
    have hAIm2 : ι (Quot.mk _ a₀) = Quot.mk _ ⟨a₀.S, a₀.isSpecOfField, a₀.x.obj⟩ := hιspec a₀
    have hsnd :
        (Quot.mk _ ⟨a₀.S, a₀.isSpecOfField,
          ((W.W.inclusionOver X).left.app ⟨op a₀.S⟩).toFunctor.obj a₀.x⟩ :
          dmFiniteTypeProperStacks.points X.X) =
        Quot.mk _ ⟨a₀.S, a₀.isSpecOfField, a₀.x.obj⟩ :=
      Quot.sound ⟨a₀.S, a₀.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
    rw [← ha₀]
    exact hs1.trans (hsnd.trans hAIm2.symm)
  have hEqD : ι (Quot.mk _ ar) = ι η := by
    have hcls :
        (Quot.mk _ ⟨aD.S, aD.isSpecOfField,
          ((r.left.app ⟨op aD.S⟩).toFunctor.obj aD.x).obj⟩ :
          dmFiniteTypeProperStacks.points X.X) =
        Quot.mk _ ⟨rz.S, rz.isSpecOfField, (p.left.app ⟨op rz.S⟩).toFunctor.obj rz.x⟩ :=
      Quot.sound ⟨rz.S, rz.isSpecOfField, 𝟙 _, 𝟙 _, ⟨hfull⟩⟩
    have hs3' : (Classical.choose (exists_continuous_points_map_mk p.left)) (Quot.mk _ rz) =
        Quot.mk _ ⟨rz.S, rz.isSpecOfField, (p.left.app ⟨op rz.S⟩).toFunctor.obj rz.x⟩ :=
      (Classical.choose_spec (exists_continuous_points_map_mk p.left)).2 rz
    have htrans : (Classical.choose (exists_continuous_points_map_mk p.left))
        (Quot.mk _ rz) = ι η := by
      refine Eq.trans (congrArg _ (Quot.out_eq z)) ?_
      exact hzmap.trans hchoose
    exact hmap.trans (hcls.trans (hs3'.symm.trans htrans))
  have hηmem : η ∈ {y | ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
      y = (show dmFiniteTypeProperStacks.points W.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    have hEq : η =
        (show dmFiniteTypeProperStacks.points W.W.toStack from
          Quot.mk _ ⟨aD.S, aD.isSpecOfField, (r.left.app ⟨op aD.S⟩).toFunctor.obj aD.x⟩) :=
      (hιclosed.isEmbedding.injective hEqD).symm
    rw [hEq]
    exact ⟨aD, rfl⟩
  have hDense : @Dense (dmFiniteTypeProperStacks.points W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      {y | ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points W.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hScl : closure {η} ⊆ closure {y | ∃ a : StackFieldPoint D.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points W.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} :=
        closure_mono (Set.singleton_subset_iff.mpr hηmem)
    rw [hηgeneric] at hScl
    exact dense_iff_closure_eq.mpr ((hScl.antisymm (Set.subset_univ _)).symm)
  -- Dimension: `image_dimension_le` gives `W.dimension ≤ D.dimension` from properness + density.
  have hDprops := closedSubstack_inherits_stack_properties (schemeOverAsStack Z) D
  have hWprops := closedSubstack_inherits_stack_properties X W
  have hrproper : IsProperMorphismDMStacks hDprops hWprops r :=
    isProperMorphismDMStacks_of_closedSubstacks hZ hX p hp D.W W.W hDprops hWprops r hcomm
  have hWleD : W.dimension ≤ D.dimension := image_dimension_le D W r hrproper hDense
  have hDleW : D.dimension ≤ W.dimension :=
    finite_cover_component_dimension X hX Z p hcover hZ W D z η hD hzmap hηgeneric
  exact ⟨D, r, le_antisymm hDleW hWleD, hcomm, hDense⟩

end HodgeAtoms.Stack
