module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.finite_image_closure_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_substack_dimension_le
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Lower bound for the dimension of the minimal image divisor: a proper minimal closed
substack of the target normalization source containing the image of `E` has dimension at
least `k`, because the fibres of the lift `g` have dimension at most `n` (flatness of pure
relative dimension `n`, transported through the finite normalization maps). -/
@[blueprint "flat_pullback_normalized_divisor_component_image_dimension_ge"]
theorem flat_pullback_normalized_divisor_component_image_dimension_ge
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (g : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hg : Nonempty
      ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left))
    (E : IntegralClosedSubstack N.source)
    (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥)
    (D : IntegralClosedSubstack ν.source)
    (hcont : IsContainedInInverseImage
      ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) D.W
      (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (hmin : ∀ V : ClosedSubstack ν.source.X, V ≤ D.W → V ≠ D.W →
      ¬ IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (hne : D.W.objects.prop ≠ ⊤) :
    ((k.toNat : ℕ∞) : WithBot ℕ∞) ≤ D.dimension := by
  classical
  -- Image closures under the two finite normalization maps (child C).
  obtain ⟨E', hE'dim, hE'field⟩ := finite_image_closure_dimension K hX Z N E
  obtain ⟨F, hFdim, hFfield⟩ := finite_image_closure_dimension K hY W ν D
  -- Points-map API helpers.
  have hchoose : ∀ {U V : StackInGroupoids.{u}} (θ : StackInGroupoids.Hom U V),
      Classical.choose (stackPoints_map_continuous θ) = stackPointsMap θ := by
    intro U V θ
    funext p
    induction p using Quot.ind with
    | _ a =>
      obtain ⟨S', hS', x'⟩ := a
      rw [(Classical.choose_spec (stackPoints_map_continuous θ)).2 ⟨S', hS', x'⟩,
        stackPointsMap_mk]
  have hcontSP : ∀ {U V : StackInGroupoids.{u}} (θ : StackInGroupoids.Hom U V),
      @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology U)
        (dmFiniteTypeProperStacks.pointsTopology V) (stackPointsMap θ) := by
    intro U V θ
    rw [← hchoose θ]
    exact (Classical.choose_spec (stackPoints_map_continuous θ)).1
  have hηmk : ∀ {U V : StackInGroupoids.{u}} (θ : StackInGroupoids.Hom U V)
      (a : StackFieldPoint U.toSchPseudofunctor),
      stackPointsMap θ (Quot.mk _ a : dmFiniteTypeProperStacks.points U) =
        (show dmFiniteTypeProperStacks.points V from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (θ.app ⟨op a.S⟩).toFunctor.obj a.x⟩) :=
    fun θ a => stackPointsMap_mk θ a.S a.isSpecOfField a.x
  -- Generic point of `E` and its images.
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points E.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology E.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology N.source.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology ν.source.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  letI : TopologicalSpace
      (dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver N.source E.W).X) :=
    dmFiniteTypeProperStacks.pointsTopology (ClosedSubstack.toStackOver N.source E.W).X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology X.toOver.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology Y.toOver.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology N.source.toOver.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology ν.source.toOver.left
  obtain ⟨η, hη⟩ := integral_points_generic E
  have hηcl : closure ({η} : Set (dmFiniteTypeProperStacks.points E.W.toStack)) = Set.univ :=
    hη.def
  obtain ⟨a0, ha0⟩ := Quot.exists_rep η
  set ηN : dmFiniteTypeProperStacks.points N.source.X :=
    stackPointsMap (ClosedSubstack.inclusionOver N.source E.W).left η with hηN_def
  set ηX : dmFiniteTypeProperStacks.points X.X :=
    stackPointsMap ((ClosedSubstack.inclusionOver N.source E.W).left ≫ N.nu.left ≫
      (ClosedSubstack.inclusionOver X Z.W).left) η with hηX_def
  set y : dmFiniteTypeProperStacks.points ν.source.X :=
    stackPointsMap ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
      (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) η with hy_def
  have hηNmk : ηN = (show dmFiniteTypeProperStacks.points N.source.X from
      Quot.mk _ ⟨a0.S, a0.isSpecOfField,
        ((ClosedSubstack.inclusionOver N.source E.W).left.app ⟨op a0.S⟩).toFunctor.obj a0.x⟩) := by
    show stackPointsMap (ClosedSubstack.inclusionOver N.source E.W).left η = _
    rw [← ha0]
    exact hηmk _ a0
  have hηX : ηX = stackPointsMap (N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left) ηN := by
    have step1 : ηX = (show dmFiniteTypeProperStacks.points X.X from
        Quot.mk _ ⟨a0.S, a0.isSpecOfField,
          (((ClosedSubstack.inclusionOver N.source E.W).left ≫ N.nu.left ≫
            (ClosedSubstack.inclusionOver X Z.W).left).app ⟨op a0.S⟩).toFunctor.obj a0.x⟩) := by
      show stackPointsMap ((ClosedSubstack.inclusionOver N.source E.W).left ≫ N.nu.left ≫
          (ClosedSubstack.inclusionOver X Z.W).left) η = _
      rw [← ha0]
      exact hηmk _ a0
    have step2 : stackPointsMap (N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left) ηN =
        (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨a0.S, a0.isSpecOfField,
            (((ClosedSubstack.inclusionOver N.source E.W).left ≫ N.nu.left ≫
              (ClosedSubstack.inclusionOver X Z.W).left).app ⟨op a0.S⟩).toFunctor.obj a0.x⟩) := by
      rw [hηNmk]
      exact hηmk _ ⟨a0.S, a0.isSpecOfField,
        ((ClosedSubstack.inclusionOver N.source E.W).left.app ⟨op a0.S⟩).toFunctor.obj a0.x⟩
    exact step1.trans step2.symm
  have hy_eq : y = stackPointsMap
      (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ηN := by
    have step1 : y = (show dmFiniteTypeProperStacks.points ν.source.X from
        Quot.mk _ ⟨a0.S, a0.isSpecOfField,
          (((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
            (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left).app ⟨op a0.S⟩).toFunctor.obj a0.x⟩) := by
      show stackPointsMap ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) η = _
      rw [← ha0]
      exact hηmk _ a0
    have step2 : stackPointsMap
          (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ηN =
        (show dmFiniteTypeProperStacks.points ν.source.X from
          Quot.mk _ ⟨a0.S, a0.isSpecOfField,
            (((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
              (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left).app ⟨op a0.S⟩).toFunctor.obj a0.x⟩) := by
      rw [hηNmk]
      exact hηmk _ ⟨a0.S, a0.isSpecOfField,
        ((ClosedSubstack.inclusionOver N.source E.W).left.app ⟨op a0.S⟩).toFunctor.obj a0.x⟩
    exact step1.trans step2.symm
  have hηY : stackPointsMap f.left ηX =
      stackPointsMap (ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left) y := by
    obtain ⟨hgiso⟩ := hg
    rw [hηX, hy_eq, hηNmk]
    have eL : stackPointsMap f.left
          (stackPointsMap (N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left)
            (show dmFiniteTypeProperStacks.points N.source.X from
              Quot.mk _ ⟨a0.S, a0.isSpecOfField,
                ((ClosedSubstack.inclusionOver N.source E.W).left.app ⟨op a0.S⟩).toFunctor.obj a0.x⟩)) =
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a0.S, a0.isSpecOfField,
            (((N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left) ≫ f.left).app ⟨op a0.S⟩).toFunctor.obj (((ClosedSubstack.inclusionOver N.source E.W).left.app ⟨op a0.S⟩).toFunctor.obj a0.x)⟩) := by
      have s1 := hηmk (N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left)
        ⟨a0.S, a0.isSpecOfField,
          ((ClosedSubstack.inclusionOver N.source E.W).left.app ⟨op a0.S⟩).toFunctor.obj a0.x⟩
      exact (congrArg (stackPointsMap f.left) s1).trans (hηmk f.left ⟨a0.S, a0.isSpecOfField,
        ((N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left).app ⟨op a0.S⟩).toFunctor.obj (((ClosedSubstack.inclusionOver N.source E.W).left.app ⟨op a0.S⟩).toFunctor.obj a0.x)⟩)
    have eR : stackPointsMap (ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left)
          (stackPointsMap (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)
            (show dmFiniteTypeProperStacks.points N.source.X from
              Quot.mk _ ⟨a0.S, a0.isSpecOfField,
                ((ClosedSubstack.inclusionOver N.source E.W).left.app ⟨op a0.S⟩).toFunctor.obj a0.x⟩)) =
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a0.S, a0.isSpecOfField,
            ((((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
                ν.nu.left) ≫ (ClosedSubstack.inclusionOver Y W.W).left).app ⟨op a0.S⟩).toFunctor.obj (((ClosedSubstack.inclusionOver N.source E.W).left.app ⟨op a0.S⟩).toFunctor.obj a0.x)⟩) := by
      have s1 := hηmk (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)
        ⟨a0.S, a0.isSpecOfField,
          ((ClosedSubstack.inclusionOver N.source E.W).left.app ⟨op a0.S⟩).toFunctor.obj a0.x⟩
      exact (congrArg (stackPointsMap (ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left)) s1).trans (hηmk (ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left)
        ⟨a0.S, a0.isSpecOfField,
          ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left).app ⟨op a0.S⟩).toFunctor.obj (((ClosedSubstack.inclusionOver N.source E.W).left.app ⟨op a0.S⟩).toFunctor.obj a0.x)⟩)
    rw [eL, eR]
    apply Quot.sound
    refine ⟨a0.S, a0.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    refine (Y.X.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
      ⟨(CategoryTheory.Pseudofunctor.StrongTrans.isoApp hgiso ⟨op a0.S⟩).inv.toNatTrans.app (((ClosedSubstack.inclusionOver N.source E.W).left.app ⟨op a0.S⟩).toFunctor.obj a0.x),
       (CategoryTheory.Pseudofunctor.StrongTrans.isoApp hgiso ⟨op a0.S⟩).hom.toNatTrans.app (((ClosedSubstack.inclusionOver N.source E.W).left.app ⟨op a0.S⟩).toFunctor.obj a0.x),
       ?_, ?_⟩
    · have h := Iso.inv_hom_id (CategoryTheory.Pseudofunctor.StrongTrans.isoApp hgiso ⟨op a0.S⟩)
      have h2 := congrArg (fun τ => τ.toNatTrans.app (((ClosedSubstack.inclusionOver N.source E.W).left.app ⟨op a0.S⟩).toFunctor.obj a0.x)) h
      exact h2
    · have h := Iso.hom_inv_id (CategoryTheory.Pseudofunctor.StrongTrans.isoApp hgiso ⟨op a0.S⟩)
      have h2 := congrArg (fun τ => τ.toNatTrans.app (((ClosedSubstack.inclusionOver N.source E.W).left.app ⟨op a0.S⟩).toFunctor.obj a0.x)) h
      exact h2
  have hmemψE : ∀ p : dmFiniteTypeProperStacks.points E.W.toStack,
      stackPointsMap ((ClosedSubstack.inclusionOver N.source E.W).left ≫ N.nu.left ≫
        (ClosedSubstack.inclusionOver X Z.W).left) p ∈ closure {ηX} := by
    intro p
    have hp : p ∈ closure ({η} : Set (dmFiniteTypeProperStacks.points E.W.toStack)) := by
      rw [hηcl]
      exact Set.mem_univ p
    have hspec : η ⤳ p := specializes_iff_mem_closure.mpr hp
    have hspec' := hspec.map (hcontSP ((ClosedSubstack.inclusionOver N.source E.W).left ≫
      N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left))
    exact specializes_iff_mem_closure.mp hspec'
  -- The points-map formula for a closed substack, on field-point representatives.
  have hpm : ∀ (V : ClosedSubstack ν.source.X)
      (aV : StackFieldPoint V.toStack.toSchPseudofunctor),
      V.pointsMap (Quot.mk _ aV : dmFiniteTypeProperStacks.points V.toStack) =
        (show dmFiniteTypeProperStacks.points ν.source.X from
          Quot.mk _ ⟨aV.S, aV.isSpecOfField, aV.x.obj⟩) := by
    intro V aV
    obtain ⟨S', hS', x'⟩ := aV
    rw [← ClosedSubstack.stackPointsMap_inclusionOver ν.source V]
    show stackPointsMap (ClosedSubstack.inclusionOver ν.source V).left
        (Quot.mk _ ⟨S', hS', x'⟩ :
          dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver ν.source V).X) = _
    exact stackPointsMap_mk (ClosedSubstack.inclusionOver ν.source V).left S' hS' x'
  -- `y` lies in the range of `D.pointsMap`.
  have hyD : y ∈ Set.range D.W.pointsMap := by
    obtain ⟨a0, ha0⟩ := Quot.exists_rep η
    let hobj : ν.source.X.toSchPseudofunctor.obj ⟨op a0.S⟩ :=
      (((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left).app ⟨op a0.S⟩).toFunctor.obj a0.x
    have ha0D : D.W.objects.prop ⟨op a0.S⟩ hobj := by
      have hle := (isContainedInInverseImage_iff _ D.W _).mp hcont
      have htop : (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X).objects.prop
          ⟨op a0.S⟩ a0.x := by
        rw [ClosedSubstack.top_objects_prop]
        trivial
      have hmem := hle ⟨op a0.S⟩ a0.x htop
      exact (inverseImage_prop_iff _ D.W.objects ⟨op a0.S⟩ a0.x).mp hmem
    refine ⟨Quot.mk _ ⟨a0.S, a0.isSpecOfField, ⟨hobj, ha0D⟩⟩, ?_⟩
    rw [hpm D.W ⟨a0.S, a0.isSpecOfField, ⟨hobj, ha0D⟩⟩]
    have h1 : stackPointsMap ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)
        (Quot.mk _ a0 :
          dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver N.source E.W).X) =
        (show dmFiniteTypeProperStacks.points ν.source.X from
          Quot.mk _ ⟨a0.S, a0.isSpecOfField,
            (((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
              (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left).app ⟨op a0.S⟩).toFunctor.obj a0.x⟩) :=
      stackPointsMap_mk _ a0.S a0.isSpecOfField a0.x
    have h2 : y = stackPointsMap ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)
        (Quot.mk _ a0 :
          dmFiniteTypeProperStacks.points (ClosedSubstack.toStackOver N.source E.W).X) := by
      show stackPointsMap ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) η = _
      rw [← ha0]
      rfl
    exact h1.symm.trans h2.symm
  -- Hence the `Y`-image of the generic point of `E'` lies in the range for `F`.
  have hηYrange : stackPointsMap f.left ηX ∈
      Set.range (stackPointsMap ((ClosedSubstack.inclusionOver ν.source D.W).left ≫ ν.nu.left ≫
        (ClosedSubstack.inclusionOver Y W.W).left)) := by
    rw [hηY]
    obtain ⟨pD, hpD⟩ := hyD
    refine ⟨pD, ?_⟩
    obtain ⟨aD, rfl⟩ := Quot.exists_rep pD
    have e1 : stackPointsMap ((ClosedSubstack.inclusionOver ν.source D.W).left ≫ ν.nu.left ≫
          (ClosedSubstack.inclusionOver Y W.W).left)
        (Quot.mk _ aD : dmFiniteTypeProperStacks.points D.W.toStack) =
        stackPointsMap (ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left)
          (D.W.pointsMap (Quot.mk _ aD : dmFiniteTypeProperStacks.points D.W.toStack)) := by
      have step1 : stackPointsMap ((ClosedSubstack.inclusionOver ν.source D.W).left ≫ ν.nu.left ≫
            (ClosedSubstack.inclusionOver Y W.W).left)
          (Quot.mk _ aD : dmFiniteTypeProperStacks.points D.W.toStack) =
          (show dmFiniteTypeProperStacks.points Y.X from
            Quot.mk _ ⟨aD.S, aD.isSpecOfField,
              (((ClosedSubstack.inclusionOver ν.source D.W).left ≫ ν.nu.left ≫
                (ClosedSubstack.inclusionOver Y W.W).left).app ⟨op aD.S⟩).toFunctor.obj aD.x⟩) :=
        hηmk _ aD
      have step2 : stackPointsMap (ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left)
            (D.W.pointsMap (Quot.mk _ aD : dmFiniteTypeProperStacks.points D.W.toStack)) =
          (show dmFiniteTypeProperStacks.points Y.X from
            Quot.mk _ ⟨aD.S, aD.isSpecOfField,
              (((ClosedSubstack.inclusionOver ν.source D.W).left ≫ ν.nu.left ≫
                (ClosedSubstack.inclusionOver Y W.W).left).app ⟨op aD.S⟩).toFunctor.obj aD.x⟩) := by
        rw [hpm D.W aD]
        exact hηmk _ ⟨aD.S, aD.isSpecOfField,
          ((ClosedSubstack.inclusionOver ν.source D.W).left.app ⟨op aD.S⟩).toFunctor.obj aD.x⟩
      exact step1.trans step2.symm
    rw [e1, hpD]
  -- `E'` is contained in the inverse image of `F`.
  have hcontEF : IsContainedInInverseImage f.left F.W E'.W := by
    refine (isContainedInInverseImage_iff f.left F.W E'.W).mpr ?_
    intro Ttest x hxE'
    refine (inverseImage_prop_iff f.left F.W.objects Ttest x).mpr ?_
    have hfield : ∀ a : StackFieldPoint E'.W.toStack.toSchPseudofunctor,
        F.W.objects.prop ⟨op a.S⟩ (show Y.X.toSchPseudofunctor.obj ⟨op a.S⟩ from
          (((ClosedSubstack.inclusionOver X E'.W).left ≫ f.left).app ⟨op a.S⟩).toFunctor.obj a.x) := by
      intro a
      have hcl1 : (show dmFiniteTypeProperStacks.points X.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈
          closure (Set.range (stackPointsMap
            ((ClosedSubstack.inclusionOver N.source E.W).left ≫ N.nu.left ≫
              (ClosedSubstack.inclusionOver X Z.W).left))) :=
        (hE'field ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property
      have hcl2 : (show dmFiniteTypeProperStacks.points X.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ closure {ηX} :=
        closure_minimal (Set.range_subset_iff.mpr hmemψE) isClosed_closure hcl1
      have hcl3 : stackPointsMap f.left
            (show dmFiniteTypeProperStacks.points X.X from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈
          closure {stackPointsMap f.left ηX} := by
        have hspec : ηX ⤳ (show dmFiniteTypeProperStacks.points X.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) :=
          specializes_iff_mem_closure.mpr hcl2
        exact specializes_iff_mem_closure.mp (hspec.map (hcontSP f.left))
      have hcl4 : stackPointsMap f.left
            (show dmFiniteTypeProperStacks.points X.X from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈
          closure (Set.range (stackPointsMap
            ((ClosedSubstack.inclusionOver ν.source D.W).left ≫ ν.nu.left ≫
              (ClosedSubstack.inclusionOver Y W.W).left))) :=
        closure_minimal (Set.singleton_subset_iff.mpr (subset_closure hηYrange)) isClosed_closure hcl3
      have hmk : stackPointsMap f.left
            (show dmFiniteTypeProperStacks.points X.X from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) =
          (show dmFiniteTypeProperStacks.points Y.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩) :=
        stackPointsMap_mk f.left a.S a.isSpecOfField a.x.obj
      rw [hmk] at hcl4
      exact (hFfield ⟨a.S, a.isSpecOfField, (f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩).mpr hcl4
    exact IntegralClosedSubstack.map_mem_of_fieldPoints E'
      ((ClosedSubstack.inclusionOver X E'.W).left ≫ f.left) F.W hfield Ttest ⟨x, hxE'⟩
  -- Dimension arithmetic via the flat inverse-image bound.
  obtain ⟨d, hdFd⟩ := integralClosedSubstack_dimension_eq_natCast F
  have hFdim' : F.dimension = (((d : ℤ)).toNat : WithBot ℕ∞) := by
    rw [hdFd]
    simp
  have hle := flatPullbackSubstackDimensionLe K hX hY f hf n hn (d : ℤ) F hFdim'
    (Int.natCast_nonneg d) E' hcontEF
  have hEeq : E'.dimension = ((k.toNat + n : ℕ) : WithBot ℕ∞) := by
    rw [hE'dim, hE, if_pos (show 0 ≤ k + (n : ℤ) by omega),
      Int.toNat_add hk (Int.natCast_nonneg n), Int.toNat_natCast]
  have hdnn : ((d : ℤ) + (n : ℤ)).toNat = d + n := by
    rw [Int.toNat_add (Int.natCast_nonneg d) (Int.natCast_nonneg n),
      Int.toNat_natCast, Int.toNat_natCast]
  rw [hEeq, hdnn] at hle
  have hle' : k.toNat + n ≤ d + n := by exact_mod_cast hle
  have hkd : k.toNat ≤ d := by omega
  calc ((k.toNat : ℕ∞) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by exact_mod_cast hkd
    _ = F.dimension := hdFd.symm
    _ = D.dimension := hFdim

end HodgeAtoms.Stack
