module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.def.chow.stack_rational_flat_pullback_comp.closed_substack_etale_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.representable_cancel
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The support preimage on an étale atlas of a larger integral closed substack has the stored
dimension of the smaller one. -/
@[blueprint "integralClosedSubstack_pullback_support_atlas_dimension"]
theorem integralClosedSubstack_pullback_support_atlas_dimension {B : Scheme.{u}}
    {Y : StackOver B} {A C : IntegralClosedSubstack Y} (hlt : A.W < C.W)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) C.W.toStack)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    topologicalKrullDim (↑((StackPoints.ofScheme
      (p.vcomp (C.W.inclusionOver Y).left)) ⁻¹' Set.range A.W.pointsMap) : Type u) =
      A.dimension := by
  classical
  let g : StackOver.Hom Y Y := CategoryTheory.Over.homMk (𝟙 Y.X)
    (CategoryTheory.Category.id_comp _)
  have hg : g.left = 𝟙 Y.X := rfl
  have hUV : IsContainedInInverseImage g.left C.W A.W := by
    apply (isContainedInInverseImage_iff g.left C.W A.W).mpr
    intro T x hx
    exact (ClosedSubstack.le_iff.mp hlt.le) T x hx
  let q : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (C.W.inclusionOver Y).left) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g.left (C.W.inclusionOver Y).left
      (p.vcomp (C.W.inclusionOver Y).left) p
      (CategoryTheory.Pseudofunctor.StrongTrans.rightUnitor
        (p.vcomp (C.W.inclusionOver Y).left))
  let π₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
    g.left (C.W.inclusionOver Y).left
  have hqSnd :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u}
      g.left (C.W.inclusionOver Y).left
      (p.vcomp (C.W.inclusionOver Y).left) p
      (CategoryTheory.Pseudofunctor.StrongTrans.rightUnitor
        (p.vcomp (C.W.inclusionOver Y).left))
  have hTFP : IsGroupoidValued
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (C.W.inclusionOver Y).left) := by
    intro T
    infer_instance
  have hπ₂ : ∀ T : Scheme.{u},
      (π₂.app (.mk (op T))).toFunctor.Full ∧
        (π₂.app (.mk (op T))).toFunctor.Faithful := by
    intro T
    haveI : (g.left.app (.mk (op T))).toFunctor.IsEquivalence := by
      change (Functor.id _).IsEquivalence
      infer_instance
    haveI : (π₂.app (.mk (op T))).toFunctor.IsEquivalence := by
      simpa [π₂] using
        (TauCeti.Stack.twoFiberProduct.isEquivalence_snd_app.{u + 1, u}
          g.left (C.W.inclusionOver Y).left (.mk (op T)))
    exact ⟨inferInstance, inferInstance⟩
  have hEtComp : IsRepresentableWith (HoldsViaSome @Etale) (q.vcomp π₂) :=
    isRepresentableWith_of_iso hqSnd.symm hEt
  have hSurjComp : IsRepresentableWith (HoldsViaSome @Surjective) (q.vcomp π₂) :=
    isRepresentableWith_of_iso hqSnd.symm hSurj
  have hEtQ : IsRepresentableWith (HoldsViaSome @Etale) q :=
    isRepresentableWith_of_comp_fullyFaithful q π₂ hTFP hπ₂ hEtComp
  have hSurjQ : IsRepresentableWith (HoldsViaSome @Surjective) q :=
    isRepresentableWith_of_comp_fullyFaithful q π₂ hTFP hπ₂ hSurjComp
  obtain ⟨V, i, hi, hVred, qA, hEtA, hSurjA, hcompat, hgeneric⟩ :=
    closed_substack_etale_pullback g C A hUV U q hEtQ hSurjQ
  have hdim : topologicalKrullDim V = A.dimension :=
    A.dimension_eq_atlas V qA hEtA hSurjA
  let support : Set U := (StackPoints.ofScheme
    (p.vcomp (C.W.inclusionOver Y).left)) ⁻¹' Set.range A.W.pointsMap
  have hpointIncl : ∀ b₀ : V,
      A.W.pointsMap (StackPoints.ofScheme qA b₀) =
        StackPoints.ofScheme (qA.vcomp (A.W.inclusionOver Y).left) b₀ := by
    intro b₀
    rfl
  have hRange : Set.range i.base = support := by
    ext b
    constructor
    · rintro ⟨b₀, rfl⟩
      refine ⟨StackPoints.ofScheme qA b₀, ?_⟩
      have hcompatPt :
          StackPoints.ofScheme (qA.vcomp (A.W.inclusionOver Y).left) b₀ =
            StackPoints.ofScheme
              ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp (q.vcomp
                (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
                  g.left (C.W.inclusionOver Y).left))) b₀ :=
        congrArg (fun t => StackPoints.ofScheme t b₀) hcompat
      rw [hpointIncl b₀, hcompatPt]
      rw [StackPoints.ofScheme_precomp]
      rfl
    · intro hb
      rcases hb with ⟨a₀, ha₀⟩
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points A.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology A.W.toStack
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points C.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology C.W.toStack
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
        dmFiniteTypeProperStacks.pointsTopology Y.X
      obtain ⟨ηA, hηA⟩ := integral_points_generic A
      obtain ⟨aA, haA⟩ := Quot.exists_rep ηA
      let xC : StackFieldPoint C.W.toStack.toSchPseudofunctor :=
        ⟨aA.S, aA.isSpecOfField,
          ⟨aA.x.obj, (ClosedSubstack.le_iff.mp hlt.le)
            ⟨op aA.S⟩ aA.x.obj aA.x.property⟩⟩
      let ηC : dmFiniteTypeProperStacks.points C.W.toStack := Quot.mk _ xC
      have hηCMap : C.W.pointsMap ηC = A.W.pointsMap ηA := by
        rw [← haA]
        rfl
      have hpointC : ∀ z : U,
          C.W.pointsMap (StackPoints.ofScheme p z) =
            StackPoints.ofScheme (p.vcomp (C.W.inclusionOver Y).left) z := by
        intro z
        rfl
      have ha₀Closure : a₀ ∈ closure ({ηA} : Set _) := by
        rw [hηA]
        exact Set.mem_univ a₀
      have hηA₀ : ηA ⤳ a₀ := specializes_iff_mem_closure.mpr ha₀Closure
      have hηY₀ : A.W.pointsMap ηA ⤳ A.W.pointsMap a₀ :=
        hηA₀.map A.W.pointsMap_embedding.continuous
      have hηCzMap : C.W.pointsMap ηC ⤳ C.W.pointsMap (StackPoints.ofScheme p b) := by
        rw [hηCMap, hpointC b, ← ha₀]
        exact hηY₀
      have hηCz : ηC ⤳ StackPoints.ofScheme p b := by
        apply specializes_iff_mem_closure.mpr
        rw [C.W.pointsMap_embedding.closure_eq_preimage_closure_image]
        exact Set.mem_preimage.mpr <| by
          simpa only [Set.image_singleton] using
            (specializes_iff_mem_closure.mp hηCzMap)
      obtain ⟨b', hb'gen, hb'pt⟩ :=
        etaleAtlas_lift_generization (C.W.toStackOver Y)
          (closedSubstack_inherits_stack_properties Y C) p hEt hSurj b ηC hηCz
      let A_atlas : SmoothAtlas A.W.toStack.toSchPseudofunctor :=
        { U := V
          map := qA
          isSmooth := ⟨hEtA.1, hEtA.2.1, fun S s => by
            obtain ⟨R, hEtale⟩ := hEtA.2.2 S s
            obtain ⟨π, hπ⟩ := hEtale
            have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
            exact ⟨R, π, inferInstance⟩⟩
          isSurjective := hSurjA }
      have hqAsurj : Function.Surjective
          (dmFiniteTypeProperStacks.pointOfScheme A.W.toStack V qA) :=
        (points_atlas_and_space_agreement.2 A_atlas).2.2
      obtain ⟨v, hv⟩ := hqAsurj ηA
      have hv' : StackPoints.ofScheme qA v = ηA := by
        change dmFiniteTypeProperStacks.pointOfScheme A.W.toStack V qA v = ηA
        exact hv
      have hb'pt' : StackPoints.ofScheme p b' = ηC := by
        change dmFiniteTypeProperStacks.pointOfScheme C.W.toStack U p b' = ηC
        exact hb'pt
      have hbGeneric : IsSubstackGenericPointImage Y.X A.W
          (dmFiniteTypeProperStacks.pointOfScheme Y.X U
            (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              g.left (C.W.inclusionOver Y).left)) b') := by
        refine ⟨V, qA, v, ?_, ?_⟩
        · change IsGenericPoint (StackPoints.ofScheme qA v) Set.univ
          rw [hv']
          exact hηA
        · calc
            dmFiniteTypeProperStacks.pointOfScheme Y.X V
                (qA.vcomp (A.W.inclusionOver Y).left) v =
              A.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme A.W.toStack V qA v) :=
                (hpointIncl v).symm
            _ = A.W.pointsMap ηA := by rw [hv]
            _ = C.W.pointsMap ηC := hηCMap.symm
            _ = C.W.pointsMap (dmFiniteTypeProperStacks.pointOfScheme C.W.toStack U p b') := by
              change C.W.pointsMap ηC = C.W.pointsMap (StackPoints.ofScheme p b')
              rw [← hb'pt']
            _ = dmFiniteTypeProperStacks.pointOfScheme Y.X U
                (p.vcomp (C.W.inclusionOver Y).left) b' := hpointC b'
            _ = dmFiniteTypeProperStacks.pointOfScheme Y.X U
                (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
                  g.left (C.W.inclusionOver Y).left)) b' := rfl
      obtain ⟨b₀, hb₀⟩ := hgeneric.2 b' hbGeneric
      have hb'Range : ({b'} : Set U) ⊆ Set.range i.base := by
        intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact ⟨b₀, hb₀⟩
      have hclosed : IsClosed (Set.range i.base) := i.isClosedEmbedding.isClosed_range
      have hbClosure : b ∈ closure (Set.range i.base) :=
        closure_mono hb'Range (specializes_iff_mem_closure.mp hb'gen)
      exact hclosed.closure_subset hbClosure
  have hdimSupport : topologicalKrullDim (↑support : Type u) = A.dimension := by
    let e : V ≃ₜ support :=
      i.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange)
    exact e.isHomeomorph.topologicalKrullDim_eq.symm.trans hdim
  simpa [support] using hdimSupport

end HodgeAtoms.Stack
