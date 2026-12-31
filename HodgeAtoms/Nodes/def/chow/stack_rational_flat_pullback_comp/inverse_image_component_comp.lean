module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.components_dominate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a flat morphism `f : X ⟶ Y` and any morphism `g : Y ⟶ Z` between separated finite-type
DM stacks over a locally Noetherian scheme `B` and an integral closed substack `V` of `Z`, the reduced
components of `(g ∘ f)⁻¹(V)` are in exact correspondence with pairs `(U, W)` where `U` is a
reduced component of `g⁻¹(V)` and `W` is a reduced component of `f⁻¹(U)`, with `U` uniquely
determined by `W`. -/
@[blueprint "stack_rational_flat_pullback_comp.inverse_image_component_comp"]
theorem inverse_image_component_comp
    {B : Scheme.{u}} [IsLocallyNoetherian B] {X Y Z : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (_hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y Z)
    (hf : IsFlatMorphismDMStacks f.left)
    (V : IntegralClosedSubstack Z) :
    let fg : StackOver.Hom X Z :=
      show X.toOver ⟶ Z.toOver from f ≫ g
    (∀ W : IntegralClosedSubstack X, IsInverseImageComponent fg V W →
      ∃! U : IntegralClosedSubstack Y,
        IsInverseImageComponent g V U ∧ IsInverseImageComponent f U W) ∧
    (∀ (U : IntegralClosedSubstack Y) (W : IntegralClosedSubstack X),
      IsInverseImageComponent g V U → IsInverseImageComponent f U W →
      IsInverseImageComponent fg V W) := by
  classical
  intro fg
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Z.X) :=
    dmFiniteTypeProperStacks.pointsTopology Z.X
  obtain ⟨fbar, hfbar_cont, hfbar_mk⟩ :=
    exists_continuous_points_map_mk (X := X.X) (Y := Y.X) f.left
  have integral_ext : ∀ (U₁ U₂ : IntegralClosedSubstack Y), U₁.W = U₂.W → U₁ = U₂ := by
    intro U₁ U₂ hW
    cases U₁ with | mk s1 f1 d1 W1 i1 a1 r1 dim1 da1 =>
    cases U₂ with | mk s2 f2 d2 W2 i2 a2 r2 dim2 da2 =>
    dsimp at hW
    subst hW
    have hdim : dim1 = dim2 := by
      obtain ⟨A, p, hpE, hpS⟩ := a1
      exact (da1 A p hpE hpS).symm.trans (da2 A p hpE hpS)
    subst hdim
    rfl
  -- Reduced image `U₀ = closure (f(W))` of any integral closed substack `W` of `X`.
  have exists_reduced_image : ∀ (W : IntegralClosedSubstack X),
      ∃ U₀ : IntegralClosedSubstack Y,
        IsContainedInInverseImage f.left U₀.W W.W ∧
        (∀ C : ClosedSubstack Y.X, IsContainedInInverseImage f.left C W.W → U₀.W ≤ C) ∧
        (∀ D : ClosedSubstack Z.X, IsContainedInInverseImage fg.left D W.W →
          IsContainedInInverseImage g.left D U₀.W) := by
    intro W
    let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    obtain ⟨ιW, hιW_emb, hιW_mk⟩ := W.W.exists_isClosedEmbedding_points
    obtain ⟨η, hη⟩ := integral_points_generic W
    let T : Set (dmFiniteTypeProperStacks.points Y.X) := closure {fbar (ιW η)}
    have hT_closed : IsClosed T := isClosed_closure
    have hT_irr : IsIrreducible T := isIrreducible_singleton.closure
    obtain ⟨U₀, hU₀⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible Y hY T
      hT_closed hT_irr
    have hRange_sub : fbar '' Set.range ιW ⊆ T := by
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      have hw : w ∈ closure ({η} : Set _) := by rw [hη]; exact Set.mem_univ w
      have h1 : fbar (ιW w) ∈ closure ((fbar ∘ ιW) '' ({η} : Set _)) :=
        image_closure_subset_closure_image (hfbar_cont.comp hιW_emb.continuous) ⟨w, hw, rfl⟩
      simpa [Set.image_singleton, T] using h1
    have hW_in_U₀ : IsContainedInInverseImage f.left U₀.W W.W := by
      apply (isContainedInInverseImage_iff f.left U₀.W W.W).mpr
      intro T_loc x hx
      exact IntegralClosedSubstack.map_mem_of_fieldPoints W
        ((W.W.inclusionOver X).left.vcomp f.left) U₀.W
        (fun b => by
          have hb_range : (show dmFiniteTypeProperStacks.points X.X from
              Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) ∈ Set.range ιW :=
            ⟨Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩, hιW_mk b⟩
          have hbT : fbar (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) ∈ T :=
            hRange_sub ⟨_, hb_range, rfl⟩
          rw [hfbar_mk ⟨b.S, b.isSpecOfField, b.x.obj⟩] at hbT
          exact (hU₀ ⟨b.S, b.isSpecOfField, (f.left.app ⟨op b.S⟩).toFunctor.obj b.x.obj⟩).mpr hbT)
        T_loc ⟨x, hx⟩
    have hle_C : ∀ C : ClosedSubstack Y.X, IsContainedInInverseImage f.left C W.W → U₀.W ≤ C := by
      intro C hCW
      let : TopologicalSpace (dmFiniteTypeProperStacks.points C.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology C.toStack
      obtain ⟨ιC, hιC_emb, hιC_mk⟩ := C.exists_isClosedEmbedding_points
      have hT_sub_C : T ⊆ Set.range ιC := by
        refine closure_minimal (Set.singleton_subset_iff.mpr ?_) hιC_emb.isClosed_range
        obtain ⟨⟨S_η, hS_η, w_η⟩, hη_eq⟩ := Quot.exists_rep (show StackPoints W.W.toStack from η)
        have hC_mem : C.objects.prop ⟨op S_η⟩ ((f.left.app ⟨op S_η⟩).toFunctor.obj w_η.obj) :=
          (isContainedInInverseImage_iff f.left C W.W).mp hCW ⟨op S_η⟩ w_η.obj w_η.property
        rw [← hη_eq, hιW_mk ⟨S_η, hS_η, w_η⟩, hfbar_mk ⟨S_η, hS_η, w_η.obj⟩]
        exact ⟨Quot.mk _ ⟨S_η, hS_η, ⟨(f.left.app ⟨op S_η⟩).toFunctor.obj w_η.obj, hC_mem⟩⟩,
          hιC_mk ⟨S_η, hS_η, ⟨(f.left.app ⟨op S_η⟩).toFunctor.obj w_η.obj, hC_mem⟩⟩⟩
      intro T_loc y hy
      exact IntegralClosedSubstack.map_mem_of_fieldPoints U₀ (U₀.W.inclusionOver Y).left C
        (fun b => by
          have hbT : (show dmFiniteTypeProperStacks.points Y.X from
              Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) ∈ T :=
            (hU₀ ⟨b.S, b.isSpecOfField, b.x.obj⟩).mp b.x.property
          obtain ⟨q, hq⟩ := hT_sub_C hbT
          obtain ⟨⟨S_q, hS_q, c_q⟩, rfl⟩ := Quot.exists_rep (show StackPoints C.toStack from q)
          rw [hιC_mk ⟨S_q, hS_q, c_q⟩] at hq
          exact C.mem_of_points_eq ⟨b.S, b.isSpecOfField, b.x.obj⟩ ⟨S_q, hS_q, c_q.obj⟩
            hq.symm c_q.property)
        T_loc ⟨y, hy⟩
    have hle_D : ∀ D : ClosedSubstack Z.X, IsContainedInInverseImage fg.left D W.W →
        IsContainedInInverseImage g.left D U₀.W := by
      intro D hDW
      obtain ⟨gbar, hgbar_cont, hgbar_mk⟩ :=
        exists_continuous_points_map_mk (X := Y.X) (Y := Z.X) g.left
      let : TopologicalSpace (dmFiniteTypeProperStacks.points D.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology D.toStack
      obtain ⟨ιD, hιD_emb, hιD_mk⟩ := D.exists_isClosedEmbedding_points
      have hT_sub_D : T ⊆ gbar ⁻¹' Set.range ιD := by
        refine closure_minimal (Set.singleton_subset_iff.mpr ?_)
          (hιD_emb.isClosed_range.preimage hgbar_cont)
        show gbar (fbar (ιW η)) ∈ Set.range ιD
        obtain ⟨⟨S_η, hS_η, w_η⟩, hη_eq⟩ := Quot.exists_rep (show StackPoints W.W.toStack from η)
        have hD_mem : D.objects.prop ⟨op S_η⟩ ((fg.left.app ⟨op S_η⟩).toFunctor.obj w_η.obj) :=
          (isContainedInInverseImage_iff fg.left D W.W).mp hDW ⟨op S_η⟩ w_η.obj w_η.property
        rw [← hη_eq, hιW_mk ⟨S_η, hS_η, w_η⟩, hfbar_mk ⟨S_η, hS_η, w_η.obj⟩,
          hgbar_mk ⟨S_η, hS_η, (f.left.app ⟨op S_η⟩).toFunctor.obj w_η.obj⟩]
        exact ⟨Quot.mk _ ⟨S_η, hS_η,
            ⟨(g.left.app ⟨op S_η⟩).toFunctor.obj ((f.left.app ⟨op S_η⟩).toFunctor.obj w_η.obj),
              hD_mem⟩⟩,
          hιD_mk ⟨S_η, hS_η,
            ⟨(g.left.app ⟨op S_η⟩).toFunctor.obj ((f.left.app ⟨op S_η⟩).toFunctor.obj w_η.obj),
              hD_mem⟩⟩⟩
      apply (isContainedInInverseImage_iff g.left D U₀.W).mpr
      intro T_loc y hy
      exact IntegralClosedSubstack.map_mem_of_fieldPoints U₀
        ((U₀.W.inclusionOver Y).left.vcomp g.left) D
        (fun b => by
          have hbT : (show dmFiniteTypeProperStacks.points Y.X from
              Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) ∈ T :=
            (hU₀ ⟨b.S, b.isSpecOfField, b.x.obj⟩).mp b.x.property
          have hgb : gbar (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) ∈ Set.range ιD :=
            hT_sub_D hbT
          obtain ⟨q, hq⟩ := hgb
          obtain ⟨⟨S_q, hS_q, d_q⟩, rfl⟩ := Quot.exists_rep (show StackPoints D.toStack from q)
          rw [hιD_mk ⟨S_q, hS_q, d_q⟩, hgbar_mk ⟨b.S, b.isSpecOfField, b.x.obj⟩] at hq
          exact D.mem_of_points_eq
            ⟨b.S, b.isSpecOfField, (g.left.app ⟨op b.S⟩).toFunctor.obj b.x.obj⟩
            ⟨S_q, hS_q, d_q.obj⟩ hq.symm d_q.property)
        T_loc ⟨y, hy⟩
    exact ⟨U₀, hW_in_U₀, hle_C, hle_D⟩
  have hcont_comp : ∀ (C : ClosedSubstack Y.X) (D : ClosedSubstack X.X),
      IsContainedInInverseImage g.left V.W C →
      IsContainedInInverseImage f.left C D →
      IsContainedInInverseImage fg.left V.W D := fun C D hC hD =>
    (isContainedInInverseImage_iff fg.left V.W D).mpr fun T_loc x hx =>
      (isContainedInInverseImage_iff g.left V.W C).mp hC T_loc
        ((f.left.app T_loc).toFunctor.obj x)
        ((isContainedInInverseImage_iff f.left C D).mp hD T_loc x hx)
  constructor
  · intro W hW
    obtain ⟨U₀, hW_in_U₀, hU₀_le, hU₀_in_V⟩ := exists_reduced_image W
    have hU₀_V : IsContainedInInverseImage g.left V.W U₀.W := hU₀_in_V V.W hW.1
    have hU₀_comp : IsInverseImageComponent g V U₀ := by
      refine ⟨hU₀_V, fun U' hU' hU₀_le_U' => ?_⟩
      have hW_in_U' : IsContainedInInverseImage f.left U'.W W.W :=
        (isContainedInInverseImage_iff f.left U'.W W.W).mpr fun T_loc x hx =>
          hU₀_le_U' T_loc ((f.left.app T_loc).toFunctor.obj x)
            ((isContainedInInverseImage_iff f.left U₀.W W.W).mp hW_in_U₀ T_loc x hx)
      have hW_comp_U' : IsInverseImageComponent f U' W :=
        ⟨hW_in_U', fun W' hW' hWW' => hW.2 W' (hcont_comp U'.W W'.W hU' hW') hWW'⟩
      rcases flat_components_dominate hX hY f hf U' W hW_comp_U' U₀.W hU₀_le_U' with hle | hnot
      · exact hle
      · exact False.elim (hnot hW_in_U₀)
    have hW_comp_U₀ : IsInverseImageComponent f U₀ W :=
      ⟨hW_in_U₀, fun W' hW' hWW' => hW.2 W' (hcont_comp U₀.W W'.W hU₀_V hW') hWW'⟩
    refine ⟨U₀, ⟨hU₀_comp, hW_comp_U₀⟩, fun U₁ ⟨_, hW_comp_U₁⟩ => ?_⟩
    have hU₀_le_U₁ : U₀.W ≤ U₁.W := hU₀_le U₁.W hW_comp_U₁.1
    have hU₁_le_U₀ : U₁.W ≤ U₀.W := by
      rcases flat_components_dominate hX hY f hf U₁ W hW_comp_U₁ U₀.W hU₀_le_U₁ with hle | hnot
      · exact hle
      · exact False.elim (hnot hW_in_U₀)
    exact integral_ext U₁ U₀ (le_antisymm hU₁_le_U₀ hU₀_le_U₁)
  · intro U W hU hW
    refine ⟨hcont_comp U.W W.W hU.1 hW.1, fun W' hW'_in hWW' => ?_⟩
    obtain ⟨U', hW'_in_U', _, hU'_in_V⟩ := exists_reduced_image W'
    obtain ⟨U₀, hW_in_U₀, hU₀_le, _⟩ := exists_reduced_image W
    have hW_in_U' : IsContainedInInverseImage f.left U'.W W.W :=
      (isContainedInInverseImage_iff f.left U'.W W.W).mpr fun T_loc x hx =>
        (isContainedInInverseImage_iff f.left U'.W W'.W).mp hW'_in_U' T_loc x (hWW' T_loc x hx)
    have hU₀_le_U : U₀.W ≤ U.W := hU₀_le U.W hW.1
    have hU₀_le_U' : U₀.W ≤ U'.W := hU₀_le U'.W hW_in_U'
    have hU_le_U₀ : U.W ≤ U₀.W := by
      rcases flat_components_dominate hX hY f hf U W hW U₀.W hU₀_le_U with hle | hnot
      · exact hle
      · exact False.elim (hnot hW_in_U₀)
    have hU_le_U' : U.W ≤ U'.W := hU_le_U₀.trans hU₀_le_U'
    have hU'_le_U : U'.W ≤ U.W := hU.2 U' (hU'_in_V V.W hW'_in) hU_le_U'
    have hW'_in_U : IsContainedInInverseImage f.left U.W W'.W :=
      (isContainedInInverseImage_iff f.left U.W W'.W).mpr fun T_loc x hx =>
        hU'_le_U T_loc ((f.left.app T_loc).toFunctor.obj x)
          ((isContainedInInverseImage_iff f.left U'.W W'.W).mp hW'_in_U' T_loc x hx)
    exact hW.2 W' hW'_in_U hWW'

end HodgeAtoms.Stack
