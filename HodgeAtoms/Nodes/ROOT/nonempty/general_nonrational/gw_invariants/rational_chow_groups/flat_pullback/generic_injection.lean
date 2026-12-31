module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component.api
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.generic_fibre_generic_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.component_over_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Assuming every inverse-image component dominates `V`, there is a scheme `S` of finite type
over a Noetherian base with an etale morphism `p` to the scheme-theoretic inverse image
`P = X ×_Y V`, and an injection `φ` from the inverse-image components into the irreducible
components of `S` such that the generic point of `φ Z` maps to the generic point of `Z` in
`|X|`. (No surjectivity of `p` is claimed: `P` need not be quasi-compact.) -/
@[blueprint "dm_stack_inverse_image_generic_injection"]
theorem inverse_image_generic_injection
    {B : Scheme.{u}} [IsLocallyNoetherian B] {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y)
    (V : IntegralClosedSubstack Y)
    (hDom : ∀ (Z : IntegralClosedSubstack X), IsInverseImageComponent f V Z →
      ∀ (W : ClosedSubstack Y.X), W ≤ V.W →
        V.W ≤ W ∨ ¬ IsContainedInInverseImage f.left W Z.W) :
    ∃ (B₀ : Scheme.{u}) (_ : IsNoetherian B₀) (S : Scheme.{u}) (q : S ⟶ B₀)
      (p : (schemeStack S).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left)),
      LocallyOfFiniteType q ∧ QuasiCompact q ∧
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
        ∃ (φ : {Z : IntegralClosedSubstack X // IsInverseImageComponent f V Z} →
            (irreducibleComponents S)),
          Function.Injective φ ∧
          ∀ Z, ∃ (a : S), IsGenericPoint a (φ Z : Set S) ∧
            (∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.1.W.toStack) (x : T),
              @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
                (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack T t x) Set.univ ∧
              dmFiniteTypeProperStacks.pointOfScheme X.X T
                (t.vcomp (Z.1.W.inclusionOver X).left) x =
                dmFiniteTypeProperStacks.pointOfScheme X.X S
                  (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)) a) := by
  classical
  -- Step 1: a generic point of `|V|`, represented by a field point `(K, y)`.
  obtain ⟨ηV, hηVgen⟩ : ∃ η : dmFiniteTypeProperStacks.points V.W.toStack,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) η Set.univ :=
    integral_points_generic V
  obtain ⟨⟨K, hK, y⟩, hηVrep⟩ := Quot.exists_rep (show StackPoints V.W.toStack from ηV)
  -- Step 2 (core): a Noetherian base `B₀`, a quasi-compact scheme `S` over it, and an étale
  -- morphism `p : h_S ⟹ X ×_Y V` such that every inverse-image component has a generic point
  -- of `S` mapping to a witnessed generic point of the component.
  have hCore : ∃ (B₀ : Scheme.{u}) (_ : IsNoetherian B₀) (S : Scheme.{u}) (q : S ⟶ B₀)
      (p : (schemeStack S).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left)),
      LocallyOfFiniteType q ∧ QuasiCompact q ∧
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
        ∀ (Z : IntegralClosedSubstack X), IsInverseImageComponent f V Z →
          ∃ (a : S), (∃ C ∈ irreducibleComponents S, closure ({a} : Set S) = C) ∧
            (∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.W.toStack) (x : T),
              @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
                (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x) Set.univ ∧
              dmFiniteTypeProperStacks.pointOfScheme X.X T
                (t.vcomp (Z.W.inclusionOver X).left) x =
              dmFiniteTypeProperStacks.pointOfScheme X.X S
                (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)) a) := by
    have hη : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨K, hK, y⟩) Set.univ := hηVrep ▸ hηVgen
    obtain ⟨B₀, hB₀, S, q, p, hqFT, hqQC, hpE, hLift⟩ :=
      inverse_image_generic_fibre_generic_lifts ⟨hX.1, hX.2.2⟩ f V K hK y
    refine ⟨B₀, hB₀, S, q, p, hqFT, hqQC, hpE, fun Z hZ => ?_⟩
    obtain ⟨L, hL, w, hXpts, hVpts⟩ :=
      inverse_image_component_over_generic_point hX hY f V K hK y hη Z
        (IsInverseImageComponent.isContainedInInverseImage f V Z hZ) (hDom Z hZ)
    obtain ⟨a, haC, ha⟩ := hLift L hL w ⟨Z, hZ, hXpts⟩ hVpts
    obtain ⟨T, t, x, hgen, hpt⟩ := hXpts
    exact ⟨a, haC, ⟨T, t, x, hgen, hpt.trans ha.symm⟩⟩
  -- Step 3: assemble the injection `φ` from the core.
  obtain ⟨B₀, hB₀, S, q, p, hqFT, hqQC, hpE, hCorePts⟩ := hCore
  choose! aZ haZcomp haZwit using hCorePts
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let pfst : StackInGroupoids.Hom (schemeStack S) X.X :=
    p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)
  let ptf : S → dmFiniteTypeProperStacks.points X.X :=
    dmFiniteTypeProperStacks.pointOfScheme X.X S pfst
  -- The map on points induced by `S → P → X` is continuous.
  have hcont : Continuous ptf :=
    continuous_iSup_rng (i := S) (continuous_iSup_rng (i := pfst) continuous_coinduced_rng)
  -- The image of a witnessed generic point under `|Z| → |X|` has closure the whole image of `|Z|`.
  have hclgen : ∀ {A B : Type (u + 1)} (hA : TopologicalSpace A) (hB : TopologicalSpace B)
      (e : A → B) (hemb : @Topology.IsClosedEmbedding A B hA hB e) (z : A)
      (hgen : @IsGenericPoint A hA z Set.univ),
      Set.range e = @closure B hB ({e z} : Set B) := by
    intro A B hA hB e hemb z hgen
    rw [IsGenericPoint] at hgen
    apply Set.Subset.antisymm
    · intro q hq
      obtain ⟨z', rfl⟩ := hq
      have h1 : e '' closure ({z} : Set A) ⊆ closure (e '' ({z} : Set A)) :=
        image_closure_subset_closure_image hemb.continuous
      rw [Set.image_singleton] at h1
      exact h1 (Set.mem_image_of_mem e (by rw [hgen]; trivial))
    · intro q hq
      have hqr : q ∈ closure (Set.range e) :=
        closure_mono (Set.singleton_subset_iff.mpr (⟨z, rfl⟩ : e z ∈ Set.range e)) hq
      rwa [hemb.isClosed_range.closure_eq] at hqr
  -- The closed embedding `|Z| → |X|` sends scheme points to scheme points.
  have hcommgen : ∀ (Z : IntegralClosedSubstack X) (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) Z.W.toStack) (x : T)
      (ι : dmFiniteTypeProperStacks.points Z.W.toStack → dmFiniteTypeProperStacks.points X.X)
      (hιmk : ∀ a : StackFieldPoint Z.W.toStack.toSchPseudofunctor,
        ι (show dmFiniteTypeProperStacks.points Z.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
          (show dmFiniteTypeProperStacks.points X.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩)),
    ι (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x) =
      dmFiniteTypeProperStacks.pointOfScheme X.X T (t.vcomp (Z.W.inclusionOver X).left) x := by
    intro Z T t x ι hιmk
    have h1 := hιmk ⟨Spec (T.residueField x), ⟨T.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (Z.W.toStack.toSchPseudofunctor.map (T.fromSpecResidueField x).op.toLoc).toFunctor.obj
        ((t.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩)⟩
    refine h1.trans ?_
    refine Quot.sound ⟨Spec (T.residueField x), ⟨T.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
        (.mk (op (Spec (T.residueField x)))))).app _ ≪≫
      (Cat.Hom.toNatIso ((Z.W.inclusionOver X).left.naturality
        (T.fromSpecResidueField x).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId
        (.mk (op (Spec (T.residueField x)))))).symm.app _
  have hdeterm : ∀ (Z₁ Z₂ : IntegralClosedSubstack X) (T₁ T₂ : Scheme.{u})
      (t₁ : StackInGroupoids.Hom (schemeStack T₁) Z₁.W.toStack)
      (t₂ : StackInGroupoids.Hom (schemeStack T₂) Z₂.W.toStack) (x₁ : T₁) (x₂ : T₂),
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z₁.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme Z₁.W.toStack T₁ t₁ x₁) Set.univ →
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z₂.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme Z₂.W.toStack T₂ t₂ x₂) Set.univ →
      closure (Set.singleton (dmFiniteTypeProperStacks.pointOfScheme X.X T₁
          (t₁.vcomp (Z₁.W.inclusionOver X).left) x₁)) ⊆
        closure (Set.singleton (dmFiniteTypeProperStacks.pointOfScheme X.X T₂
          (t₂.vcomp (Z₂.W.inclusionOver X).left) x₂)) →
      closure (Set.singleton (dmFiniteTypeProperStacks.pointOfScheme X.X T₂
          (t₂.vcomp (Z₂.W.inclusionOver X).left) x₂)) ⊆
        closure (Set.singleton (dmFiniteTypeProperStacks.pointOfScheme X.X T₁
          (t₁.vcomp (Z₁.W.inclusionOver X).left) x₁)) →
      Z₁.W = Z₂.W := by
    intro Z₁ Z₂ T₁ T₂ t₁ t₂ x₁ x₂ h₁ h₂ hm₁ hm₂
    obtain ⟨ι₁, hι₁_emb, hι₁_mk⟩ := Z₁.W.exists_isClosedEmbedding_points
    obtain ⟨ι₂, hι₂_emb, hι₂_mk⟩ := Z₂.W.exists_isClosedEmbedding_points
    have hcomm₁ := hcommgen Z₁ T₁ t₁ x₁ ι₁ hι₁_mk
    have hcomm₂ := hcommgen Z₂ T₂ t₂ x₂ ι₂ hι₂_mk
    have hr₁ := hclgen (dmFiniteTypeProperStacks.pointsTopology Z₁.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology X.X) ι₁ hι₁_emb
      (dmFiniteTypeProperStacks.pointOfScheme Z₁.W.toStack T₁ t₁ x₁) h₁
    have hr₂ := hclgen (dmFiniteTypeProperStacks.pointsTopology Z₂.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology X.X) ι₂ hι₂_emb
      (dmFiniteTypeProperStacks.pointOfScheme Z₂.W.toStack T₂ t₂ x₂) h₂
    rw [hcomm₁] at hr₁
    rw [hcomm₂] at hr₂
    -- range inclusion transfers to substack inclusion, via field points.
    have hsub : ∀ (Z₃ Z₄ : IntegralClosedSubstack X)
        (ι₃ : dmFiniteTypeProperStacks.points Z₃.W.toStack → dmFiniteTypeProperStacks.points X.X)
        (ι₄ : dmFiniteTypeProperStacks.points Z₄.W.toStack → dmFiniteTypeProperStacks.points X.X)
        (hι₃ : ∀ a : StackFieldPoint Z₃.W.toStack.toSchPseudofunctor,
          ι₃ (show dmFiniteTypeProperStacks.points Z₃.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
            (show dmFiniteTypeProperStacks.points X.X from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩))
        (hι₄ : ∀ a : StackFieldPoint Z₄.W.toStack.toSchPseudofunctor,
          ι₄ (show dmFiniteTypeProperStacks.points Z₄.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
            (show dmFiniteTypeProperStacks.points X.X from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩)),
        Set.range ι₃ ⊆ Set.range ι₄ → Z₃.W ≤ Z₄.W := by
      intro Z₃ Z₄ ι₃ ι₄ hι₃ hι₄ hrng
      refine ClosedSubstack.le_iff.mpr fun T' z hz => ?_
      refine IntegralClosedSubstack.map_mem_of_fieldPoints Z₃ (Z₃.W.inclusionOver X).left Z₄.W
        (fun b => ?_) T' ⟨z, hz⟩
      have himg : (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩) ∈ Set.range ι₃ :=
        ⟨Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩, hι₃ b⟩
      obtain ⟨q₄, hq₄⟩ := hrng himg
      obtain ⟨⟨S₄, hS₄, w₄⟩, rfl⟩ := Quot.exists_rep (show StackPoints Z₄.W.toStack from q₄)
      rw [hι₄ ⟨S₄, hS₄, w₄⟩] at hq₄
      exact ClosedSubstack.mem_of_points_eq Z₄.W ⟨b.S, b.isSpecOfField, b.x.obj⟩
        ⟨S₄, hS₄, w₄.obj⟩ hq₄.symm w₄.property
    exact le_antisymm
      (hsub Z₁ Z₂ ι₁ ι₂ hι₁_mk hι₂_mk (by rw [hr₁, hr₂]; exact hm₁))
      (hsub Z₂ Z₁ ι₂ ι₁ hι₂_mk hι₁_mk (by rw [hr₂, hr₁]; exact hm₂))
  have hWdet : ∀ (Z₁ Z₂ : IntegralClosedSubstack X), Z₁.W = Z₂.W → Z₁ = Z₂ :=
    fun Z₁ Z₂ hW => integralClosedSubstack_eq_of_W_eq hW
  refine ⟨B₀, hB₀, S, q, p, hqFT, hqQC, hpE,
    fun Z => ⟨closure ({aZ Z.1 Z.2} : Set S), by
      obtain ⟨C, hCmem, hCeq⟩ := haZcomp Z.1 Z.2
      exact hCeq ▸ hCmem⟩, ?_, fun Z => ?_⟩
  · -- Injectivity.
    rintro ⟨Z₁, hZ₁⟩ ⟨Z₂, hZ₂⟩ hφeq
    have hclos : closure ({aZ Z₁ hZ₁} : Set S) = closure ({aZ Z₂ hZ₂} : Set S) :=
      congrArg Subtype.val hφeq
    have ha₁in : aZ Z₁ hZ₁ ∈ closure ({aZ Z₂ hZ₂} : Set S) := hclos ▸ subset_closure rfl
    have ha₂in : aZ Z₂ hZ₂ ∈ closure ({aZ Z₁ hZ₁} : Set S) := hclos ▸ subset_closure rfl
    obtain ⟨T₁, t₁, x₁, hgen₁, hpt₁eq⟩ := haZwit Z₁ hZ₁
    obtain ⟨T₂, t₂, x₂, hgen₂, hpt₂eq⟩ := haZwit Z₂ hZ₂
    have hm₁ : closure (Set.singleton (dmFiniteTypeProperStacks.pointOfScheme X.X T₁
        (t₁.vcomp (Z₁.W.inclusionOver X).left) x₁)) ⊆
        closure (Set.singleton (dmFiniteTypeProperStacks.pointOfScheme X.X T₂
          (t₂.vcomp (Z₂.W.inclusionOver X).left) x₂)) := by
      rw [hpt₁eq, hpt₂eq]
      have h1 : ptf '' closure ({aZ Z₂ hZ₂} : Set S) ⊆ closure (ptf '' ({aZ Z₂ hZ₂} : Set S)) :=
        image_closure_subset_closure_image hcont
      rw [Set.image_singleton] at h1
      refine closure_minimal ?_ isClosed_closure
      intro q hq
      have hq' : q = ptf (aZ Z₁ hZ₁) := Set.mem_singleton_iff.mp hq
      subst hq'
      exact h1 (Set.mem_image_of_mem ptf ha₁in)
    have hm₂ : closure (Set.singleton (dmFiniteTypeProperStacks.pointOfScheme X.X T₂
        (t₂.vcomp (Z₂.W.inclusionOver X).left) x₂)) ⊆
        closure (Set.singleton (dmFiniteTypeProperStacks.pointOfScheme X.X T₁
          (t₁.vcomp (Z₁.W.inclusionOver X).left) x₁)) := by
      rw [hpt₁eq, hpt₂eq]
      have h1 : ptf '' closure ({aZ Z₁ hZ₁} : Set S) ⊆ closure (ptf '' ({aZ Z₁ hZ₁} : Set S)) :=
        image_closure_subset_closure_image hcont
      rw [Set.image_singleton] at h1
      refine closure_minimal ?_ isClosed_closure
      intro q hq
      have hq' : q = ptf (aZ Z₂ hZ₂) := Set.mem_singleton_iff.mp hq
      subst hq'
      exact h1 (Set.mem_image_of_mem ptf ha₂in)
    exact Subtype.ext (hWdet Z₁ Z₂ (hdeterm Z₁ Z₂ T₁ T₂ t₁ t₂ x₁ x₂ hgen₁ hgen₂ hm₁ hm₂))
  · exact ⟨aZ Z.1 Z.2, isGenericPoint_closure, haZwit Z.1 Z.2⟩

end HodgeAtoms.Stack
