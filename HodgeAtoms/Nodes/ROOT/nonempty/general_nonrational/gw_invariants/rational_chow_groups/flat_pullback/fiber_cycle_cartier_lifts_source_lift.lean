module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm_stack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The normalization lift for one inverse-image component: the composite
`source(N_Z) → Z → W` supplied by the geometric pullback datum factors through the
normalization `ν` of `W`. -/
@[blueprint "flat_pullback_normalized_divisor_fiber_cycle_cartier_lifts_source_lift"]
theorem flat_pullback_normalized_divisor_fiber_cycle_cartier_lifts_source_lift
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W) :
    let C := {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z}
    letI : Finite C := inverse_image_components_finite hX hY f hf W
    letI : Fintype C := Fintype.ofFinite C
    let IW := {D : IntegralClosedSubstack ν.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
    ∀ (N : ∀ Z : C, normalizationDatum X Z.1)
      (hd : ∀ Z : C, Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
      (φ : ∀ Z : C, substackFunctionField Y W →+* substackFunctionField X Z.1)
      (hPull : ∀ Z : C,
        ∃ fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
            ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp f.left)) ∧
          SubstackFunctionFieldPullback Y X W Z.1 fZ (φ Z)),
      ∀ Z : C,
        ∃ (fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y)),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
            ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp f.left)) ∧
          SubstackFunctionFieldPullback Y X W Z.1 fZ (φ Z) ∧
          ∃ a : StackOver.Hom (N Z).source ν.source,
            Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
              (a.left.vcomp (ν.nu.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left))
              ((N Z).nu.left.vcomp
                (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left))) := by
  classical
  intro C IW N hd φ hPull Z
  obtain ⟨fZ, hfZmod, hfZpull⟩ := hPull Z
  obtain ⟨c, U, i, j, hcmod, heq, hiopen, hidense, hUint, hidom, hjdom, hφ⟩ :=
    (substackFunctionFieldPullback_def Y X W Z.1 fZ (φ Z)).mp hfZpull
  letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X Z.1).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties X Z.1).2.2
  letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen Y W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties Y W).2.2
  have hPullg := (⟨fZ, c, U, i, j, hfZmod, hcmod, heq, hiopen, hidense, hUint, hidom,
    hjdom, hφ⟩ :
    ∃ (fZ' : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y))
      (c' : (selectedCoarseDenseAffineOpen X Z.1).1 ⟶
        (selectedCoarseDenseAffineOpen Y W).1)
      (U' : Scheme.{u}) (i' : U' ⟶ (selectedCoarseDenseAffineOpen X Z.1).2.2.1)
      (j' : U' ⟶ (selectedCoarseDenseAffineOpen Y W).2.2.1),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (fZ'.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
        ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp f.left)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((selectedCoarseDenseAffineOpen X Z.1).2.1.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom c'.left.hom))
        (fZ'.left.vcomp (selectedCoarseDenseAffineOpen Y W).2.1.left)) ∧
      yoneda.map i' ≫ (selectedCoarseDenseAffineOpen X Z.1).2.2.2.1 ≫ c'.left.hom =
        yoneda.map j' ≫ (selectedCoarseDenseAffineOpen Y W).2.2.2.1 ∧
      IsOpenImmersion i' ∧ DenseRange i' ∧ AlgebraicGeometry.IsIntegral U' ∧ IsDominant i' ∧ IsDominant j' ∧
      ∀ [AlgebraicGeometry.IsIntegral U'] [IsDominant i'] [IsDominant j'] (x : substackFunctionField Y W),
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap i') (φ Z x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap j') x)
  obtain ⟨g, hg⟩ := flat_pullback_normalized_divisor_local_orders_lift_g
    K hX hY f hf n hn k hk W hW ν Z.1 Z.2 (N Z) (hd Z) (φ Z) hPullg
  let a : StackOver.Hom (N Z).source ν.source :=
    show (N Z).source.toOver ⟶ ν.source.toOver from
      g ≫ ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W
  refine ⟨fZ, hfZmod, hfZpull, a, ?_⟩
  have isoOfMod : ∀ {F : SchPseudofunctor.{u}} {η θ : F ⟶ Y.X.toSchPseudofunctor},
      Pseudofunctor.StrongTrans.Modification η θ →
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory η θ) := by
    intro F η θ Γ
    have hG : ∀ a, IsGroupoid ((Y.X.toSchPseudofunctor).obj a) :=
      fun a => inferInstance
    have := hG
    let Γ' : η ⟶ θ := ⟨Γ⟩
    exact ⟨asIso Γ'⟩
  let e1 := Classical.choice hg
  let e2m := Classical.choice (nonempty_modification_symm_stack hfZmod)
  let mA : Pseudofunctor.StrongTrans.Modification
      (a.left.vcomp
        (ν.nu.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left))
      ((((g.left.vcomp
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left).vcomp
          ν.nu.left).vcomp (ClosedSubstack.inclusionOver Y W.W).left)) :=
    (Pseudofunctor.StrongTrans.associator a.left
      ν.nu.left (ClosedSubstack.inclusionOver Y W.W).left).symm.hom.as
  let mA2 : Pseudofunctor.StrongTrans.Modification
      ((((g.left.vcomp
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left).vcomp
          ν.nu.left).vcomp (ClosedSubstack.inclusionOver Y W.W).left))
      (g.left.vcomp
        ((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp
          (ν.nu.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left))) :=
    ((Pseudofunctor.StrongTrans.associator
        (g.left.vcomp (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)
        ν.nu.left (ClosedSubstack.inclusionOver Y W.W).left).hom.as).vcomp
      ((Pseudofunctor.StrongTrans.associator g.left
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
        (ν.nu.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)).hom.as)
  let m2 : Pseudofunctor.StrongTrans.Modification
      ((N Z).nu.left.vcomp
        ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp f.left))
      ((N Z).nu.left.vcomp
        (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)) :=
    (Pseudofunctor.StrongTrans.whiskerLeft (N Z).nu.left
      (Pseudofunctor.StrongTrans.Hom.of e2m)).as
  have hcomp : ∀ {F G H : SchPseudofunctor.{u}} (η : F ⟶ G) (θ : G ⟶ H),
      η ≫ θ = η.vcomp θ := fun η θ => rfl
  have e1m : Pseudofunctor.StrongTrans.Modification
      (g.left.vcomp
        ((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp
          (ν.nu.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)))
      ((N Z).nu.left.vcomp
        ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp f.left)) := by
    simp only [← hcomp]
    exact e1.hom.as
  let m : Pseudofunctor.StrongTrans.Modification
      (a.left.vcomp
        (ν.nu.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left))
      ((N Z).nu.left.vcomp
        (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)) :=
    (mA.vcomp mA2).vcomp (e1m.vcomp m2)
  exact isoOfMod m

end HodgeAtoms.Stack
