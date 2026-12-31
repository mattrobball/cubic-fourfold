module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_psi_coarse_key_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_psi_coarse_key_fiber_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.coarse_key_function_field_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.coarse_key_function_field_comp_left
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.quasi_compact_toYoneda_id
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The coarse identification for the common chart: for the chart data supplied by
`flat_pullback_normalized_divisor_local_orders_lift_psi_ff_chart`, there is a common
integral chart whose two maps to the selected dense affine opens of the normalization
sources are compatible over the coarse morphism induced by `g`, and on which the composite
field map `ψ` is read as the pullback. This is the coarse half of
`flat_pullback_normalized_divisor_local_orders_lift_psi_common_chart`. -/
@[blueprint "flat_pullback_normalized_divisor_local_orders_lift_psi_coarse_key"]
theorem flat_pullback_normalized_divisor_local_orders_lift_psi_coarse_key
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
    (φ : substackFunctionField Y W →+* substackFunctionField X Z)
    (hA :     letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X Z).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties X Z).2.2
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen Y W).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties Y W).2.2
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).2.2
    ∃ (UN TN : Scheme.{u}) (aN : TN ⟶ UN)
      (iN : TN ⟶ (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1)
      (gN : TN ⟶ (selectedCoarseDenseAffineOpen X Z).2.2.1)
      (tProdN : (schemeStack UN).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} N.nu.left N.birationalOpenMap.left))
      (_hEtProdN : IsRepresentableWith (HoldsViaSome @Etale) tProdN)
      (_hSurjProdN : IsRepresentableWith (HoldsViaSome @Surjective) tProdN)
      (tOpenN : StackInGroupoids.Hom (schemeStack TN) N.birationalOpen.X)
      (tS_N : StackInGroupoids.Hom (schemeStack TN) N.sourceWhole.W.toStack)
      (_hTN : AlgebraicGeometry.IsIntegral TN) (_hiNdom : IsDominant iN) (_hgNdom : IsDominant gN)
      (Uν Tν : Scheme.{u}) (aν : Tν ⟶ Uν)
      (iν : Tν ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1)
      (gν : Tν ⟶ (selectedCoarseDenseAffineOpen Y W).2.2.1)
      (tProdν : (schemeStack Uν).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.nu.left ν.birationalOpenMap.left))
      (_hEtProdν : IsRepresentableWith (HoldsViaSome @Etale) tProdν)
      (_hSurjProdν : IsRepresentableWith (HoldsViaSome @Surjective) tProdν)
      (tOpenν : StackInGroupoids.Hom (schemeStack Tν) ν.birationalOpen.X)
      (tSν : StackInGroupoids.Hom (schemeStack Tν) ν.sourceWhole.W.toStack)
      (_hTν : AlgebraicGeometry.IsIntegral Tν) (_hiνdom : IsDominant iν) (_hgνdom : IsDominant gν)
      (fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
      (c0 : (selectedCoarseDenseAffineOpen X Z).1 ⟶
        (selectedCoarseDenseAffineOpen Y W).1)
      (U0 : Scheme.{u})
      (i0 : U0 ⟶ (selectedCoarseDenseAffineOpen X Z).2.2.1)
      (j0 : U0 ⟶ (selectedCoarseDenseAffineOpen Y W).2.2.1)
      (_hi0open : IsOpenImmersion i0) (_hi0dense : DenseRange i0)
      (_hU0 : AlgebraicGeometry.IsIntegral U0) (_hi0dom : IsDominant i0) (_hj0dom : IsDominant j0)
      (Ω : Scheme.{u}) (aΩ : Ω ⟶ TN) (bΩ : Ω ⟶ Tν) (cΩ : Ω ⟶ U0)
      (α : Ω ⟶ (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1)
      (β : Ω ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1)
      (_hΩ : AlgebraicGeometry.IsIntegral Ω) (_haΩdom : IsDominant aΩ) (_hbΩdom : IsDominant bΩ)
      (_hcΩdom : IsDominant cΩ) (_hαdom : IsDominant α) (_hβdom : IsDominant β),
      IsRepresentableWith (HoldsViaSome @Etale) tOpenN ∧
        IsRepresentableWith (HoldsViaSome @Etale) tS_N ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map aN)).vcomp
            (tProdN.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              N.nu.left N.birationalOpenMap.left))) tOpenN) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (tS_N.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left)
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map aN)).vcomp
            (tProdN.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              N.nu.left N.birationalOpenMap.left)))) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (tOpenN.vcomp (N.birationalOpenMap.left.vcomp
            (selectedCoarseDenseAffineOpen X Z).2.1.left))
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map gN ≫
            (selectedCoarseDenseAffineOpen X Z).2.2.2.1))) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (tS_N.vcomp (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.1.left)
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map iN ≫
            (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1))) ∧
        (∀ x : (selectedCoarseDenseAffineOpen X Z).2.2.1.functionField,
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap iN) (N.fieldIso x) =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap gN) x) ∧
        IsRepresentableWith (HoldsViaSome @Etale) tOpenν ∧
        IsRepresentableWith (HoldsViaSome @Etale) tSν ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map aν)).vcomp
            (tProdν.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              ν.nu.left ν.birationalOpenMap.left))) tOpenν) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (tSν.vcomp (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map aν)).vcomp
            (tProdν.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              ν.nu.left ν.birationalOpenMap.left)))) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (tOpenν.vcomp (ν.birationalOpenMap.left.vcomp
            (selectedCoarseDenseAffineOpen Y W).2.1.left))
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map gν ≫
            (selectedCoarseDenseAffineOpen Y W).2.2.2.1))) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (tSν.vcomp (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left)
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map iν ≫
            (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1))) ∧
        (∀ x : (selectedCoarseDenseAffineOpen Y W).2.2.1.functionField,
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap iν) (ν.fieldIso x) =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap gν) x) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
          ((ClosedSubstack.inclusionOver X Z.W).left.vcomp f.left)) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((selectedCoarseDenseAffineOpen X Z).2.1.left.vcomp
            (HodgeAtoms.Stack.ofPresheafHom c0.left.hom))
          (fZ.left.vcomp (selectedCoarseDenseAffineOpen Y W).2.1.left)) ∧
        yoneda.map i0 ≫ (selectedCoarseDenseAffineOpen X Z).2.2.2.1 ≫ c0.left.hom =
          yoneda.map j0 ≫ (selectedCoarseDenseAffineOpen Y W).2.2.2.1 ∧
        (∀ [AlgebraicGeometry.IsIntegral U0] [IsDominant i0] [IsDominant j0]
            (x : substackFunctionField Y W),
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap i0) (φ x) =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap j0) x) ∧
        α = aΩ ≫ iN ∧ β = bΩ ≫ iν ∧
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap aΩ).hom.comp
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap gN).hom =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap cΩ).hom.comp
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap i0).hom ∧
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap bΩ).hom.comp
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap gν).hom =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap cΩ).hom.comp
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap j0).hom ∧
        (∀ [AlgebraicGeometry.IsIntegral Ω] [IsDominant α] [IsDominant β]
            (x : substackFunctionField ν.source ν.sourceWhole),
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap α)
              ((N.fieldIso.toRingHom.comp (φ.comp ν.fieldIso.symm.toRingHom)) x) =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap β) x))
    (g : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hg : Nonempty
      ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫
          (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left))
    (c : (selectedCoarseDenseAffineOpen N.source N.sourceWhole).1 ⟶
        (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1)
    (hc : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.1.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
        (((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.vcomp g.left).vcomp
          (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left))) :
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).2.2
    ∃ (Ω : Scheme.{u}) (_hΩ : AlgebraicGeometry.IsIntegral Ω)
        (α : Ω ⟶ (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1)
        (β : Ω ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1)
        (_hα : IsDominant α) (_hβ : IsDominant β),
      yoneda.map α ≫ (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1 ≫
          c.left.hom =
        yoneda.map β ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 ∧
      (∀ [AlgebraicGeometry.IsIntegral Ω] [IsDominant α] [IsDominant β]
        (x : substackFunctionField ν.source ν.sourceWhole),
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap α)
            ((N.fieldIso.toRingHom.comp (φ.comp ν.fieldIso.symm.toRingHom)) x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap β) x) := by
  classical
  apply Exists.elim hA
  intro UN x1
  apply Exists.elim x1
  intro TN x2
  apply Exists.elim x2
  intro aN x3
  apply Exists.elim x3
  intro iN x4
  apply Exists.elim x4
  intro gN x5
  apply Exists.elim x5
  intro tProdN x6
  apply Exists.elim x6
  intro hEtProdN x7
  apply Exists.elim x7
  intro hSurjProdN x8
  apply Exists.elim x8
  intro tOpenN x9
  apply Exists.elim x9
  intro tS_N x10
  apply Exists.elim x10
  intro hTN x11
  apply Exists.elim x11
  intro hiNdom x12
  apply Exists.elim x12
  intro hgNdom x13
  apply Exists.elim x13
  intro Uν x14
  apply Exists.elim x14
  intro Tν x15
  apply Exists.elim x15
  intro aν x16
  apply Exists.elim x16
  intro iν x17
  apply Exists.elim x17
  intro gν x18
  apply Exists.elim x18
  intro tProdν x19
  apply Exists.elim x19
  intro hEtProdν x20
  apply Exists.elim x20
  intro hSurjProdν x21
  apply Exists.elim x21
  intro tOpenν x22
  apply Exists.elim x22
  intro tSν x23
  apply Exists.elim x23
  intro hTν x24
  apply Exists.elim x24
  intro hiνdom x25
  apply Exists.elim x25
  intro hgνdom x26
  apply Exists.elim x26
  intro fZ x27
  apply Exists.elim x27
  intro c0 x28
  apply Exists.elim x28
  intro U0 x29
  apply Exists.elim x29
  intro i0 x30
  apply Exists.elim x30
  intro j0 x31
  apply Exists.elim x31
  intro hi0open x32
  apply Exists.elim x32
  intro hi0dense x33
  apply Exists.elim x33
  intro hU0 x34
  apply Exists.elim x34
  intro hi0dom x35
  apply Exists.elim x35
  intro hj0dom x36
  apply Exists.elim x36
  intro Ω x37
  apply Exists.elim x37
  intro aΩ x38
  apply Exists.elim x38
  intro bΩ x39
  apply Exists.elim x39
  intro cΩ x40
  apply Exists.elim x40
  intro α x41
  apply Exists.elim x41
  intro β x42
  apply Exists.elim x42
  intro hΩ x43
  apply Exists.elim x43
  intro haΩdom x44
  apply Exists.elim x44
  intro hbΩdom x45
  apply Exists.elim x45
  intro hcΩdom x46
  apply Exists.elim x46
  intro hαdom x47
  apply Exists.elim x47
  intro hβdom hP
  obtain ⟨hEtOpenN, hEtS_N, hm1N, hm2N, hm3N, hm4N, hffN,
    hEtOpenν, hEtSν, hm1ν, hm2ν, hm3ν, hm4ν, hffν,
    hm5, hm6, heqE, hffφ, hαeq, hβeq, hE1, hE2, hffψ⟩ := hP
  haveI : AlgebraicGeometry.IsIntegral Ω := hΩ
  haveI : IsDominant α := hαdom
  haveI : IsDominant β := hβdom
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).2.2
  -- Work over the generic point of `Ω`: a field spectrum, where the two stack
  -- points can be compared in a single fibre.
  set η : Spec (CommRingCat.of Ω.functionField) ⟶ Ω :=
    Ω.fromSpecStalk (genericPoint Ω) with hηdef
  set α' : Spec (CommRingCat.of Ω.functionField) ⟶
      (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1 := η ≫ α with hα'def
  set β' : Spec (CommRingCat.of Ω.functionField) ⟶
      (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 := η ≫ β with hβ'def
  haveI : AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of Ω.functionField)) := inferInstance
  have hψ' : ∀ [AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of Ω.functionField))] [IsDominant α']
      [IsDominant β'] (x : substackFunctionField ν.source ν.sourceWhole),
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap α')
          ((N.fieldIso.toRingHom.comp (φ.comp ν.fieldIso.symm.toRingHom)) x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap β') x :=
    coarseKey_functionFieldMap_comp_left Ω η α β
      (N.fieldIso.toRingHom.comp (φ.comp ν.fieldIso.symm.toRingHom)) hffψ
  haveI : AlgebraicGeometry.IsIntegral TN := hTN
  haveI : AlgebraicGeometry.IsIntegral Tν := hTν
  haveI : AlgebraicGeometry.IsIntegral U0 := hU0
  haveI : IsDominant iN := hiNdom
  haveI : IsDominant gN := hgNdom
  haveI : IsDominant iν := hiνdom
  haveI : IsDominant gν := hgνdom
  haveI : IsDominant i0 := hi0dom
  haveI : IsDominant j0 := hj0dom
  haveI : IsDominant aΩ := haΩdom
  haveI : IsDominant bΩ := hbΩdom
  haveI : IsDominant cΩ := hcΩdom
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X Z).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties X Z).2.2
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen Y W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties Y W).2.2
  -- The three maps from the generic point agree over `V_Z` and over `V_W` as
  -- scheme maps, by the function-field equations `hE1`, `hE2` and uniqueness
  -- of the pullback of rational functions. Both are instances of the one
  -- typed argument `coarseKey_comp_eq_of_functionFieldMap_comp_eq` over
  -- abstract chart schemes, applied twice below.
  haveI : IsAffine (selectedCoarseDenseAffineOpen X Z).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties X Z).1
  haveI : IsAffine (selectedCoarseDenseAffineOpen Y W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties Y W).1
  have hZN : (η ≫ aΩ) ≫ gN = (η ≫ cΩ) ≫ i0 :=
    coarseKey_comp_eq_of_functionFieldMap_comp_eq Ω η aΩ cΩ gN i0 hE1
  have hWνeq : (η ≫ bΩ) ≫ gν = (η ≫ cΩ) ≫ j0 :=
    coarseKey_comp_eq_of_functionFieldMap_comp_eq Ω η bΩ cΩ gν j0 hE2
  let Fbar : Type u := AlgebraicClosure Ω.functionField
  let pbar : Spec (CommRingCat.of Fbar) ⟶ Spec (CommRingCat.of Ω.functionField) :=
    Spec.map (CommRingCat.ofHom (algebraMap Ω.functionField Fbar))
  have hZNbar : (pbar ≫ η ≫ aΩ) ≫ gN = (pbar ≫ η ≫ cΩ) ≫ i0 := by
    simpa [Category.assoc] using congrArg (fun m => pbar ≫ m) hZN
  have hWνeqbar : (pbar ≫ η ≫ bΩ) ≫ gν = (pbar ≫ η ≫ cΩ) ≫ j0 := by
    simpa [Category.assoc] using congrArg (fun m => pbar ≫ m) hWνeq
  have hiso : Nonempty
      ((((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (pbar ≫ η ≫ aΩ)))).vcomp tS_N).vcomp
        ((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.vcomp g.left)).app
          (.mk (Opposite.op (Spec (CommRingCat.of Fbar))))).toFunctor.obj
            ⟨⟨𝟙 _⟩⟩ ≅
        (((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (pbar ≫ η ≫ bΩ)))).vcomp tSν)).app
          (.mk (Opposite.op (Spec (CommRingCat.of Fbar))))).toFunctor.obj
            ⟨⟨𝟙 _⟩⟩) :=
    flat_pullback_normalized_divisor_local_orders_lift_psi_coarse_key_fiber_iso
      K f hf n hn k hk W hW ν Z hZ N hd g hg
      UN TN aN iN gN tProdN tOpenN tS_N hEtOpenN hEtS_N hm1N hm2N hm3N hm4N
      Uν Tν aν iν gν tProdν tOpenν tSν hEtOpenν hEtSν hm1ν hm2ν hm3ν hm4ν
      fZ c0 hm5 hm6 U0 i0 j0 heqE Fbar (pbar ≫ η ≫ aΩ) (pbar ≫ η ≫ bΩ) (pbar ≫ η ≫ cΩ)
      hZNbar hWνeqbar
  have htrBar : yoneda.map ((pbar ≫ η ≫ aΩ) ≫ iN) ≫
        (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1 ≫ c.left.hom =
      yoneda.map ((pbar ≫ η ≫ bΩ) ≫ iν) ≫
        (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 :=
    flat_pullback_normalized_divisor_local_orders_lift_psi_coarse_key_transport
      K W ν Z N g c hc (Spec (CommRingCat.of Fbar)) TN Tν (pbar ≫ η ≫ aΩ) (pbar ≫ η ≫ bΩ)
      iN iν tS_N tSν hm4N hm4ν hiso
  have htr : yoneda.map ((η ≫ aΩ) ≫ iN) ≫
        (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1 ≫ c.left.hom =
      yoneda.map ((η ≫ bΩ) ≫ iν) ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 := by
    let Mν := (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left
    have hMν : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace Mν.obj := Mν.property
    obtain ⟨Uπ, aπ, haπ⟩ := hMν.exists_etaleAtlas
    let πM : EtalePresentation Mν.obj := ⟨Uπ, aπ, haπ⟩
    have hinj := HodgeAtoms.Stack.StacksBridge.injective_map_specMap_of_isAlgebraicSpace
      hMν πM (algebraMap Ω.functionField Fbar)
    apply CategoryTheory.yonedaEquiv.injective
    apply hinj
    rw [CategoryTheory.yonedaEquiv_apply, CategoryTheory.yonedaEquiv_apply]
    have hL : Mν.obj.map pbar.op
        ((yoneda.map ((η ≫ aΩ) ≫ iN) ≫
          (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1 ≫ c.left.hom).app
          (Opposite.op (Spec (CommRingCat.of Ω.functionField))) (𝟙 _)) =
        (yoneda.map ((pbar ≫ η ≫ aΩ) ≫ iN) ≫
          (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1 ≫ c.left.hom).app
          (Opposite.op (Spec (CommRingCat.of Fbar))) (𝟙 _) := by
      have hnat := congrArg (fun f => f (𝟙 _))
        ((yoneda.map ((η ≫ aΩ) ≫ iN) ≫
          (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1 ≫ c.left.hom).naturality
          pbar.op)
      simpa [Category.assoc] using hnat.symm
    have hR : Mν.obj.map pbar.op
        ((yoneda.map ((η ≫ bΩ) ≫ iν) ≫
          (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1).app
          (Opposite.op (Spec (CommRingCat.of Ω.functionField))) (𝟙 _)) =
        (yoneda.map ((pbar ≫ η ≫ bΩ) ≫ iν) ≫
          (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1).app
          (Opposite.op (Spec (CommRingCat.of Fbar))) (𝟙 _) := by
      have hnat := congrArg (fun f => f (𝟙 _))
        ((yoneda.map ((η ≫ bΩ) ≫ iν) ≫
          (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1).naturality
          pbar.op)
      simpa [Category.assoc] using hnat.symm
    change Mν.obj.map pbar.op
        ((yoneda.map ((η ≫ aΩ) ≫ iN) ≫
          (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1 ≫ c.left.hom).app
          (Opposite.op (Spec (CommRingCat.of Ω.functionField))) (𝟙 _)) =
      Mν.obj.map pbar.op
        ((yoneda.map ((η ≫ bΩ) ≫ iν) ≫
          (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1).app
          (Opposite.op (Spec (CommRingCat.of Ω.functionField))) (𝟙 _))
    rw [hL, hR]
    exact congrArg (fun (η' : yoneda.obj (Spec (CommRingCat.of Fbar)) ⟶ Mν.obj) =>
      η'.app (Opposite.op (Spec (CommRingCat.of Fbar))) (𝟙 _)) htrBar
  have hα'eq : α' = (η ≫ aΩ) ≫ iN := by
    rw [hα'def, hαeq, Category.assoc]
  have hβ'eq : β' = (η ≫ bΩ) ≫ iν := by
    rw [hβ'def, hβeq, Category.assoc]
  have hcoarse : yoneda.map α' ≫
        (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1 ≫ c.left.hom =
      yoneda.map β' ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 := by
    rw [hα'eq, hβ'eq]
    exact htr
  exact ⟨Spec (CommRingCat.of Ω.functionField), inferInstance, α', β', inferInstance,
    inferInstance, hcoarse, hψ'⟩

end HodgeAtoms.Stack
