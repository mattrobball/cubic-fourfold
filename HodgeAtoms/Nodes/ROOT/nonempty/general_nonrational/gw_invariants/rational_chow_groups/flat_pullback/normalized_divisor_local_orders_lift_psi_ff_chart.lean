module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The function-field chart over a common integral scheme: carrying the full chart data
of the two normalization data and of `φ`, there is an integral scheme `Ω` mapping
dominantly to the three chart schemes, compatibly over the function fields of `Z` and `W`,
on which the composite field map `ψ` is read as the pullback along the two maps to the
selected dense affine opens of the normalization sources. This is the function-field half
of `flat_pullback_normalized_divisor_local_orders_lift_psi_common_chart`. -/
@[blueprint "flat_pullback_normalized_divisor_local_orders_lift_psi_ff_chart"]
theorem flat_pullback_normalized_divisor_local_orders_lift_psi_ff_chart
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
    (hPull :
      let AW := selectedCoarseDenseAffineOpen Y W
      let AZ := selectedCoarseDenseAffineOpen X Z
      letI : AlgebraicGeometry.IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties Y W).2.2
      letI : AlgebraicGeometry.IsIntegral AZ.2.2.1 := (selectedCoarseDenseAffineOpen_properties X Z).2.2
      ∃ (fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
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
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap j) x) :
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X Z).2.2.1 :=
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
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap β) x) := by
  classical
  obtain ⟨fZ, c0, U0, i0, j0, hm1φ, hm2φ, hyonφ, hi0open, hi0dense, hU0, hi0dom, hj0dom,
    hffφ⟩ := hPull
  haveI : AlgebraicGeometry.IsIntegral U0 := hU0
  haveI : IsDominant i0 := hi0dom
  haveI : IsDominant j0 := hj0dom
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen Y W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties Y W).2.2
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X Z).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties X Z).2.2
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).2.2
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
  have hν := ν.fieldIso_pullback
  rw [normalizationFieldPullback_eq] at hν
  obtain ⟨_, _, _, _, Uν, Tν, aν, iν, gν, hTν, hiνdom, hgνdom, tProdν, hEtProdν, hSurjProdν,
    tOpenν, tSν, hEtOpenν, hEtSν, hm1ν, hm2ν, hm3ν, hm4ν, hffν⟩ := hν
  haveI : AlgebraicGeometry.IsIntegral Tν := hTν
  haveI : IsDominant iν := hiνdom
  haveI : IsDominant gν := hgνdom
  have hN := N.fieldIso_pullback
  rw [normalizationFieldPullback_eq] at hN
  obtain ⟨_, _, _, _, UN, TN, aN, iN, gN, hTN, hiNdom, hgNdom, tProdN, hEtProdN, hSurjProdN,
    tOpenN, tS_N, hEtOpenN, hEtS_N, hm1N, hm2N, hm3N, hm4N, hffN⟩ := hN
  haveI : AlgebraicGeometry.IsIntegral TN := hTN
  haveI : IsDominant iN := hiNdom
  haveI : IsDominant gN := hgNdom
  have hrelν : (AlgebraicGeometry.Scheme.Hom.functionFieldMap iν).hom.comp
        ν.fieldIso.toRingHom =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap gν).hom := by
    ext x
    exact hffν x
  have hrelN : (AlgebraicGeometry.Scheme.Hom.functionFieldMap iN).hom.comp
        N.fieldIso.toRingHom =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap gN).hom := by
    ext x
    exact hffN x
  have hrelφ : (AlgebraicGeometry.Scheme.Hom.functionFieldMap i0).hom.comp φ =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap j0).hom := by
    ext x
    exact hffφ x
  have htensor : ∀ {K A B : Type u} [Field K] [Field A] [Field B] [Algebra K A]
      [Algebra K B],
      ∃ (F : Type u) (_ : Field F) (eA : A →+* F) (eB : B →+* F),
        eA.comp (algebraMap K A) = eB.comp (algebraMap K B) := by
    intro K A B _ _ _ _ _
    obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct K A B)
    letI : m.IsMaximal := hm
    refine ⟨TensorProduct K A B ⧸ m, Ideal.Quotient.field m,
      (Ideal.Quotient.mk m).comp
        (Algebra.TensorProduct.includeLeft (R := K) (S := K)).toRingHom,
      (Ideal.Quotient.mk m).comp
        (Algebra.TensorProduct.includeRight (R := K)).toRingHom, ?_⟩
    ext r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [AlgHom.commutes, AlgHom.commutes]
  letI : Algebra (selectedCoarseDenseAffineOpen X Z).2.2.1.functionField TN.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap gN).hom.toAlgebra
  letI : Algebra (selectedCoarseDenseAffineOpen X Z).2.2.1.functionField U0.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap i0).hom.toAlgebra
  obtain ⟨F1, hF1, eN1, e01, ht1⟩ := htensor
    (K := (selectedCoarseDenseAffineOpen X Z).2.2.1.functionField)
    (A := TN.functionField) (B := U0.functionField)
  letI : Field F1 := hF1
  have ht1' : eN1.comp (AlgebraicGeometry.Scheme.Hom.functionFieldMap gN).hom =
      e01.comp (AlgebraicGeometry.Scheme.Hom.functionFieldMap i0).hom := by
    simpa only [RingHom.algebraMap_toAlgebra] using ht1
  letI : Algebra (selectedCoarseDenseAffineOpen Y W).2.2.1.functionField F1 :=
    (e01.comp (AlgebraicGeometry.Scheme.Hom.functionFieldMap j0).hom).toAlgebra
  letI : Algebra (selectedCoarseDenseAffineOpen Y W).2.2.1.functionField Tν.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap gν).hom.toAlgebra
  obtain ⟨F, hF, eF1, eFν, ht2⟩ := htensor
    (K := (selectedCoarseDenseAffineOpen Y W).2.2.1.functionField)
    (A := F1) (B := Tν.functionField)
  letI : Field F := hF
  have ht2' : eF1.comp (e01.comp
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap j0).hom) =
      eFν.comp (AlgebraicGeometry.Scheme.Hom.functionFieldMap gν).hom := by
    simpa only [RingHom.algebraMap_toAlgebra] using ht2
  have ht1'' : (eF1.comp eN1).comp
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap gN).hom =
      (eF1.comp e01).comp (AlgebraicGeometry.Scheme.Hom.functionFieldMap i0).hom := by
    rw [RingHom.comp_assoc, RingHom.comp_assoc, ht1']
  have hffSpec : ∀ {X0 : Scheme.{u}} [AlgebraicGeometry.IsIntegral X0] (φ0 : X0.functionField →+* F),
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap
        (Spec.map (CommRingCat.ofHom φ0) ≫ X0.fromSpecStalk (genericPoint X0))).hom =
      (algebraMap F (Spec (CommRingCat.of F)).functionField).comp φ0 := by
    intro X0 _ φ0
    haveI : IsDominant (Spec.map (CommRingCat.ofHom φ0) ≫
        X0.fromSpecStalk (genericPoint X0)) := inferInstance
    have hθ : (Spec (CommRingCat.of F)).fromSpecStalk
          (genericPoint (Spec (CommRingCat.of F))) =
        Spec.map (CommRingCat.ofHom
          (algebraMap F (Spec (CommRingCat.of F)).functionField)) := by
      rw [AlgebraicGeometry.Spec.fromSpecStalk_eq]
      congr 1
    have key : (CommRingCat.ofHom φ0 ≫ CommRingCat.ofHom
          (algebraMap F (Spec (CommRingCat.of F)).functionField)) =
        AlgebraicGeometry.Scheme.Hom.functionFieldMap
          (Spec.map (CommRingCat.ofHom φ0) ≫ X0.fromSpecStalk (genericPoint X0)) :=
      (AlgebraicGeometry.Scheme.Hom.eq_functionFieldMap_iff _ _).mpr (by
        simp only [Spec.map_comp, ← hθ, Category.assoc])
    rw [← key]
    simp
  set aΩ : Spec (CommRingCat.of F) ⟶ TN :=
    Spec.map (CommRingCat.ofHom (eF1.comp eN1)) ≫ TN.fromSpecStalk (genericPoint TN) with haΩ
  set bΩ : Spec (CommRingCat.of F) ⟶ Tν :=
    Spec.map (CommRingCat.ofHom eFν) ≫ Tν.fromSpecStalk (genericPoint Tν) with hbΩ
  set cΩ : Spec (CommRingCat.of F) ⟶ U0 :=
    Spec.map (CommRingCat.ofHom (eF1.comp e01)) ≫ U0.fromSpecStalk (genericPoint U0) with hcΩ
  set α : Spec (CommRingCat.of F) ⟶
      (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1 := aΩ ≫ iN with hαdef
  set β : Spec (CommRingCat.of F) ⟶
      (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 := bΩ ≫ iν with hβdef
  haveI : AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of F)) := inferInstance
  haveI : IsDominant aΩ := by rw [haΩ]; infer_instance
  haveI : IsDominant bΩ := by rw [hbΩ]; infer_instance
  haveI : IsDominant cΩ := by rw [hcΩ]; infer_instance
  haveI : IsDominant α := by rw [hαdef]; infer_instance
  haveI : IsDominant β := by rw [hβdef]; infer_instance
  have hffa : (AlgebraicGeometry.Scheme.Hom.functionFieldMap aΩ).hom =
      (algebraMap F (Spec (CommRingCat.of F)).functionField).comp (eF1.comp eN1) := by
    exact hffSpec _
  have hffb : (AlgebraicGeometry.Scheme.Hom.functionFieldMap bΩ).hom =
      (algebraMap F (Spec (CommRingCat.of F)).functionField).comp eFν := by
    exact hffSpec _
  have hffc : (AlgebraicGeometry.Scheme.Hom.functionFieldMap cΩ).hom =
      (algebraMap F (Spec (CommRingCat.of F)).functionField).comp (eF1.comp e01) := by
    exact hffSpec _
  have hE1 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap aΩ).hom.comp
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap gN).hom =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap cΩ).hom.comp
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap i0).hom := by
    rw [hffa, hffc]
    simp only [RingHom.comp_assoc]
    rw [ht1']
  have hE2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap bΩ).hom.comp
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap gν).hom =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap cΩ).hom.comp
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap j0).hom := by
    rw [hffb, hffc, RingHom.comp_assoc, RingHom.comp_assoc, RingHom.comp_assoc, ht2']
  have hαff : (AlgebraicGeometry.Scheme.Hom.functionFieldMap α).hom =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap aΩ).hom.comp
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap iN).hom := by
    exact congrArg CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp aΩ iN)
  have hβff : (AlgebraicGeometry.Scheme.Hom.functionFieldMap β).hom =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap bΩ).hom.comp
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap iν).hom := by
    exact congrArg CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp bΩ iν)
  have hψid : (AlgebraicGeometry.Scheme.Hom.functionFieldMap α).hom.comp
        (N.fieldIso.toRingHom.comp (φ.comp ν.fieldIso.symm.toRingHom)) =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap β).hom := by
    ext x
    show (AlgebraicGeometry.Scheme.Hom.functionFieldMap α).hom
        (N.fieldIso.toRingHom (φ (ν.fieldIso.symm.toRingHom x))) =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap β).hom x
    have e1 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap α).hom
          (N.fieldIso.toRingHom (φ (ν.fieldIso.symm.toRingHom x))) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap aΩ).hom
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap iN).hom
            (N.fieldIso.toRingHom (φ (ν.fieldIso.symm.toRingHom x)))) :=
      congrFun (congrArg DFunLike.coe hαff) _
    have e2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap iN).hom
          (N.fieldIso.toRingHom (φ (ν.fieldIso.symm.toRingHom x))) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap gN).hom
          (φ (ν.fieldIso.symm.toRingHom x)) :=
      congrFun (congrArg DFunLike.coe hrelN) _
    have e3 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap aΩ).hom
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap gN).hom
            (φ (ν.fieldIso.symm.toRingHom x))) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap cΩ).hom
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap i0).hom
            (φ (ν.fieldIso.symm.toRingHom x))) :=
      congrFun (congrArg DFunLike.coe hE1) _
    have e4 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap i0).hom
          (φ (ν.fieldIso.symm.toRingHom x)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap j0).hom
          (ν.fieldIso.symm.toRingHom x) :=
      congrFun (congrArg DFunLike.coe hrelφ) _
    have e5 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap cΩ).hom
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap j0).hom
            (ν.fieldIso.symm.toRingHom x)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap bΩ).hom
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap gν).hom
            (ν.fieldIso.symm.toRingHom x)) :=
      congrFun (congrArg DFunLike.coe hE2.symm) _
    have e6 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap gν).hom
          (ν.fieldIso.symm.toRingHom x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap iν).hom x := by
      have hx := congrFun (congrArg DFunLike.coe hrelν) (ν.fieldIso.symm.toRingHom x)
      change (AlgebraicGeometry.Scheme.Hom.functionFieldMap iν).hom
            (ν.fieldIso (ν.fieldIso.symm x)) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap gν).hom
            (ν.fieldIso.symm x) at hx
      rw [RingEquiv.apply_symm_apply] at hx
      exact hx.symm
    have e7 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap β).hom x =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap bΩ).hom
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap iν).hom x) :=
      congrFun (congrArg DFunLike.coe hβff) x
    rw [e1, e2, e3, e4, e5, e6, ← e7]
  have hffψ : ∀ [AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of F))] [IsDominant α] [IsDominant β]
      (x : substackFunctionField ν.source ν.sourceWhole),
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap α)
          ((N.fieldIso.toRingHom.comp (φ.comp ν.fieldIso.symm.toRingHom)) x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap β) x := by
    intro _ _ _ x
    have hx := congrFun (congrArg DFunLike.coe hψid) x
    exact hx
  refine ⟨UN, TN, aN, iN, gN, tProdN, hEtProdN, hSurjProdN, tOpenN, tS_N, hTN, hiNdom, hgNdom,
    Uν, Tν, aν, iν, gν, tProdν, hEtProdν, hSurjProdν, tOpenν, tSν, hTν, hiνdom, hgνdom,
    fZ, c0, U0, i0, j0, hi0open, hi0dense, hU0, hi0dom, hj0dom,
    Spec (CommRingCat.of F), aΩ, bΩ, cΩ, α, β, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    hEtOpenN, hEtS_N, hm1N, hm2N, hm3N, hm4N, hffN,
    hEtOpenν, hEtSν, hm1ν, hm2ν, hm3ν, hm4ν, hffν,
    hm1φ, hm2φ, hyonφ, hffφ, hαdef, hβdef, hE1, hE2, hffψ⟩

end HodgeAtoms.Stack
