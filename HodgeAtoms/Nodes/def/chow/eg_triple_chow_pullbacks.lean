module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_is_separated_dm_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_and_pure_rel_dim_comp
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_zero_cycles
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_injective

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Point" => Over.mk (𝟙 S)
local notation "Tgrp" t => TauCeti.SplitTorus.groupScheme K (ULift (Fin t))
local notation "T" t => Grp.X (Tgrp t)
local notation "BT" t => quotientStackOver (T t) Point

/-- Compatibility of the three common-space pullbacks on the triple overlap. -/
@[blueprint "eg_triple_chow_pullbacks"]
theorem egTripleChowPullbacks (t : ℕ)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (Tgrp t)) X.val)
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (v : ℤ) :
    let X₀ := StackOver.ofSlice X.val X.property.1 X.property.2
    let q := stackActionQuotientForget (Tgrp t) X A
    let d : ℤ := sSup {m : ℤ | ∃ x : GeometricPoint X₀.X, HasDimensionAt X₀ x m}
    ∀ h : EdidinGrahamChowComparisons q v d,
      Nonempty (GeometricPoint X₀.X) →
        let I := EdidinGrahamStablePair (K := K) t v d
        let A_fam : I → Type (u + 1) := fun a =>
          rationalChowGroup (a.mixed q).X (v + a.pair.dimension - t)
        let B_fam : I → I → Type (u + 1) := fun a b =>
          rationalChowGroup (a.common b q).X (v + a.pair.dimension - t + b.pair.dimension)
        let f : ∀ a b, A_fam a → B_fam a b := fun a b => h.fstPullback a b
        let g : ∀ a b, A_fam b → B_fam a b := fun a b => h.sndPullback a b
        (∀ a b c : I,
          let abToQuotient : StackOver.Hom (a.common b q) (stackActionQuotient (Tgrp t) X A) :=
            CategoryStruct.comp (obj := Over (schemeStack S))
              (X := (a.common b q).toOver) (Y := (a.mixed q).toOver)
              (Z := (stackActionQuotient (Tgrp t) X A).toOver)
              (a.commonFst b q) (a.toQuotient q)
          let W := StackOver.twoFibreProduct abToQuotient (c.toQuotient q)
          let C := rationalChowGroup W.X
            (v + a.pair.dimension - t + b.pair.dimension + c.pair.dimension)
          ∃ (ab : B_fam a b →ₗ[ℚ] C) (ac : B_fam a c →ₗ[ℚ] C) (bc : B_fam b c →ₗ[ℚ] C),
            Function.Injective ac ∧
            (∀ x, ab (f a b x) = ac (f a c x)) ∧
            (∀ x, ab (g a b x) = bc (f b c x)) ∧
            (∀ x, ac (g a c x) = bc (g b c x))) := by
  intro X₀ q d h hXne I A_fam B_fam f g a b c abToQuotient W C
  -- Helper: reindexing laws for rational Chow groups
  have reindex_trans : ∀ {Z : StackInGroupoids.{u}} {m₁ m₂ m₃ : ℤ}
      (h₁₂ : m₁ = m₂) (h₂₃ : m₂ = m₃) (z : rationalChowGroup Z m₁),
      rationalChowReindex h₂₃ (rationalChowReindex h₁₂ z) =
        rationalChowReindex (h₁₂.trans h₂₃) z := by
    intro Z m₁ m₂ m₃ h₁₂ h₂₃ z
    subst h₁₂; subst h₂₃; rfl
  have reindex_flatPullback : ∀ {Z₁ Z₂ : StackOver S}
      (hZ₁ : IsSeparatedDMFiniteType Z₁) (hZ₂ : IsSeparatedDMFiniteType Z₂)
      (p : StackOver.Hom Z₁ Z₂) (hp : IsFlatMorphismDMStacks p.left)
      (r : ℕ) (hpd : IsPureRelativeDimensionDMStacks p.left r)
      {k₁ k₂ : ℤ} (hk : k₁ = k₂) (z : rationalChowGroup Z₂.X k₁),
      rationalChowFlatPullback hZ₁ hZ₂ p hp r hpd k₂ (rationalChowReindex hk z) =
        rationalChowReindex (by rw [hk])
          (rationalChowFlatPullback hZ₁ hZ₂ p hp r hpd k₁ z) := by
    intro Z₁ Z₂ hZ₁ hZ₂ p hp r hpd k₁ k₂ hk z
    subst hk; rfl
  -- Helper: transport IsSeparatedDMFiniteType along a fibrewise equivalence
  have dm_of_equiv : ∀ {Z₁ Z₂ : StackOver S} (e : StackOver.Hom Z₁ Z₂),
      e.left.IsFiberwiseEquiv → IsSeparatedDMFiniteType Z₂ → IsSeparatedDMFiniteType Z₁ := by
    intro Z₁ Z₂ e he hZ₂
    have hEqv := equivalence_invariance e he
    have hAlg₂ : IsAlgebraicStack Z₂.X := hZ₂.1.isAlgebraicStack
    have hDiag₂ := (dm_etale_atlas_criterion Z₂.X hAlg₂).mpr hZ₂.1
    have hDiag₁ := hEqv.2.1.mpr ⟨hAlg₂, hDiag₂⟩
    exact ⟨(dm_etale_atlas_criterion Z₁.X hDiag₁.1).mp hDiag₁.2,
      hEqv.2.2.1.mpr hZ₂.2.1, hEqv.1.mpr hZ₂.2.2⟩
  -- Helper: transparent lift into StackOver.twoFibreProduct (using twoFibreProductLift directly)
  let mkLift : ∀ {Z₀ X₁ Y₁ Z₁ : StackOver S}
      (p : StackOver.Hom X₁ Z₁) (r : StackOver.Hom Y₁ Z₁)
      (f₁ : StackOver.Hom Z₀ X₁) (g₁ : StackOver.Hom Z₀ Y₁)
      (θ : @Iso (Z₀.X.toSchPseudofunctor ⟶ Z₁.X.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory
          (F := Z₀.X.toSchPseudofunctor) (G := Z₁.X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp f₁.left p.left)
        (Pseudofunctor.StrongTrans.vcomp g₁.left r.left)),
      StackOver.Hom Z₀ (StackOver.twoFibreProduct p r) :=
    fun {_ X₁ _ _} p r f₁ g₁ θ =>
      StackOver.Hom.mk' (twoFibreProductLift.{u, u + 1} p.left r.left f₁.left g₁.left θ) (by
        intro U x
        exact (hom_eq (yoneda.obj S) ((X₁.toBase.app ⟨op U⟩).toFunctor.map
          (((twoFibreProductLift_fstIso.{u, u + 1} p.left r.left f₁.left g₁.left
            θ).hom.as.app ⟨op U⟩).toNatTrans.app x))).trans (f₁.str_app U x))
  let mkBaseChange : ∀ {A B Z₁ Q : StackOver S}
      (qA : StackOver.Hom A Q) (qB : StackOver.Hom B Q) (qZ : StackOver.Hom Z₁ Q)
      (u : StackOver.Hom A B)
      (θ : @Iso (A.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory
          (F := A.X.toSchPseudofunctor) (G := Q.X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp u.left qB.left) qA.left),
      StackOver.Hom (StackOver.twoFibreProduct qA qZ) (StackOver.twoFibreProduct qB qZ) :=
    fun {A B Z₁ Q} qA qB qZ u θ =>
      let pA : (StackOver.twoFibreProduct qA qZ).X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor :=
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qA.left qZ.left
      mkLift qB qZ
        (StackOver.Hom.mk' (pA ≫ u.left)
          (fun U x => u.str_app U ((pA.app ⟨op U⟩).toFunctor.obj x)))
        (StackOver.twoFibreProductSnd qA qZ)
        ((α_ pA u.left qB.left) ≪≫ (Bicategory.whiskerLeftIso pA θ) ≪≫
          twoFibreProductComm.{u, u + 1} qA.left qZ.left)
  let mkBaseChangeCells : ∀ {A B Z₁ Q : StackOver S}
      (qA : StackOver.Hom A Q) (qB : StackOver.Hom B Q) (qZ : StackOver.Hom Z₁ Q)
      (u : StackOver.Hom A B)
      (θ : @Iso (A.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory
          (F := A.X.toSchPseudofunctor) (G := Q.X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp u.left qB.left) qA.left),
      let L := (mkBaseChange qA qB qZ u θ).left
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qA.left qZ.left ≫ u.left :
          (StackOver.twoFibreProduct qA qZ).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
        L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qB.left qZ.left) ×
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qA.left qZ.left ≅
        L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qB.left qZ.left) :=
    fun {A B Z₁ Q} qA qB qZ u θ =>
      let pA : (StackOver.twoFibreProduct qA qZ).X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor :=
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qA.left qZ.left
      let θ' := (α_ pA u.left qB.left) ≪≫ (Bicategory.whiskerLeftIso pA θ) ≪≫
        twoFibreProductComm.{u, u + 1} qA.left qZ.left
      ((twoFibreProductLift_fstIso.{u, u + 1} qB.left qZ.left (pA ≫ u.left)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qA.left qZ.left) θ').symm,
       (twoFibreProductLift_sndIso.{u, u + 1} qB.left qZ.left (pA ≫ u.left)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qA.left qZ.left) θ').symm)
  -- Helper: pasting equivalence for mkBaseChange
  have pasting_equiv : ∀ {A B Z₁ Q : StackOver S}
      (qA : StackOver.Hom A Q) (qB : StackOver.Hom B Q) (qZ : StackOver.Hom Z₁ Q)
      (u : StackOver.Hom A B)
      (θ : @Iso (A.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory
          (F := A.X.toSchPseudofunctor) (G := Q.X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp u.left qB.left) qA.left),
      let P_AZ := StackOver.twoFibreProduct qA qZ
      let P_BZ := StackOver.twoFibreProduct qB qZ
      let pA := StackOver.twoFibreProductFst qA qZ
      let pBZ := mkBaseChange qA qB qZ u θ
      let P_left := StackOver.twoFibreProduct u (StackOver.twoFibreProductFst qB qZ)
      let P_right := StackOver.twoFibreProduct (StackOver.twoFibreProductFst qB qZ) u
      (∃ eL : StackOver.Hom P_AZ P_left,
        eL.left.IsFiberwiseEquiv ∧
        Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P_AZ.X.toSchPseudofunctor) (G := A.X.toSchPseudofunctor))
          (eL.left.vcomp (StackOver.twoFibreProductFst u (StackOver.twoFibreProductFst qB qZ)).left)
          pA.left)) ∧
      (∃ eR : StackOver.Hom P_AZ P_right,
        eR.left.IsFiberwiseEquiv ∧
        Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P_AZ.X.toSchPseudofunctor) (G := P_BZ.X.toSchPseudofunctor))
          (eR.left.vcomp (StackOver.twoFibreProductFst (StackOver.twoFibreProductFst qB qZ) u).left)
          pBZ.left)) := by
    intro A B Z₁ Q qA qB qZ u θ P_AZ P_BZ pA pBZ P_left P_right
    let cells := mkBaseChangeCells qA qB qZ u θ
    let liftL := mkLift u (StackOver.twoFibreProductFst qB qZ) pA pBZ cells.1
    let liftR := mkLift (StackOver.twoFibreProductFst qB qZ) u pBZ pA cells.1.symm
    have hL_equiv : liftL.left.IsFiberwiseEquiv := by
      rw [TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro U
      let bU : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op U⟩
      let qAF := (qA.left.app bU).toFunctor
      let qBF := (qB.left.app bU).toFunctor
      let qZF := (qZ.left.app bU).toFunctor
      let uF := (u.left.app bU).toFunctor
      let fwd := (liftL.left.app bU).toFunctor
      let θIso : ∀ xA, qBF.obj (uF.obj xA) ≅ qAF.obj xA := fun xA =>
        { hom := (θ.hom.as.app bU).toNatTrans.app xA
          inv := (θ.inv.as.app bU).toNatTrans.app xA
          hom_inv_id := congrArg (fun τ => (τ.as.app bU).toNatTrans.app xA) θ.hom_inv_id
          inv_hom_id := congrArg (fun τ => (τ.as.app bU).toNatTrans.app xA) θ.inv_hom_id }
      have hθ_inv_nat : ∀ {xA₁ xA₂} (α : xA₁ ⟶ xA₂),
          qAF.map α ≫ (θIso xA₂).inv = (θIso xA₁).inv ≫ qBF.map (uF.map α) := fun α =>
        (θ.inv.as.app bU).toNatTrans.naturality α
      let invF : Limits.CategoricalPullback uF
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qB.left qZ.left |>.app bU).toFunctor ⥤
          Limits.CategoricalPullback qAF qZF :=
        { obj := fun y =>
            { fst := y.fst
              snd := y.snd.snd
              iso := (θIso y.fst).symm ≪≫ qBF.mapIso y.iso ≪≫ y.snd.iso }
          map := fun {y₁ y₂} φ =>
            { fst := φ.fst
              snd := φ.snd.snd
              w := by
                change qAF.map φ.fst ≫ ((θIso y₂.fst).inv ≫ qBF.map y₂.iso.hom ≫ y₂.snd.iso.hom) =
                  ((θIso y₁.fst).inv ≫ qBF.map y₁.iso.hom ≫ y₁.snd.iso.hom) ≫ qZF.map φ.snd.snd
                rw [← Category.assoc, hθ_inv_nat φ.fst, Category.assoc, Category.assoc]
                congr 1
                calc qBF.map (uF.map φ.fst) ≫ (qBF.map y₂.iso.hom ≫ y₂.snd.iso.hom)
                    = (qBF.map (uF.map φ.fst) ≫ qBF.map y₂.iso.hom) ≫ y₂.snd.iso.hom :=
                        (Category.assoc _ _ _).symm
                  _ = qBF.map (uF.map φ.fst ≫ y₂.iso.hom) ≫ y₂.snd.iso.hom := by
                        erw [← CategoryTheory.Functor.map_comp]
                  _ = qBF.map (y₁.iso.hom ≫ φ.snd.fst) ≫ y₂.snd.iso.hom := by
                        erw [φ.w]; rfl
                  _ = qBF.map y₁.iso.hom ≫ (qBF.map φ.snd.fst ≫ y₂.snd.iso.hom) := by
                        erw [CategoryTheory.Functor.map_comp, Category.assoc]
                  _ = qBF.map y₁.iso.hom ≫ (y₁.snd.iso.hom ≫ qZF.map φ.snd.snd) := by
                        erw [φ.snd.w]; rfl
                  _ = (qBF.map y₁.iso.hom ≫ y₁.snd.iso.hom) ≫ qZF.map φ.snd.snd :=
                        (Category.assoc _ _ _).symm }
          map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
          map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
      have hcells1_hom : ∀ x, (cells.1.hom.as.app bU).toNatTrans.app x = 𝟙 (uF.obj x.fst) := by
        intro x
        have hhom := twoFibreProductLift_fstIso_hom_app.{u, u + 1} qB.left qZ.left
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qA.left qZ.left ≫ u.left)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qA.left qZ.left)
          ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qA.left qZ.left) u.left qB.left) ≪≫
            (Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qA.left qZ.left) θ) ≪≫
            twoFibreProductComm.{u, u + 1} qA.left qZ.left) bU x
        have hcomp := congrArg (fun τ => (τ.as.app bU).toNatTrans.app x) cells.1.inv_hom_id
        change ((twoFibreProductLift_fstIso.{u, u + 1} qB.left qZ.left _ _ _).hom.as.app bU).toNatTrans.app x ≫
          (cells.1.hom.as.app bU).toNatTrans.app x = 𝟙 _ at hcomp
        erw [hhom, Category.id_comp] at hcomp
        exact hcomp
      have hf_iso_hom : ∀ x, (fwd.obj x).iso.hom = 𝟙 (uF.obj x.fst) := fun x => hcells1_hom x
      have hpBZ_iso_hom : ∀ x, ((pBZ.left.app bU).toFunctor.obj x).iso.hom =
          (θIso x.fst).hom ≫ x.iso.hom := fun x => by
        change (𝟙 _ ≫ (θIso x.fst).hom ≫ x.iso.hom) = _
        simp only [Category.id_comp]
      refine Functor.IsEquivalence.mk' invF
        (NatIso.ofComponents (fun x =>
          Limits.CategoricalPullback.mkIso (Iso.refl x.fst) (Iso.refl x.snd) (by
            change qAF.map (𝟙 x.fst) ≫
                ((θIso x.fst).inv ≫ qBF.map (fwd.obj x).iso.hom ≫
                  ((pBZ.left.app bU).toFunctor.obj x).iso.hom) =
              x.iso.hom ≫ qZF.map (𝟙 x.snd)
            rw [hf_iso_hom x, hpBZ_iso_hom x]
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              CategoryTheory.Functor.map_id,
              Category.id_comp, Category.id_comp, Category.comp_id, Iso.inv_hom_id_assoc]))
          (fun {x₁ x₂} φ =>
            Limits.CategoricalPullback.hom_ext
              (by change φ.fst ≫ 𝟙 _ = 𝟙 _ ≫ φ.fst; simp only [Category.comp_id, Category.id_comp])
              (by change φ.snd ≫ 𝟙 _ = 𝟙 _ ≫ φ.snd; simp only [Category.comp_id, Category.id_comp])))
        (NatIso.ofComponents (fun y =>
          Limits.CategoricalPullback.mkIso (Iso.refl y.fst)
            (Limits.CategoricalPullback.mkIso y.iso (Iso.refl y.snd.snd) (by
              change qBF.map y.iso.hom ≫ y.snd.iso.hom =
                ((pBZ.left.app bU).toFunctor.obj (invF.obj y)).iso.hom ≫ qZF.map (𝟙 y.snd.snd)
              rw [hpBZ_iso_hom (invF.obj y)]
              change qBF.map y.iso.hom ≫ y.snd.iso.hom =
                ((θIso y.fst).hom ≫ ((θIso y.fst).inv ≫ qBF.map y.iso.hom ≫ y.snd.iso.hom)) ≫
                  qZF.map (𝟙 y.snd.snd)
              erw [CategoryTheory.Functor.map_id, Category.comp_id, Iso.hom_inv_id_assoc]))
            (by
              change uF.map (𝟙 y.fst) ≫ y.iso.hom = (fwd.obj (invF.obj y)).iso.hom ≫ y.iso.hom
              rw [hf_iso_hom (invF.obj y)]
              erw [CategoryTheory.Functor.map_id]; rfl))
          (fun {y₁ y₂} φ =>
            Limits.CategoricalPullback.hom_ext
              (by change φ.fst ≫ 𝟙 _ = 𝟙 _ ≫ φ.fst; simp only [Category.comp_id, Category.id_comp])
              (Limits.CategoricalPullback.hom_ext
                (by change uF.map φ.fst ≫ y₂.iso.hom = y₁.iso.hom ≫ φ.snd.fst; exact φ.w)
                (by change φ.snd.snd ≫ 𝟙 _ = 𝟙 _ ≫ φ.snd.snd
                    simp only [Category.comp_id, Category.id_comp]))))
    have hR_equiv : liftR.left.IsFiberwiseEquiv := by
      rw [TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro U
      let bU : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op U⟩
      have hL_U : ((liftL.left.app bU).toFunctor).IsEquivalence :=
        (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hL_equiv U
      let F₁ := (u.left.app bU).toFunctor
      let F₂ := ((StackOver.twoFibreProductFst qB qZ).left.app bU).toFunctor
      let swapF : Limits.CategoricalPullback F₁ F₂ ⥤ Limits.CategoricalPullback F₂ F₁ :=
        { obj := fun y => ⟨y.snd, y.fst, y.iso.symm⟩
          map := fun {y₁ y₂} φ => ⟨φ.snd, φ.fst, by
            change F₂.map φ.snd ≫ y₂.iso.inv = y₁.iso.inv ≫ F₁.map φ.fst
            calc F₂.map φ.snd ≫ y₂.iso.inv
                = (y₁.iso.inv ≫ y₁.iso.hom) ≫ (F₂.map φ.snd ≫ y₂.iso.inv) := by
                    rw [Iso.inv_hom_id, Category.id_comp]
              _ = y₁.iso.inv ≫ ((y₁.iso.hom ≫ F₂.map φ.snd) ≫ y₂.iso.inv) := by
                    simp only [Category.assoc]
              _ = y₁.iso.inv ≫ ((F₁.map φ.fst ≫ y₂.iso.hom) ≫ y₂.iso.inv) := by
                    rw [← φ.w]
              _ = y₁.iso.inv ≫ F₁.map φ.fst := by
                    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
          map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
          map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
      let swapInv : Limits.CategoricalPullback F₂ F₁ ⥤ Limits.CategoricalPullback F₁ F₂ :=
        { obj := fun y => ⟨y.snd, y.fst, y.iso.symm⟩
          map := fun {y₁ y₂} φ => ⟨φ.snd, φ.fst, by
            change F₁.map φ.snd ≫ y₂.iso.inv = y₁.iso.inv ≫ F₂.map φ.fst
            calc F₁.map φ.snd ≫ y₂.iso.inv
                = (y₁.iso.inv ≫ y₁.iso.hom) ≫ (F₁.map φ.snd ≫ y₂.iso.inv) := by
                    rw [Iso.inv_hom_id, Category.id_comp]
              _ = y₁.iso.inv ≫ ((y₁.iso.hom ≫ F₁.map φ.snd) ≫ y₂.iso.inv) := by
                    simp only [Category.assoc]
              _ = y₁.iso.inv ≫ ((F₂.map φ.fst ≫ y₂.iso.hom) ≫ y₂.iso.inv) := by
                    rw [← φ.w]
              _ = y₁.iso.inv ≫ F₂.map φ.fst := by
                    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
          map_id := fun _ => Limits.CategoricalPullback.hom_ext rfl rfl
          map_comp := fun _ _ => Limits.CategoricalPullback.hom_ext rfl rfl }
      have hSwap : swapF.IsEquivalence := Functor.IsEquivalence.mk' swapInv
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun φ =>
          Limits.CategoricalPullback.hom_ext
            (by change φ.fst ≫ 𝟙 _ = 𝟙 _ ≫ φ.fst; simp only [Category.comp_id, Category.id_comp])
            (by change φ.snd ≫ 𝟙 _ = 𝟙 _ ≫ φ.snd; simp only [Category.comp_id, Category.id_comp])))
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun φ =>
          Limits.CategoricalPullback.hom_ext
            (by change φ.fst ≫ 𝟙 _ = 𝟙 _ ≫ φ.fst; simp only [Category.comp_id, Category.id_comp])
            (by change φ.snd ≫ 𝟙 _ = 𝟙 _ ≫ φ.snd; simp only [Category.comp_id, Category.id_comp])))
      have hComp : ((liftL.left.app bU).toFunctor ⋙ swapF).IsEquivalence :=
        @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hL_U hSwap
      have hNatIso : (liftL.left.app bU).toFunctor ⋙ swapF ≅
          (liftR.left.app bU).toFunctor :=
        NatIso.ofComponents (fun x =>
          Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            change F₂.map (𝟙 _) ≫ ((liftR.left.app bU).toFunctor.obj x).iso.hom =
              ((liftL.left.app bU).toFunctor.obj x).iso.inv ≫ F₁.map (𝟙 _)
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]
            rfl))
          (fun φ => Limits.CategoricalPullback.hom_ext
            (by change ((liftL.left.app bU).toFunctor.map φ).snd ≫ 𝟙 _ =
                  𝟙 _ ≫ ((liftR.left.app bU).toFunctor.map φ).fst
                simp only [Category.comp_id, Category.id_comp]; rfl)
            (by change ((liftL.left.app bU).toFunctor.map φ).fst ≫ 𝟙 _ =
                  𝟙 _ ≫ ((liftR.left.app bU).toFunctor.map φ).snd
                simp only [Category.comp_id, Category.id_comp]; rfl))
      exact @Functor.isEquivalence_of_iso _ _ _ _ _ _ hNatIso hComp
    exact ⟨⟨liftL, hL_equiv, ⟨twoFibreProductLift_fstIso.{u, u + 1} u.left
        (StackOver.twoFibreProductFst qB qZ).left pA.left pBZ.left cells.1⟩⟩,
      ⟨liftR, hR_equiv, ⟨twoFibreProductLift_fstIso.{u, u + 1}
        (StackOver.twoFibreProductFst qB qZ).left u.left pBZ.left pA.left cells.1.symm⟩⟩⟩
  -- Define the three projections from W
  let Q := stackActionQuotient (Tgrp t) X A
  let π_ab : StackOver.Hom W (a.common b q) :=
    StackOver.twoFibreProductFst abToQuotient (c.toQuotient q)
  let θ_ac : @Iso ((a.common b q).X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (a.common b q).X.toSchPseudofunctor) (G := Q.X.toSchPseudofunctor))
      ((a.commonFst b q).left.vcomp (a.toQuotient q).left) abToQuotient.left :=
    @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
      (F := (a.common b q).X.toSchPseudofunctor) (G := Q.X.toSchPseudofunctor)) abToQuotient.left
  let π_ac : StackOver.Hom W (a.common c q) :=
    mkBaseChange abToQuotient (a.toQuotient q) (c.toQuotient q)
      (a.commonFst b q) θ_ac
  let cells_ac := mkBaseChangeCells abToQuotient (a.toQuotient q)
    (c.toQuotient q) (a.commonFst b q) θ_ac
  let θ_bc : @Iso ((a.common b q).X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory
        (F := (a.common b q).X.toSchPseudofunctor) (G := Q.X.toSchPseudofunctor))
      ((a.commonSnd b q).left.vcomp (b.toQuotient q).left) abToQuotient.left :=
    (twoFibreProductComm.{u, u + 1} (a.toQuotient q).left (b.toQuotient q).left).symm
  let π_bc : StackOver.Hom W (b.common c q) :=
    mkBaseChange abToQuotient (b.toQuotient q) (c.toQuotient q)
      (a.commonSnd b q) θ_bc
  let cells_bc := mkBaseChangeCells abToQuotient (b.toQuotient q)
    (c.toQuotient q) (a.commonSnd b q) θ_bc
  -- Pasting equivalences for (ab, ac) and (ab, bc)
  obtain ⟨⟨e_ab, he_ab, ⟨hcell_ab⟩⟩, ⟨e_ac, he_ac, ⟨hcell_ac⟩⟩⟩ :=
    pasting_equiv abToQuotient (a.toQuotient q) (c.toQuotient q) (a.commonFst b q) θ_ac
  obtain ⟨_, ⟨e_bc, he_bc, ⟨hcell_bc⟩⟩⟩ :=
    pasting_equiv abToQuotient (b.toQuotient q) (c.toQuotient q) (a.commonSnd b q) θ_bc
  -- DM + separated + finite type for P_ab, P_ac, P_bc and W
  have hP_ab : IsSeparatedDMFiniteType
      (StackOver.twoFibreProduct (a.commonFst b q) (a.commonFst c q)) :=
    twoFibreProduct_isSeparatedDMFiniteType_of_isTwoCartesian
      (h.mixedDM a) (h.comparisonDM a c) (h.comparisonDM a b)
      (a.commonFst c q) (a.commonFst b q)
  have hP_ac : IsSeparatedDMFiniteType
      (StackOver.twoFibreProduct (a.commonFst c q) (a.commonFst b q)) :=
    twoFibreProduct_isSeparatedDMFiniteType_of_isTwoCartesian
      (h.mixedDM a) (h.comparisonDM a b) (h.comparisonDM a c)
      (a.commonFst b q) (a.commonFst c q)
  have hP_bc : IsSeparatedDMFiniteType
      (StackOver.twoFibreProduct (b.commonFst c q) (a.commonSnd b q)) :=
    twoFibreProduct_isSeparatedDMFiniteType_of_isTwoCartesian
      (h.mixedDM b) (h.comparisonDM a b) (h.comparisonDM b c)
      (a.commonSnd b q) (b.commonFst c q)
  have hW : IsSeparatedDMFiniteType W := dm_of_equiv e_ab he_ab hP_ab
  -- Flatness and pure relative dimension for π_ab, π_ac, π_bc
  have flat_dim_via_equiv : ∀ {Y P : StackOver S} (hY : IsSeparatedDMFiniteType Y)
      (hP : IsSeparatedDMFiniteType P) (e : StackOver.Hom W P) (he : e.left.IsFiberwiseEquiv)
      (p : StackOver.Hom P Y) (r : ℕ)
      (hp : IsFlatMorphismDMStacks p.left ∧ IsPureRelativeDimensionDMStacks p.left r)
      (π : StackOver.Hom W Y)
      (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := W.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
        (e.left.vcomp p.left) π.left),
      IsFlatMorphismDMStacks π.left ∧ IsPureRelativeDimensionDMStacks π.left r := by
    intro Y P hY hP e he p r hp π cell
    have heProps := equiv_isProper_flat_pureDimensionZero hW hP e he
    have hcomp := flat_and_pure_rel_dim_comp hW hP hY e p heProps.2.1 hp.1 0 r heProps.2.2 hp.2
    have hcomp2 : IsPureRelativeDimensionDMStacks (e.left.vcomp p.left) r :=
      Nat.add_zero r ▸ hcomp.2
    exact ⟨dmStacks_iso_transfer_flat cell hcomp.1,
      dmStacks_iso_transfer_pure cell hcomp2⟩
  have hπ_ab := flat_dim_via_equiv (h.comparisonDM a b) hP_ab e_ab he_ab
    (StackOver.twoFibreProductFst (a.commonFst b q) (a.commonFst c q)) c.pair.dimension
    (twoFibreProductFst_flat_pureDimension_of_isTwoCartesian
      (h.mixedDM a) (h.comparisonDM a c) (h.comparisonDM a b)
      (a.commonFst c q) (a.commonFst b q) (h.fstFlat a c) c.pair.dimension (h.fstDim a c))
    π_ab hcell_ab
  have hπ_ac := flat_dim_via_equiv (h.comparisonDM a c) hP_ac e_ac he_ac
    (StackOver.twoFibreProductFst (a.commonFst c q) (a.commonFst b q)) b.pair.dimension
    (twoFibreProductFst_flat_pureDimension_of_isTwoCartesian
      (h.mixedDM a) (h.comparisonDM a b) (h.comparisonDM a c)
      (a.commonFst b q) (a.commonFst c q) (h.fstFlat a b) b.pair.dimension (h.fstDim a b))
    π_ac hcell_ac
  have hπ_bc := flat_dim_via_equiv (h.comparisonDM b c) hP_bc e_bc he_bc
    (StackOver.twoFibreProductFst (b.commonFst c q) (a.commonSnd b q)) a.pair.dimension
    (twoFibreProductFst_flat_pureDimension_of_isTwoCartesian
      (h.mixedDM b) (h.comparisonDM a b) (h.comparisonDM b c)
      (a.commonSnd b q) (b.commonFst c q) (h.sndFlat a b) a.pair.dimension (h.sndDim a b))
    π_bc hcell_bc
  -- Define the three rational Chow pullback linear maps
  let ab : B_fam a b →ₗ[ℚ] C :=
    rationalChowFlatPullback hW (h.comparisonDM a b) π_ab hπ_ab.1 c.pair.dimension hπ_ab.2 _
  let ac : B_fam a c →ₗ[ℚ] C :=
    (rationalChowReindex (by omega)).comp
      (rationalChowFlatPullback hW (h.comparisonDM a c) π_ac hπ_ac.1 b.pair.dimension hπ_ac.2 _)
  let bc : B_fam b c →ₗ[ℚ] C :=
    (rationalChowReindex (by omega)).comp
      (rationalChowFlatPullback hW (h.comparisonDM b c) π_bc hπ_bc.1 a.pair.dimension hπ_bc.2 _)
  -- Helper: triangle compatibility from a 2-iso between composites
  have tri_eq : ∀ {Y₁ Y₂ Z : StackOver S}
      (hY₁ : IsSeparatedDMFiniteType Y₁) (hY₂ : IsSeparatedDMFiniteType Y₂)
      (hZ : IsSeparatedDMFiniteType Z)
      (p₁ : StackOver.Hom W Y₁) (q₁ : StackOver.Hom Y₁ Z)
      (p₂ : StackOver.Hom W Y₂) (q₂ : StackOver.Hom Y₂ Z)
      (hp₁ : IsFlatMorphismDMStacks p₁.left) (hq₁ : IsFlatMorphismDMStacks q₁.left)
      (hp₂ : IsFlatMorphismDMStacks p₂.left) (hq₂ : IsFlatMorphismDMStacks q₂.left)
      (r₁ s₁ r₂ s₂ : ℕ) (hrs : s₁ + r₁ = s₂ + r₂)
      (hdp₁ : IsPureRelativeDimensionDMStacks p₁.left r₁)
      (hdq₁ : IsPureRelativeDimensionDMStacks q₁.left s₁)
      (hdp₂ : IsPureRelativeDimensionDMStacks p₂.left r₂)
      (hdq₂ : IsPureRelativeDimensionDMStacks q₂.left s₂)
      (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := W.X.toSchPseudofunctor) (G := Z.X.toSchPseudofunctor))
        (p₁.left.vcomp q₁.left) (p₂.left.vcomp q₂.left))
      (k m : ℤ) (hm₁ : k + s₁ + r₁ = m) (hm₂ : k + s₂ + r₂ = m)
      (z : rationalChowGroup Z.X k),
      rationalChowReindex hm₁
        (rationalChowFlatPullback hW hY₁ p₁ hp₁ r₁ hdp₁ (k + s₁)
          (rationalChowFlatPullback hY₁ hZ q₁ hq₁ s₁ hdq₁ k z)) =
      rationalChowReindex hm₂
        (rationalChowFlatPullback hW hY₂ p₂ hp₂ r₂ hdp₂ (k + s₂)
          (rationalChowFlatPullback hY₂ hZ q₂ hq₂ s₂ hdq₂ k z)) := by
    intro Y₁ Y₂ Z hY₁ hY₂ hZ p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ r₁ s₁ r₂ s₂ hrs
      hdp₁ hdq₁ hdp₂ hdq₂ cell k m hm₁ hm₂ z
    obtain ⟨hfg₁, hfgd₁, hcomp₁⟩ :=
      rationalChowFlatPullback_comp hW hY₁ hZ p₁ q₁ hp₁ hq₁ r₁ s₁ hdp₁ hdq₁ k
    obtain ⟨hfg₂, hfgd₂, hcomp₂⟩ :=
      rationalChowFlatPullback_comp hW hY₂ hZ p₂ q₂ hp₂ hq₂ r₂ s₂ hdp₂ hdq₂ k
    rw [← hcomp₁ z, ← hcomp₂ z, reindex_trans, reindex_trans]
    have hiso := dmFlatPullbackIsoInvariance hW hZ
      (Over.homMk (p₁.left ≫ q₁.left) (by rw [Category.assoc, Over.w q₁, Over.w p₁]))
      (Over.homMk (p₂.left ≫ q₂.left) (by rw [Category.assoc, Over.w q₂, Over.w p₂]))
      cell hfg₁ hfg₂ (s₁ + r₁) hfgd₁ (hrs ▸ hfgd₂) k
    have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂)
        (hd₁ : IsPureRelativeDimensionDMStacks (p₂.left ≫ q₂.left) n₁)
        (hd₂ : IsPureRelativeDimensionDMStacks (p₂.left ≫ q₂.left) n₂)
        (heq₁ : k + (n₁ : ℤ) = m) (heq₂ : k + (n₂ : ℤ) = m),
        rationalChowReindex heq₁
          (rationalChowFlatPullback hW hZ
            (Over.homMk (p₂.left ≫ q₂.left) (by rw [Category.assoc, Over.w q₂, Over.w p₂]))
            hfg₂ n₁ hd₁ k z) =
        rationalChowReindex heq₂
          (rationalChowFlatPullback hW hZ
            (Over.homMk (p₂.left ≫ q₂.left) (by rw [Category.assoc, Over.w q₂, Over.w p₂]))
            hfg₂ n₂ hd₂ k z) := by
      intro n₁ n₂ hn hd₁ hd₂ heq₁ heq₂
      subst hn; rfl
    rw [hiso]
    exact hcast (s₁ + r₁) (s₂ + r₂) hrs (hrs ▸ hfgd₂) hfgd₂ _ _
  refine ⟨ab, ac, bc, ?_, ?_, ?_, ?_⟩
  · -- Injectivity of ac: π_ac factors through the open complement of Z_E in the
    -- rank-`b.pair.dimension` bundle V_E → a.common c q, and Z_E has no integral
    -- closed substacks of dimension `k + b.pair.dimension` in the stable range.
    have hinj_reindex : ∀ {m₁ m₂ : ℤ} (h₁₂ : m₁ = m₂),
        Function.Injective (rationalChowReindex h₁₂ :
          rationalChowGroup W.X m₁ →ₗ[ℚ] rationalChowGroup W.X m₂) := by
      intro m₁ m₂ h₁₂ x y hxy
      subst h₁₂
      exact hxy
    obtain ⟨M_ab⟩ := eg_mixed_quotient_scheme_model t v d a b
    obtain ⟨M_Y, bundle, Z_E, e, he, ⟨cell⟩, E_ab, Ω_ab, Z_ab, π_Eab, ι_Ω, hιΩ,
      ι_Z, hιZ, hπ_lft, hZ_range, ⟨e_closed, he_closed⟩,
      X_Vb, X_Ub, A_Vb, A_Ub, hAVb, hAUb, t_V0, t_U0, ht_V0, ht_U0, ht_U0_j0,
      ht_V0_Ba⟩ :=
      eg_bundle_open_complement_setup t X A v d a b c M_ab (h.comparisonDM a c) W π_ac
        e_ac he_ac hcell_ac
    haveI : IsOpenImmersion ι_Ω := hιΩ
    haveI : AlgebraicGeometry.IsClosedImmersion ι_Z := hιZ
    have noCycles := eg_zero_cycles_in_complement t X A hX v h hXne a b c M_Y bundle
      Z_E E_ab Ω_ab Z_ab π_Eab ι_Ω ι_Z hπ_lft hZ_range e_closed he_closed
      X_Vb X_Ub A_Vb A_Ub hAVb hAUb t_V0 t_U0 ht_V0 ht_U0 ht_U0_j0 ht_V0_Ba
    have hinj := bundleOpenComplement_flatPullback_injective hW (h.comparisonDM a c)
      π_ac hπ_ac.1 b.pair.dimension hπ_ac.2
      (v + a.pair.dimension - t + c.pair.dimension)
      M_Y bundle Z_E noCycles e he cell
    intro x y hxy
    apply hinj
    apply hinj_reindex
    simpa [ac] using hxy
  · -- Triangle 1: ab (f a b x) = ac (f a c x)
    intro x
    have h1 := tri_eq (h.comparisonDM a b) (h.comparisonDM a c) (h.mixedDM a)
      π_ab (a.commonFst b q) π_ac (a.commonFst c q)
      hπ_ab.1 (h.fstFlat a b) hπ_ac.1 (h.fstFlat a c)
      c.pair.dimension b.pair.dimension b.pair.dimension c.pair.dimension (Nat.add_comm _ _)
      hπ_ab.2 (h.fstDim a b) hπ_ac.2 (h.fstDim a c)
      cells_ac.1 (v + a.pair.dimension - t)
      (v + a.pair.dimension - t + b.pair.dimension + c.pair.dimension)
      rfl (by omega) x
    simpa [ab, ac, f, EdidinGrahamChowComparisons.fstPullback, rationalChowReindex] using h1
  · -- Triangle 2: ab (g a b x) = bc (f b c x)
    intro x
    have h2 := tri_eq (h.comparisonDM a b) (h.comparisonDM b c) (h.mixedDM b)
      π_ab (a.commonSnd b q) π_bc (b.commonFst c q)
      hπ_ab.1 (h.sndFlat a b) hπ_bc.1 (h.fstFlat b c)
      c.pair.dimension a.pair.dimension a.pair.dimension c.pair.dimension (Nat.add_comm _ _)
      hπ_ab.2 (h.sndDim a b) hπ_bc.2 (h.fstDim b c)
      cells_bc.1 (v + b.pair.dimension - t)
      (v + a.pair.dimension - t + b.pair.dimension + c.pair.dimension)
      (by omega) (by omega) x
    change ab ((rationalChowReindex (by ring)) _) = bc _
    dsimp only [ab, bc]
    rw [reindex_flatPullback, LinearMap.comp_apply]
    exact h2
  · -- Triangle 3: ac (g a c x) = bc (g b c x)
    intro x
    have h3 := tri_eq (h.comparisonDM a c) (h.comparisonDM b c) (h.mixedDM c)
      π_ac (a.commonSnd c q) π_bc (b.commonSnd c q)
      hπ_ac.1 (h.sndFlat a c) hπ_bc.1 (h.sndFlat b c)
      b.pair.dimension a.pair.dimension a.pair.dimension b.pair.dimension (Nat.add_comm _ _)
      hπ_ac.2 (h.sndDim a c) hπ_bc.2 (h.sndDim b c)
      (cells_ac.2.symm ≪≫ cells_bc.2) (v + c.pair.dimension - t)
      (v + a.pair.dimension - t + b.pair.dimension + c.pair.dimension)
      (by omega) (by omega) x
    change ac ((rationalChowReindex (by ring)) _) = bc ((rationalChowReindex (by ring)) _)
    dsimp only [ac, bc]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, reindex_flatPullback, reindex_flatPullback,
      reindex_trans, reindex_trans]
    exact h3

end HodgeAtoms.Stack
