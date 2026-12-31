module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.chowDimension
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_fields
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_linearized
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_torsor
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_linearized_vector_bundle
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_vector_bundle
import HodgeAtoms.Nodes.«def».stack_layer.stack_module_of_fppf_local
import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.two_fibre_product_replace_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_descent
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.quotient_bundle
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.bundle_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.cartesian_open
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.open_complement
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.complement_dimension
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_precomp_equiv
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.classifying_change
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import StacksFrontier.Topology.Dimension.Krull

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 S))

/-- Pasting a cell along an open-complement inclusion and a projection, over free morphisms. -/
private def torsorOpenBundle_cell_paste {W Xs Ys Zs : SchPseudofunctor.{u}}
    {e : W ⟶ Xs} {incl : Xs ⟶ Ys} {π : Ys ⟶ Zs} {jB : W ⟶ Ys} {tq : W ⟶ Zs}
    (cellZ : e ≫ incl ≅ jB) (hcellB : jB ≫ π ≅ tq) :
    e ≫ (incl ≫ π) ≅ tq :=
  (α_ e incl π).symm ≪≫ Bicategory.whiskerRightIso cellZ π ≪≫ hcellB

/-- The scheme-stack map induced by a scheme morphism sends a point to its composite. -/
private lemma schemeStackMap_obj_mk {X Y : Scheme.{u}} (φ : X ⟶ Y) {Tm : Scheme.{u}}
    (p : Tm ⟶ X) :
    ((HodgeAtoms.schemeStackMap φ).app ⟨op Tm⟩).toFunctor.obj
      (show (schemeStack X).toSchPseudofunctor.obj ⟨op Tm⟩ from ⟨⟨p⟩⟩) =
    (show (schemeStack Y).toSchPseudofunctor.obj ⟨op Tm⟩ from ⟨⟨p ≫ φ⟩⟩) := by
  have h := HodgeAtoms.Stack.schemeStackMap_app_obj_point (φ := φ) (b := op Tm) (ψ := p)
  dsimp only [Pseudofunctor.ofPresheaf.objEquiv] at h
  exact h

/-- Transporting a compatibility cell along an inverse fibrewise equivalence. -/
private def torsorOpenBundle_inv_cell {A B C : SchPseudofunctor.{u}}
    (e : A ⟶ B) (eInv : B ⟶ A) (fstA : A ⟶ C) (fstB : B ⟶ C)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := A) (G := C))
      (e ≫ fstB) fstA)
    (ie : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := B) (G := B))
      (eInv ≫ e) (Pseudofunctor.StrongTrans.id B)) :
    @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := B) (G := C))
      (eInv ≫ fstA) fstB :=
  Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) eInv cell.symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) eInv e fstB).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ie fstB ≪≫
    Bicategory.leftUnitor (B := SchPseudofunctor.{u}) fstB

/-- Over free stacks, compare the 2-fibre product over `Q` after pushing both factors along a
fibrewise equivalence `ft : Q → QBT` with the 2-fibre product over `QBT`. -/
private theorem torsorOpenBundle_e2 {SS : Scheme.{u}}
    {B Q QBT V U0 : StackOver SS}
    (qB : StackOver.Hom B QBT) (p : StackOver.Hom V Q)
    (ft : StackOver.Hom Q QBT) (inv : StackOver.Hom QBT Q)
    (hft : ft.left.IsFiberwiseEquiv)
    (c1 : @Iso (QBT.X.toSchPseudofunctor ⟶ QBT.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (inv.left.vcomp ft.left)
      (Pseudofunctor.StrongTrans.id QBT.X.toSchPseudofunctor))
    (ψ : StackOver.Hom B Q)
    (hψ : ψ = @CategoryStruct.comp (Over (schemeStack SS)) _
      B.toOver QBT.toOver Q.toOver qB inv)
    (j : StackOver.Hom U0 V) :
    let jQ : StackOver.Hom U0 Q :=
      @CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p
    let cQ : StackOver.Hom U0 QBT :=
      @CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver Q.toOver QBT.toOver jQ ft
    ∃ e2 : StackOver.Hom (StackOver.twoFibreProduct ψ jQ)
        (StackOver.twoFibreProduct qB cQ),
      e2.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct ψ jQ).X.toSchPseudofunctor)
        (G := B.X.toSchPseudofunctor))
        (e2.left.vcomp (StackOver.twoFibreProductFst qB cQ).left)
        (StackOver.twoFibreProductFst ψ jQ).left) := by
  classical
  subst ψ
  let jQ : StackOver.Hom U0 Q :=
    @CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p
  let cQ : StackOver.Hom U0 QBT :=
    @CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver Q.toOver QBT.toOver jQ ft
  have hidEquiv : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv
      (Pseudofunctor.StrongTrans.id B.X.toSchPseudofunctor) := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro Tm
    exact Functor.IsEquivalence.mk' (𝟭 _) (Iso.refl _) (Iso.refl _)
  let κ := torsorOpenBundle_kappa_cell (qB := qB.left) c1
  have hex := exists_equiv_of_isTwoCartesian_over
    (stackTwoFibreProductCartesianCell_isTwoCartesian qB.left cQ.left)
    (torsorOpenBundle_cartesian_transport ft hft
      (@CategoryStruct.comp (Over (schemeStack SS)) _
        B.toOver QBT.toOver Q.toOver qB inv) jQ)
    (Pseudofunctor.StrongTrans.id B.X.toSchPseudofunctor) hidEquiv κ.hom.as
    (fun U => ⟨κ.inv.as.app U,
      congrArg (fun x => x.as.app U) κ.hom_inv_id,
      congrArg (fun x => x.as.app U) κ.inv_hom_id⟩)
  let d2 := hex.choose
  have hd2eqv : d2.IsFiberwiseEquiv := hex.choose_spec.1
  let jmod2 := hex.choose_spec.2.choose
  have hjmod2 : ∀ U, IsIso (jmod2.app U) := hex.choose_spec.2.choose_spec
  let cell2 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.twoFibreProduct
        (@CategoryStruct.comp (Over (schemeStack SS)) _
          B.toOver QBT.toOver Q.toOver qB inv) jQ).X.toSchPseudofunctor)
      (G := B.X.toSchPseudofunctor))
      (d2.vcomp (StackOver.twoFibreProductFst qB cQ).left)
      (StackOver.twoFibreProductFst
        (@CategoryStruct.comp (Over (schemeStack SS)) _
          B.toOver QBT.toOver Q.toOver qB inv) jQ).left :=
    Pseudofunctor.StrongTrans.isoMk
        (fun a => @asIso _ _ _ _ (jmod2.app a) (hjmod2 a)) (fun g => jmod2.naturality g) ≪≫
      Pseudofunctor.StrongTrans.rightUnitor
        (Over.Hom.left (StackOver.twoFibreProductFst
          (@CategoryStruct.comp (Over (schemeStack SS)) _
            B.toOver QBT.toOver Q.toOver qB inv) jQ))
  let e2Over : StackOver.Hom (StackOver.twoFibreProduct
        (@CategoryStruct.comp (Over (schemeStack SS)) _
          B.toOver QBT.toOver Q.toOver qB inv) jQ)
      (StackOver.twoFibreProduct qB cQ) :=
    Over.homMk d2 (torsorOpenBundle_over_of_iso d2
      (StackOver.twoFibreProductFst qB cQ)
      (StackOver.twoFibreProductFst
        (@CategoryStruct.comp (Over (schemeStack SS)) _
          B.toOver QBT.toOver Q.toOver qB inv) jQ) cell2)
  refine ⟨e2Over, hd2eqv, ⟨?_⟩⟩
  exact cell2

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
/-- Over free stacks, build the open immersion from the mixed space `B ×_{BT} U0` into the
pulled-back bundle total space `VB`, together with its lift property. -/
private theorem torsorOpenBundle_open_immersion {SS : Scheme.{u}}
    {B Q QBT V U0 VB : StackOver SS}
    (qB : StackOver.Hom B QBT) (p : StackOver.Hom V Q)
    (ft : StackOver.Hom Q QBT) (inv : StackOver.Hom QBT Q)
    (hft : ft.left.IsFiberwiseEquiv)
    (c1 : @Iso (QBT.X.toSchPseudofunctor ⟶ QBT.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (inv.left.vcomp ft.left)
      (Pseudofunctor.StrongTrans.id QBT.X.toSchPseudofunctor))
    (ψ : StackOver.Hom B Q)
    (hψ : ψ = @CategoryStruct.comp (Over (schemeStack SS)) _
      B.toOver QBT.toOver Q.toOver qB inv)
    (πB : StackOver.Hom VB B) (φ : StackOver.Hom VB V)
    (θφ : @Iso (VB.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (φ.left.vcomp p.left) (πB.left.vcomp ψ.left))
    (hcartφ : ∀ Uu : Scheme.{u},
      ((twoFibreProductLift.{u, u + 1} p.left ψ.left φ.left πB.left θφ).app
        ⟨op Uu⟩).toFunctor.IsEquivalence)
    (j : StackOver.Hom U0 V)
    (hj : representableOpenImmersion V.X.toSchPseudofunctor
      U0.X.toSchPseudofunctor j.left)
    (c0 : StackOver.Hom U0 QBT)
    (hcellU : @Iso (U0.X.toSchPseudofunctor ⟶ QBT.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((j.left.vcomp p.left).vcomp ft.left) c0.left) :
    ∃ (jB : StackOver.Hom (StackOver.twoFibreProduct qB c0) VB),
      representableOpenImmersion VB.X.toSchPseudofunctor
        (StackOver.twoFibreProduct qB c0).X.toSchPseudofunctor jB.left ∧
      Nonempty (@Iso ((StackOver.twoFibreProduct qB c0).X.toSchPseudofunctor ⟶
          B.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (jB.left.vcomp πB.left) (StackOver.twoFibreProductFst qB c0).left) ∧
      (∀ (Tm : Scheme.{u})
        (v : VB.X.toSchPseudofunctor.obj ⟨op Tm⟩)
        (u : U0.X.toSchPseudofunctor.obj ⟨op Tm⟩),
        Nonempty ((φ.left.app ⟨op Tm⟩).toFunctor.obj v ≅
          (j.left.app ⟨op Tm⟩).toFunctor.obj u) →
        ∃ w : (StackOver.twoFibreProduct qB c0).X.toSchPseudofunctor.obj ⟨op Tm⟩,
          Nonempty ((jB.left.app ⟨op Tm⟩).toFunctor.obj w ≅ v)) := by
  classical
  have hvφ : φ.left.vcomp V.toBase = VB.toBase :=
    torsorOpenBundle_over_of_iso φ.left p
      (@CategoryStruct.comp (Over (schemeStack SS)) _ VB.toOver B.toOver Q.toOver πB ψ)
      θφ
  let φOver : StackOver.Hom VB V := Over.homMk φ.left hvφ
  let jQ : StackOver.Hom U0 Q :=
    @CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver V.toOver Q.toOver j p
  let cQ : StackOver.Hom U0 QBT :=
    @CategoryStruct.comp (Over (schemeStack SS)) _ U0.toOver Q.toOver QBT.toOver jQ ft
  obtain ⟨jB', hjB', ⟨cellB'⟩, hliftB'⟩ :=
    cartesianOpenImmersion_exists p ψ πB φOver θφ hcartφ j hj
  obtain ⟨e1, he1eqv, ⟨cell1⟩⟩ :=
    StackOver.exists_twoFibreProduct_equiv_of_iso_right qB cQ c0 hcellU
  obtain ⟨e2Over, he2eqv, ⟨cell2⟩⟩ :=
    torsorOpenBundle_e2 (SS := SS) qB p ft inv hft c1 ψ hψ j
  obtain ⟨e1Inv, he1InvEqv, ⟨ie1a⟩, ⟨ie1b⟩⟩ :=
    StackOver.exists_inverse_of_isFiberwiseEquiv e1 he1eqv
  obtain ⟨e2Inv, he2InvEqv, ⟨ie2a⟩, ⟨ie2b⟩⟩ :=
    StackOver.exists_inverse_of_isFiberwiseEquiv e2Over he2eqv
  let cell_e2Inv : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.twoFibreProduct qB cQ).X.toSchPseudofunctor)
      (G := B.X.toSchPseudofunctor))
      (e2Inv.left.vcomp (StackOver.twoFibreProductFst ψ jQ).left)
      (StackOver.twoFibreProductFst qB cQ).left :=
    torsorOpenBundle_inv_cell e2Over.left e2Inv.left
      (StackOver.twoFibreProductFst ψ jQ).left
      (StackOver.twoFibreProductFst qB cQ).left cell2 ie2a
  let cell_e1Inv : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.twoFibreProduct qB c0).X.toSchPseudofunctor)
      (G := B.X.toSchPseudofunctor))
      (e1Inv.left.vcomp (StackOver.twoFibreProductFst qB cQ).left)
      (StackOver.twoFibreProductFst qB c0).left :=
    torsorOpenBundle_inv_cell e1.left e1Inv.left
      (StackOver.twoFibreProductFst qB cQ).left
      (StackOver.twoFibreProductFst qB c0).left cell1 ie1a
  let e0Over : StackOver.Hom (StackOver.twoFibreProduct qB c0)
      (StackOver.twoFibreProduct ψ jQ) :=
    @CategoryStruct.comp (Over (schemeStack SS)) _
      (StackOver.twoFibreProduct qB c0).toOver
      (StackOver.twoFibreProduct qB cQ).toOver
      (StackOver.twoFibreProduct ψ jQ).toOver e1Inv e2Inv
  have he0eqv : e0Over.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff] at he1InvEqv he2InvEqv ⊢
    intro Tm
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (he1InvEqv Tm) (he2InvEqv Tm)
  let jBfull : StackOver.Hom (StackOver.twoFibreProduct qB c0) VB :=
    @CategoryStruct.comp (Over (schemeStack SS)) _
      (StackOver.twoFibreProduct qB c0).toOver
      (StackOver.twoFibreProduct ψ jQ).toOver VB.toOver e0Over jB'
  have hjBfull : representableOpenImmersion VB.X.toSchPseudofunctor
      (StackOver.twoFibreProduct qB c0).X.toSchPseudofunctor jBfull.left :=
    representableOpenImmersion_vcomp_of_isFiberwiseEquiv e0Over.left he0eqv jB'.left hjB'
  let cellBfull : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.twoFibreProduct qB c0).X.toSchPseudofunctor)
      (G := B.X.toSchPseudofunctor))
      (jBfull.left.vcomp πB.left) (StackOver.twoFibreProductFst qB c0).left :=
    Bicategory.associator (B := SchPseudofunctor.{u}) e0Over.left jB'.left πB.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e0Over.left cellB' ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) e1Inv.left e2Inv.left
          (StackOver.twoFibreProductFst ψ jQ).left ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e1Inv.left cell_e2Inv ≪≫
          cell_e1Inv)
  refine ⟨jBfull, hjBfull, ⟨cellBfull⟩, ?_⟩
  intro Tm v u ⟨α⟩
  obtain ⟨w', ⟨β'⟩⟩ := hliftB' Tm v u ⟨α⟩
  letI : (e0Over.left.app ⟨op Tm⟩).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e0Over.left).mp he0eqv Tm
  let w : (StackOver.twoFibreProduct qB c0).X.toSchPseudofunctor.obj ⟨op Tm⟩ :=
    (e0Over.left.app ⟨op Tm⟩).toFunctor.objPreimage w'
  have hη := (e0Over.left.app ⟨op Tm⟩).toFunctor.objObjPreimageIso w'
  refine ⟨w, ⟨?_⟩⟩
  change (jB'.left.app ⟨op Tm⟩).toFunctor.obj
    ((e0Over.left.app ⟨op Tm⟩).toFunctor.obj w) ≅ v
  exact (jB'.left.app ⟨op Tm⟩).toFunctor.mapIso hη ≪≫ β'

/-- The mixed space of a stable good pair `a` along any classifying morphism `qB : B → BT` from a
separated finite-type Deligne–Mumford stack `B` is equivalent, compatibly over `B`, to the open
complement of a closed substack `Z₀` in the associated rank-`a.pair.dimension` vector bundle
over `B`; when `dim B - n < a.codim`, the complement `Z₀` has no integral closed substacks of
dimension `n + a.pair.dimension`. -/
@[blueprint "HodgeAtoms.Stack.torsorOpenBundle_exists"]
theorem torsorOpenBundle_exists
    {B : StackOver S} (hB : IsSeparatedDMFiniteType B)
    (qB : StackOver.Hom B BT) {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d) (n : ℤ)
    (hcod : B.chowDimension - n < a.codim) :
    ∃ (ℳ : StackFiniteLocallyFreeModule B.X)
      (bundle : AlgebraicVectorBundleTotalSpaceZeroSection B.X hB.1 a.pair.dimension ℳ)
      (Z₀ : ClosedSubstack (bundleTotalSpace hB.1 bundle).X)
      (e : StackOver.Hom (a.mixed qB) (Z₀.openComplement (bundleTotalSpace hB.1 bundle)).1)
      (eInv : StackOver.Hom (Z₀.openComplement (bundleTotalSpace hB.1 bundle)).1 (a.mixed qB)),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (a.mixed qB).X.toSchPseudofunctor)
          (G := (a.mixed qB).X.toSchPseudofunctor))
        (e.left.vcomp eInv.left)
        (Pseudofunctor.StrongTrans.id (a.mixed qB).X.toSchPseudofunctor)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (Z₀.openComplement (bundleTotalSpace hB.1 bundle)).1.X.toSchPseudofunctor)
          (G := (Z₀.openComplement (bundleTotalSpace hB.1 bundle)).1.X.toSchPseudofunctor))
        (eInv.left.vcomp e.left)
        (Pseudofunctor.StrongTrans.id
          (Z₀.openComplement (bundleTotalSpace hB.1 bundle)).1.X.toSchPseudofunctor)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (a.mixed qB).X.toSchPseudofunctor)
          (G := B.X.toSchPseudofunctor))
        (e.left.vcomp ((Z₀.openComplement (bundleTotalSpace hB.1 bundle)).2.left.vcomp
          (bundleProj hB.1 bundle).left))
        (a.toQuotient qB).left) ∧
      (∀ W : IntegralSubstack.IntegralClosedSubstack
          (Z₀.toStackOver (bundleTotalSpace hB.1 bundle)),
        W.dimension = WithBot.some (Int.toNat (n + a.pair.dimension) : ℕ∞) →
        ¬ 0 ≤ n + a.pair.dimension) := by
  classical
  letI := a.pair.action
  obtain ⟨Q, V, p, j, ft, inv, kV, t0, hp, hj, hft, ⟨c1⟩, ⟨c2⟩, ⟨hcellU⟩,
    hsq_V, ht0, hopen_lift⟩ :=
    torusQuotientBundle_exists a
  let ψ : StackOver.Hom B Q :=
    @CategoryStruct.comp (Over (schemeStack S)) _ B.toOver (BT).toOver Q.toOver qB inv
  obtain ⟨ℳ, bundle, φ, θφ, hcartφ⟩ :=
    bundlePullback_exists p a.pair.dimension hp hB.1 ψ
  let VB : StackOver S := bundleTotalSpace hB.1 bundle
  let πB : StackOver.Hom VB B := bundleProj hB.1 bundle
  have hφbase : φ.vcomp V.toBase = VB.toBase := by
    have hV : p.left.vcomp Q.toBase = V.toBase := Over.w p
    have hB : ψ.left.vcomp Q.toBase = B.toBase := Over.w ψ
    have hVB : πB.left.vcomp B.toBase = VB.toBase := Over.w πB
    let z : Q.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor := Q.toBase
    have hassoc1 : φ.vcomp (p.left.vcomp Q.toBase) =
        (φ.vcomp p.left).vcomp Q.toBase :=
      (hom_schemeStack_eq_of_iso
        (Pseudofunctor.StrongTrans.associator φ p.left Q.toBase)).symm
    have hassoc2 : (πB.left.vcomp ψ.left).vcomp Q.toBase =
        πB.left.vcomp (ψ.left.vcomp Q.toBase) :=
      hom_schemeStack_eq_of_iso
        (Pseudofunctor.StrongTrans.associator πB.left ψ.left Q.toBase)
    have hθ : (φ.vcomp p.left).vcomp Q.toBase =
        (πB.left.vcomp ψ.left).vcomp Q.toBase := by
      apply hom_schemeStack_eq_of_iso
      exact Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θφ z
    have h1 : φ.vcomp V.toBase = (φ.vcomp p.left).vcomp Q.toBase := by
      rw [← hV]
      exact hassoc1
    have h3 : (πB.left.vcomp ψ.left).vcomp Q.toBase = πB.left.vcomp B.toBase := by
      rw [← hB]
      exact hassoc2
    exact h1.trans (hθ.trans (h3.trans hVB))
  let φOver : StackOver.Hom VB V := Over.homMk φ hφbase
  let U0 : StackOver S :=
    StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))
  obtain ⟨jB, hjB, ⟨hcellB⟩, hB_lift⟩ :=
    torsorOpenBundle_open_immersion (SS := S) (B := B) (Q := Q) (QBT := BT) (V := V)
      (U0 := U0) (VB := VB) qB p ft inv hft c1 ψ rfl πB φOver θφ hcartφ j hj
      a.classifying hcellU
  obtain ⟨Z₀, e, heEquiv, hcell_e, hZ₀prop⟩ : ∃ (Z₀ : ClosedSubstack VB.X)
      (e : StackOver.Hom (a.mixed qB) (Z₀.openComplement VB).1),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (a.mixed qB).X.toSchPseudofunctor) (G := B.X.toSchPseudofunctor))
        (e.left.vcomp ((Z₀.openComplement VB).2.left.vcomp πB.left))
        (a.toQuotient qB).left) ∧
      (∀ a0 : StackFieldPoint VB.X.toSchPseudofunctor,
        Z₀.objects.prop ⟨op a0.S⟩ a0.x ↔
          (show dmFiniteTypeProperStacks.points VB.X from
            Quot.mk _ ⟨a0.S, a0.isSpecOfField, a0.x⟩) ∉
            Set.range (stackPointsMap jB.left)) := by
    obtain ⟨Z₀, e, heEquiv, ⟨cellZ⟩, hZ₀prop⟩ :=
      torsorOpenBundle_openComplement_exists
        (bundleTotalSpace_isSeparatedDMFiniteType_overBase B hB a.pair.dimension ℳ bundle)
        jB hjB
    refine ⟨Z₀, e, heEquiv, ⟨?_⟩, hZ₀prop⟩
    exact torsorOpenBundle_cell_paste cellZ hcellB
  have noCycles : ∀ W : IntegralSubstack.IntegralClosedSubstack (Z₀.toStackOver VB),
      W.dimension = WithBot.some (Int.toNat (n + a.pair.dimension) : ℕ∞) →
      ¬ 0 ≤ n + a.pair.dimension := by
    intro W hW hk0
    obtain ⟨UW, pW, hWet, hWsurj⟩ := W.etaleAtlas_exists
    have hdimUW : topologicalKrullDim UW = W.dimension :=
      W.dimension_eq_atlas UW pW hWet hWsurj
    have hUWne : Nonempty UW := by
      by_contra hne
      haveI : IsEmpty UW := not_nonempty_iff.mp hne
      have hbot : topologicalKrullDim UW = ⊥ :=
        (Stacks.topologicalKrullDim_eq_bot_iff_isEmpty UW).2 inferInstance
      rw [hdimUW, hW] at hbot
      simp at hbot
    obtain ⟨u0⟩ := hUWne
    let L : Type u := AlgebraicClosure (UW.residueField u0)
    let iotaW : Spec (CommRingCat.of L) ⟶ UW :=
      Spec.map (CommRingCat.ofHom (algebraMap (UW.residueField u0) L)) ≫
        UW.fromSpecResidueField u0
    have hBne : Nonempty (GeometricPoint B.X) := by
      letI : W.W.objects.IsClosedUnderMapObj := W.W.isClosedUnderMapObj
      letI : Z₀.objects.IsClosedUnderMapObj := Z₀.isClosedUnderMapObj
      refine ⟨{
        K := L
        point := (HodgeAtoms.schemeStackMap iotaW).vcomp
          (pW.vcomp (W.W.objects.ι.vcomp (Z₀.objects.ι.vcomp πB.left))) }⟩
    obtain ⟨U₂, s₂, u₂, hs₂, hu₂_et, hu₂_surj, hd0, hdimU₂, ⟨θ_triv⟩⟩ :=
      exists_etale_trivializing_atlas_of_bt (k := k) (r := r) B hB hBne qB t0 ht0
    let Va : Scheme.{u} := AffineSpace (ULift.{u} (Fin a.pair.dimension)) S
    let πVa : Va ⟶ S := Va ↘ S
    obtain ⟨eVB, heVB, hsVB, ⟨hφ_eVB⟩⟩ :=
      trivialized_bundle_atlas_exists (SS := S) (B := B) (VB := VB) (V := V)
        (Q := Q) p ft inv hft c1 qB πB φOver θφ hcartφ
        (Va := Va) (U₂ := U₂) πVa s₂ kV t0 hsq_V u₂ hu₂_et hu₂_surj θ_triv
    haveI : IsOpenImmersion a.pair.openTorsor.eps.left := a.pair.isOpen
    have hout : ∀ (Tm : Scheme.{u}) (t : Tm ⟶ Limits.pullback s₂ πVa),
        Z₀.objects.prop ⟨op Tm⟩ ((eVB.app ⟨op Tm⟩).toFunctor.obj ⟨⟨t⟩⟩) →
        Set.range (t ≫ Limits.pullback.snd s₂ πVa).base ⊆
          (Set.range a.pair.openTorsor.eps.left.base)ᶜ := by
      intro Tm t htZ₀
      rintro y ⟨x₀, rfl⟩ hx
      let K₀ := Tm.residueField x₀
      let specK := Spec K₀
      let hK : IsSpecOfField specK := IsSpecOfField.ofSpec K₀ (Field.toIsField K₀)
      let iota : specK ⟶ Tm := Tm.fromSpecResidueField x₀
      let vT : VB.X.toSchPseudofunctor.obj ⟨op Tm⟩ :=
        (eVB.app ⟨op Tm⟩).toFunctor.obj ⟨⟨t⟩⟩
      let vpt : VB.X.toSchPseudofunctor.obj ⟨op specK⟩ :=
        (eVB.app ⟨op specK⟩).toFunctor.obj ⟨⟨iota ≫ t⟩⟩
      have hmap : ((schemeStack (Limits.pullback s₂ πVa)).toSchPseudofunctor.map
            iota.op.toLoc).toFunctor.obj
          (show (schemeStack (Limits.pullback s₂ πVa)).toSchPseudofunctor.obj ⟨op Tm⟩ from
            ⟨⟨t⟩⟩) =
          (show (schemeStack (Limits.pullback s₂ πVa)).toSchPseudofunctor.obj ⟨op specK⟩ from
            ⟨⟨iota ≫ t⟩⟩) := by
        calc
          ((schemeStack (Limits.pullback s₂ πVa)).toSchPseudofunctor.map
              iota.op.toLoc).toFunctor.obj
              (show (schemeStack (Limits.pullback s₂ πVa)).toSchPseudofunctor.obj ⟨op Tm⟩ from
                ⟨⟨t⟩⟩)
            = ((schemeStack (Limits.pullback s₂ πVa)).toSchPseudofunctor.map
                iota.op.toLoc).toFunctor.obj (StacksBridge.mapObj t) := by
              rw [StacksBridge.mapObj_eq t]
          _ = StacksBridge.mapObj (iota ≫ t) :=
              StacksBridge.schemeStack_map_toLoc_mapObj iota.op t
          _ = (show (schemeStack (Limits.pullback s₂ πVa)).toSchPseudofunctor.obj
                ⟨op specK⟩ from ⟨⟨iota ≫ t⟩⟩) :=
              StacksBridge.mapObj_eq (iota ≫ t)
      have hnat : vpt ≅ (VB.X.toSchPseudofunctor.map iota.op.toLoc).toFunctor.obj vT := by
        have h := (Cat.Hom.toNatIso (eVB.naturality iota.op.toLoc)).app
          (show (schemeStack (Limits.pullback s₂ πVa)).toSchPseudofunctor.obj ⟨op Tm⟩ from
            ⟨⟨t⟩⟩)
        rw [CategoryTheory.Cat.Hom.comp_toFunctor] at h
        change ((eVB.app ⟨op specK⟩).toFunctor.obj
            (((schemeStack (Limits.pullback s₂ πVa)).toSchPseudofunctor.map
              iota.op.toLoc).toFunctor.obj ⟨⟨t⟩⟩)) ≅
          ((VB.X.toSchPseudofunctor.map iota.op.toLoc).toFunctor.obj
            ((eVB.app ⟨op Tm⟩).toFunctor.obj ⟨⟨t⟩⟩)) at h
        rw [hmap] at h
        exact h
      have hpropPull : Z₀.objects.prop ⟨op specK⟩
          ((VB.X.toSchPseudofunctor.map iota.op.toLoc).toFunctor.obj vT) :=
        Z₀.isClosedUnderMapObj.map_obj htZ₀ iota.op.toLoc
      haveI : (Z₀.objects.prop ⟨op specK⟩).IsClosedUnderIsomorphisms :=
        Z₀.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op specK⟩
      have hpropVpt : Z₀.objects.prop ⟨op specK⟩ vpt :=
        (Z₀.objects.prop ⟨op specK⟩).prop_of_iso hnat.symm hpropPull
      have hnotrange : (show dmFiniteTypeProperStacks.points VB.X from
            Quot.mk _ ⟨specK, hK, vpt⟩) ∉ Set.range (stackPointsMap jB.left) :=
        (hZ₀prop ⟨specK, hK, vpt⟩).mp hpropVpt
      let vVa : specK ⟶ Va := iota ≫ t ≫ Limits.pullback.snd s₂ πVa
      have hRange : Set.range vVa.base ⊆ Set.range a.pair.openTorsor.eps.left.base := by
        rintro z ⟨s, rfl⟩
        simp only [vVa, Scheme.Hom.comp_apply, iota]
        rw [Scheme.fromSpecResidueField_apply x₀ s]
        exact hx
      let uUa : specK ⟶ a.pair.openTorsor.E.left :=
        IsOpenImmersion.lift a.pair.openTorsor.eps.left vVa hRange
      have huUa : uUa ≫ a.pair.openTorsor.eps.left = vVa :=
        IsOpenImmersion.lift_fac a.pair.openTorsor.eps.left vVa hRange
      obtain ⟨w, ⟨βj⟩⟩ := hopen_lift specK uUa
      have hβj' : (j.left.app ⟨op specK⟩).toFunctor.obj w ≅
          (kV.app ⟨op specK⟩).toFunctor.obj ⟨⟨vVa⟩⟩ := by
        simpa [huUa] using βj
      have hφ_eval : (φ.app ⟨op specK⟩).toFunctor.obj vpt ≅
          (kV.app ⟨op specK⟩).toFunctor.obj ⟨⟨vVa⟩⟩ := by
        have h := (Cat.Hom.toNatIso
          (Pseudofunctor.StrongTrans.isoApp hφ_eVB ⟨op specK⟩)).app ⟨⟨iota ≫ t⟩⟩
        change ((φ.app ⟨op specK⟩).toFunctor.obj
            ((eVB.app ⟨op specK⟩).toFunctor.obj ⟨⟨iota ≫ t⟩⟩)) ≅
          ((kV.app ⟨op specK⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap (Limits.pullback.snd s₂ πVa)).app
              ⟨op specK⟩).toFunctor.obj ⟨⟨iota ≫ t⟩⟩)) at h
        rw [schemeStackMap_obj_mk (Limits.pullback.snd s₂ πVa) (iota ≫ t)] at h
        simpa [vpt, vVa, Category.assoc] using h
      have α : (φ.app ⟨op specK⟩).toFunctor.obj vpt ≅
          (j.left.app ⟨op specK⟩).toFunctor.obj w :=
        hφ_eval ≪≫ hβj'.symm
      obtain ⟨wmix, hwmix⟩ := hB_lift specK vpt w ⟨α⟩
      obtain ⟨hgamma⟩ := hwmix
      have hrel : StackPoints.mk ⟨specK, hK, (jB.left.app ⟨op specK⟩).toFunctor.obj wmix⟩ =
          StackPoints.mk ⟨specK, hK, vpt⟩ := by
        apply StackPoints.mk_eq_of_pullback_iso hK hK hK (𝟙 specK) (𝟙 specK)
        exact (VB.X.toSchPseudofunctor.map (𝟙 specK).op.toLoc).toFunctor.mapIso hgamma
      refine hnotrange ⟨Quot.mk _ ⟨specK, hK, wmix⟩, ?_⟩
      simpa [StackPoints.mk_eq_quot_mk, dmFiniteTypeProperStacks_points_eq_stackPoints] using
        (stackPointsMap_mk jB.left specK hK wmix).trans hrel
    exact torsorOpenBundle_complement_no_cycles (k := k) B VB πB hB Z₀
      (n := n) (dimVa := a.pair.dimension) (cod := a.codim)
      hcod hd0 Va a.pair.openTorsor.E.left πVa a.pair.openTorsor.eps.left
      a.pair.codimension U₂ s₂ hs₂ hdimU₂ eVB heVB hsVB hout W hW hk0
  obtain ⟨eInv, -, ⟨iso2⟩, ⟨iso1⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e heEquiv
  exact ⟨ℳ, bundle, Z₀, e, eInv, ⟨iso1⟩, ⟨iso2⟩, hcell_e, noCycles⟩

end HodgeAtoms.Stack
