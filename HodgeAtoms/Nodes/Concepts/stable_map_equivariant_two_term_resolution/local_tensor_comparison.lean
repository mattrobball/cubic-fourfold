module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_data
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_local_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_tensor_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_direct_image_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etaleSchemeChartPullbackSliceIsoGeneral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.push_unit
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_counit_app_isIso_of_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.etale_object_quasi_compact_of_compact_points
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPullbackLowerShriek
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SliceRestrictionColimits
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UnitFinitePresentationSite
import StacksFrontier.CategoryTheory.Sites.Modules.RestrictScalarsSheafification
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor
import StacksFrontier.CategoryTheory.Sites.QuasiCompact.ModuleSections
import StacksFrontier.CategoryTheory.Sites.QuasiCompact.Over
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.EilenbergWatts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import StacksFrontier.Algebra.Homology.StrictlyPerfectApproximationLocal
import StacksFrontier.AlgebraicGeometry.ProEtale.Constructible.InverseImageComparison

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_transport_qc
public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct ChangeOfRings
namespace HodgeAtoms

attribute [local instance] FrameChartAlgebraData.cr FrameChartAlgebraData.alg

/-- Extension of scalars from complex vector spaces to modules over a commutative ring,
given by the tensor product with the ring on the left. It is an abbrev so that
its object and map computations are transparent to downstream proofs. -/
abbrev frameLocalMF (Γ₀ : CommRingCat.{0}) [Algebra ℂ Γ₀] :
    ModuleCat.{0} ℂ ⥤ ModuleCat.{0} Γ₀ where
  obj Z := ModuleCat.of Γ₀ (Γ₀ ⊗[ℂ] Z)
  map f := ModuleCat.ofHom
    { toFun := TensorProduct.map LinearMap.id f.hom
      map_add' := by simp [map_add]
      map_smul' := by
        intro γ x
        induction x using TensorProduct.inductionOn with
        | tmul γ' z => simp [TensorProduct.map_tmul, TensorProduct.smul_tmul']
        | add x y hx hy => simp [map_add, smul_add, hx, hy] }
  map_id Z := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul γ' z => simp [TensorProduct.map_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul γ' z => simp [TensorProduct.map_tmul, ModuleCat.comp_apply]
    | add x y hx hy =>
      simp only [ModuleCat.comp_apply, map_add] at hx hy ⊢
      rw [hx, hy]

/-- Restriction of modules to a slice site preserves colimits. -/
theorem overFunctor_preservesColimitsOfSize {C : Type 1} [Category.{1} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{1}) {U : C}
    [HasBinaryProducts C] :
    PreservesColimitsOfSize.{1,1} (SheafOfModules.overFunctor.{1} R U) := by
  haveI : (SheafOfModules.overFunctor.{1} R U).IsLeftAdjoint :=
    inferInstanceAs (SheafOfModules.pushforward.{1} (𝟙 (R.over U))).IsLeftAdjoint
  infer_instance

/-- Restriction of scalars along a morphism of sheaves of rings preserves colimits. -/
theorem restrictScalars_preservesColimitsOfSize {C : Type 1} [Category.{1} C]
    {J : GrothendieckTopology C} {R S : Sheaf J RingCat.{1}} (α : R ⟶ S) [IsIso α] :
    PreservesColimitsOfSize.{1,1} (SheafOfModules.restrictScalars.{1} α) :=
  inferInstanceAs (PreservesColimitsOfSize.{1,1}
    (Stacks.SheafOfModules.RestrictScalars.equivalence α).functor)

/-- The counit of the associated-sheaf adjunction at a coproduct of copies of a sheaf
where it is an isomorphism, and at any sheaf isomorphic to that coproduct, is an
isomorphism when evaluation at the terminal object preserves the coproduct. -/
theorem associatedSheafAdjunction_counit_app_isIso_coproduct {C : Type 1}
    [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{1})
    {T : C} (hT : IsTerminal T)
    [IsIso (HodgeAtoms.Stack.associatedSheafAdjunction R hT).unit] {B : Type}
    {XF YZ : SheafOfModules.{1} R} [HasCoproduct (fun _ : B => XF)]
    [PreservesColimit (Discrete.functor (fun _ : B => XF))
      (SheafOfModules.evaluation R (op T))]
    (hX : IsIso ((HodgeAtoms.Stack.associatedSheafAdjunction R hT).counit.app XF))
    (eYZ : YZ ≅ ∐ fun _ : B => XF) :
    IsIso ((HodgeAtoms.Stack.associatedSheafAdjunction R hT).counit.app YZ) := by
  let adj := HodgeAtoms.Stack.associatedSheafAdjunction R hT
  haveI : (associatedSheafFunctor R hT).IsLeftAdjoint := adj.isLeftAdjoint
  haveI : PreservesColimit (Discrete.functor (fun _ : B => XF))
      (SheafOfModules.evaluation R (op T) ⋙ associatedSheafFunctor R hT) :=
    comp_preservesColimit _ _
  haveI htop : IsIso (adj.counit.app (∐ fun _ : B => XF)) :=
    Stacks.CategoryTheory.NatTrans.isIso_app_of_isColimit_cofan adj.counit
      (Cofan.mk (∐ fun _ : B => XF) (Sigma.ι (fun _ : B => XF)))
      (isColimitOfPreserves (SheafOfModules.evaluation R (op T) ⋙
        associatedSheafFunctor R hT) (coproductIsCoproduct (fun _ : B => XF)))
      (coproductIsCoproduct (fun _ : B => XF)) (fun _ => hX)
  have hnat := adj.counit.naturality eYZ.hom
  simp only [Functor.id_map] at hnat
  haveI hcomp : IsIso (adj.counit.app YZ ≫ eYZ.hom) := by
    rw [← hnat]; infer_instance
  exact IsIso.of_isIso_comp_right _ eYZ.hom

/-- Commuting a tensor after multiplying by a pure tensor on the left. -/
theorem tensorComm_map_one_mul {H Γ₀ : Type} [CommRing H] [Algebra ℂ H]
    [CommRing Γ₀] [Algebra ℂ Γ₀] (w : Γ₀) (t : H ⊗[ℂ] Γ₀) :
    TensorProduct.comm ℂ H Γ₀ ((1 ⊗ₜ[ℂ] w) * t) =
      w • TensorProduct.comm ℂ H Γ₀ t := by
  induction t using TensorProduct.inductionOn with
  | tmul h γ =>
    simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.comm_tmul,
      TensorProduct.smul_tmul', smul_eq_mul]
  | add t₁ t₂ ih₁ ih₂ => simp [map_add, mul_add, smul_add, ih₁, ih₂]

/-- The tensor identity behind scalar linearity of the section isomorphism for a
chart tensor functor. -/
theorem tensorCommAssoc_map_mulLeft {Z H Γ₀ B : Type} [AddCommGroup Z] [Module ℂ Z]
    [CommRing H] [Algebra ℂ H] [CommRing Γ₀] [Algebra ℂ Γ₀]
    [CommRing B] [Algebra ℂ B]
    (bAlg : B ≃ₐ[ℂ] H ⊗[ℂ] Γ₀) {w' : B} {w : Γ₀} (hbw : bAlg w' = 1 ⊗ₜ[ℂ] w)
    (u : Z ⊗[ℂ] B) :
    TensorProduct.comm ℂ (Z ⊗[ℂ] H) Γ₀
        ((TensorProduct.assoc ℂ Z H Γ₀).symm
          (TensorProduct.map LinearMap.id bAlg.toLinearMap
            ((LinearMap.mulLeft ℂ w').lTensor Z u))) =
      w • TensorProduct.comm ℂ (Z ⊗[ℂ] H) Γ₀
        ((TensorProduct.assoc ℂ Z H Γ₀).symm
          (TensorProduct.map LinearMap.id bAlg.toLinearMap u)) := by
  induction u using TensorProduct.inductionOn with
  | tmul z y =>
    simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, TensorProduct.map_tmul]
    show TensorProduct.comm ℂ (Z ⊗[ℂ] H) Γ₀
        ((TensorProduct.assoc ℂ Z H Γ₀).symm (LinearMap.id z ⊗ₜ[ℂ] (bAlg (w' * y)))) =
      w • TensorProduct.comm ℂ (Z ⊗[ℂ] H) Γ₀
        ((TensorProduct.assoc ℂ Z H Γ₀).symm (LinearMap.id z ⊗ₜ[ℂ] bAlg y))
    rw [map_mul, hbw]
    induction (bAlg y) using TensorProduct.inductionOn with
    | tmul h γ =>
      simp [TensorProduct.comm_tmul, TensorProduct.assoc_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul', smul_eq_mul]
    | add t₁ t₂ ih₁ ih₂ =>
      simp only [map_add, mul_add, smul_add, TensorProduct.tmul_add, TensorProduct.add_tmul,
        LinearMap.id_apply] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, smul_add] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]

/-- The tensor identity behind naturality of the section isomorphism. -/
theorem tensorCommAssoc_map_rTensor {Z W H Γ₀ B : Type} [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup W] [Module ℂ W]
    [CommRing H] [Algebra ℂ H] [CommRing Γ₀] [Algebra ℂ Γ₀]
    [CommRing B] [Algebra ℂ B]
    (bAlg : B ≃ₐ[ℂ] H ⊗[ℂ] Γ₀) (f : Z →ₗ[ℂ] W) (u : Z ⊗[ℂ] B) :
    TensorProduct.comm ℂ (W ⊗[ℂ] H) Γ₀
        ((TensorProduct.assoc ℂ W H Γ₀).symm
          (TensorProduct.map LinearMap.id bAlg.toLinearMap (f.rTensor B u))) =
      TensorProduct.map LinearMap.id (f.rTensor H)
        (TensorProduct.comm ℂ (Z ⊗[ℂ] H) Γ₀
          ((TensorProduct.assoc ℂ Z H Γ₀).symm
            (TensorProduct.map LinearMap.id bAlg.toLinearMap u))) := by
  induction u using TensorProduct.inductionOn with
  | tmul z y =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul]
    show TensorProduct.comm ℂ (W ⊗[ℂ] H) Γ₀
        ((TensorProduct.assoc ℂ W H Γ₀).symm (LinearMap.id (f z) ⊗ₜ[ℂ] bAlg y)) =
      TensorProduct.map LinearMap.id (f.rTensor H)
        (TensorProduct.comm ℂ (Z ⊗[ℂ] H) Γ₀
          ((TensorProduct.assoc ℂ Z H Γ₀).symm (LinearMap.id z ⊗ₜ[ℂ] bAlg y)))
    induction (bAlg y) using TensorProduct.inductionOn with
    | tmul h γ =>
      simp [TensorProduct.assoc_tmul, TensorProduct.comm_tmul, TensorProduct.map_tmul]
    | add t₁ t₂ ih₁ ih₂ =>
      simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul,
        LinearMap.id_apply] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul] at ⊢
    rw [ih₁, ih₂]

/-- The tensor identity behind compatibility with the comultiplication. -/
theorem tensorCommAssoc_map_comul {H Γ₀ B : Type}
    [CommRing H] [Bialgebra ℂ H]
    [CommRing Γ₀] [Algebra ℂ Γ₀]
    [CommRing B] [Algebra ℂ B]
    (θ : B →ₐ[ℂ] H ⊗[ℂ] B) (bAlg : B ≃ₐ[ℂ] H ⊗[ℂ] Γ₀)
    (hbθ : ∀ y, TensorProduct.map LinearMap.id bAlg.toLinearMap (θ y) =
      TensorProduct.assoc ℂ H H Γ₀
        (TensorProduct.map (Bialgebra.comulAlgHom ℂ H).toLinearMap LinearMap.id (bAlg y)))
    (y : B) :
    TensorProduct.comm ℂ (H ⊗[ℂ] H) Γ₀
        ((TensorProduct.assoc ℂ H H Γ₀).symm
          (TensorProduct.map LinearMap.id bAlg.toLinearMap (θ y))) =
      TensorProduct.map LinearMap.id (Coalgebra.comul (R := ℂ) (A := H))
        (TensorProduct.comm ℂ H Γ₀ (bAlg y)) := by
  rw [hbθ y]
  simp only [LinearEquiv.symm_apply_apply]
  induction (bAlg y) using TensorProduct.inductionOn with
  | tmul h γ =>
    simp [TensorProduct.map_tmul, TensorProduct.comm_tmul, Bialgebra.comulAlgHom_apply]
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul] at ⊢
    rw [ih₁, ih₂]

/-- The tensor identity behind compatibility with the second comultiplication map. -/
theorem tensorCommAssocAssoc_map_comul {Z H Γ₀ B : Type} [AddCommGroup Z] [Module ℂ Z]
    [CommRing H] [Bialgebra ℂ H]
    [CommRing Γ₀] [Algebra ℂ Γ₀]
    [CommRing B] [Algebra ℂ B]
    (θ : B →ₐ[ℂ] H ⊗[ℂ] B) (bAlg : B ≃ₐ[ℂ] H ⊗[ℂ] Γ₀)
    (hbθ : ∀ y, TensorProduct.map LinearMap.id bAlg.toLinearMap (θ y) =
      TensorProduct.assoc ℂ H H Γ₀
        (TensorProduct.map (Bialgebra.comulAlgHom ℂ H).toLinearMap LinearMap.id (bAlg y)))
    (z : Z) (y : B) :
    TensorProduct.comm ℂ ((Z ⊗[ℂ] H) ⊗[ℂ] H) Γ₀
        ((TensorProduct.assoc ℂ (Z ⊗[ℂ] H) H Γ₀).symm
          (TensorProduct.map LinearMap.id bAlg.toLinearMap
            ((TensorProduct.assoc ℂ Z H B).symm (θ.toLinearMap.lTensor Z (z ⊗ₜ[ℂ] y))))) =
      TensorProduct.map LinearMap.id
          ((TensorProduct.assoc ℂ Z H H).symm.toLinearMap ∘ₗ
            (Coalgebra.comul (R := ℂ) (A := H)).lTensor Z)
          (TensorProduct.comm ℂ (Z ⊗[ℂ] H) Γ₀
            ((TensorProduct.assoc ℂ Z H Γ₀).symm
              (TensorProduct.map LinearMap.id bAlg.toLinearMap (z ⊗ₜ[ℂ] y)))) := by
  have hA : ∀ s : Z ⊗[ℂ] (H ⊗[ℂ] B),
      TensorProduct.map LinearMap.id bAlg.toLinearMap
          ((TensorProduct.assoc ℂ Z H B).symm s) =
        (TensorProduct.assoc ℂ Z H (H ⊗[ℂ] Γ₀)).symm
          (TensorProduct.map LinearMap.id
            (TensorProduct.map LinearMap.id bAlg.toLinearMap) s) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul z s' =>
      induction s' using TensorProduct.inductionOn with
      | tmul h b =>
        show TensorProduct.map LinearMap.id bAlg.toLinearMap
            ((TensorProduct.assoc ℂ Z H B).symm (z ⊗ₜ[ℂ] (h ⊗ₜ[ℂ] b))) =
          (TensorProduct.assoc ℂ Z H (H ⊗[ℂ] Γ₀)).symm
            (LinearMap.id z ⊗ₜ[ℂ] (LinearMap.id h ⊗ₜ[ℂ] bAlg b))
        simp only [TensorProduct.map_tmul, TensorProduct.assoc_tmul,
          TensorProduct.assoc_symm_tmul] <;> rfl
      | add s₁ s₂ ih₁ ih₂ =>
        simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul] at ⊢
        rw [ih₁, ih₂]
    | add s₁ s₂ ih₁ ih₂ =>
      simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul] at ⊢
      rw [ih₁, ih₂]
  have keyC : ∀ (z : Z) (t : H ⊗[ℂ] Γ₀),
      TensorProduct.comm ℂ ((Z ⊗[ℂ] H) ⊗[ℂ] H) Γ₀
          ((TensorProduct.assoc ℂ (Z ⊗[ℂ] H) H Γ₀).symm
            ((TensorProduct.assoc ℂ Z H (H ⊗[ℂ] Γ₀)).symm
              (z ⊗ₜ[ℂ] (TensorProduct.assoc ℂ H H Γ₀
                (TensorProduct.map (Bialgebra.comulAlgHom ℂ H).toLinearMap
                  LinearMap.id t))))) =
        TensorProduct.map LinearMap.id
            ((TensorProduct.assoc ℂ Z H H).symm.toLinearMap ∘ₗ
              (Coalgebra.comul (R := ℂ) (A := H)).lTensor Z)
            (TensorProduct.comm ℂ (Z ⊗[ℂ] H) Γ₀
              ((TensorProduct.assoc ℂ Z H Γ₀).symm (z ⊗ₜ[ℂ] t))) := by
    intro z t
    induction t using TensorProduct.inductionOn with
    | tmul h γ =>
      simp [TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
        TensorProduct.assoc_tmul, TensorProduct.comm_tmul]
      induction (Coalgebra.comul (R := ℂ) (A := H) h) using TensorProduct.inductionOn with
      | tmul a b =>
        simp [TensorProduct.map_tmul, TensorProduct.assoc_tmul, TensorProduct.comm_tmul]
      | add w₁ w₂ ih₁ ih₂ =>
        simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul] at ⊢
        rw [ih₁, ih₂]
    | add t₁ t₂ ih₁ ih₂ =>
      simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul] at ⊢
      rw [ih₁, ih₂]
  have hbθ2 : ∀ y, TensorProduct.map LinearMap.id bAlg.toLinearMap (θ.toLinearMap y) =
      TensorProduct.assoc ℂ H H Γ₀
        (TensorProduct.map (Bialgebra.comulAlgHom ℂ H).toLinearMap LinearMap.id (bAlg y)) :=
    hbθ
  simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul]
  rw [hA]
  simp only [TensorProduct.map_tmul]
  rw [hbθ2 y]
  exact keyC z (bAlg y)

/-- Unwinding the section isomorphism on the left. -/
theorem tensorMapAssocComm_inv_left {Z H Γ₀ B : Type} [AddCommGroup Z] [Module ℂ Z]
    [CommRing H] [Algebra ℂ H] [CommRing Γ₀] [Algebra ℂ Γ₀]
    [CommRing B] [Algebra ℂ B]
    (bAlg : B ≃ₐ[ℂ] H ⊗[ℂ] Γ₀) (u : Z ⊗[ℂ] B) :
    (TensorProduct.map LinearMap.id bAlg.symm.toLinearMap ∘ₗ
      (TensorProduct.assoc ℂ Z H Γ₀).toLinearMap ∘ₗ
      (TensorProduct.comm ℂ (Z ⊗[ℂ] H) Γ₀).symm.toLinearMap ∘ₗ
      (TensorProduct.comm ℂ (Z ⊗[ℂ] H) Γ₀).toLinearMap ∘ₗ
      (TensorProduct.assoc ℂ Z H Γ₀).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id bAlg.toLinearMap) u = u := by
  simp [TensorProduct.map_map]

/-- Unwinding the section isomorphism on the right. -/
theorem tensorCommAssocMap_inv_right {Z H Γ₀ B : Type} [AddCommGroup Z] [Module ℂ Z]
    [CommRing H] [Algebra ℂ H] [CommRing Γ₀] [Algebra ℂ Γ₀]
    [CommRing B] [Algebra ℂ B]
    (bAlg : B ≃ₐ[ℂ] H ⊗[ℂ] Γ₀) (t : Γ₀ ⊗[ℂ] (Z ⊗[ℂ] H)) :
    ((TensorProduct.comm ℂ (Z ⊗[ℂ] H) Γ₀).toLinearMap ∘ₗ
      (TensorProduct.assoc ℂ Z H Γ₀).symm.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id bAlg.toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id bAlg.symm.toLinearMap ∘ₗ
      (TensorProduct.assoc ℂ Z H Γ₀).toLinearMap ∘ₗ
      (TensorProduct.comm ℂ (Z ⊗[ℂ] H) Γ₀).symm.toLinearMap) t = t := by
  simp [TensorProduct.map_map]

/-- The associated sheaf of the ring itself is the unit sheaf. -/
def associatedSheafFunctor_obj_of_iso_unit {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{1}) {T : C} (hT : IsTerminal T) :
    (associatedSheafFunctor R hT).obj
        (ModuleCat.of (R.obj.obj (op T)) (R.obj.obj (op T))) ≅
      SheafOfModules.unit R := by
  let F := associatedSheafFunctor R hT
  let evalT := SheafOfModules.evaluation R (op T)
  let adj := associatedSheafAdjunction R hT
  let unitEquiv (N : ModuleCat.{1} (R.obj.obj (op T))) : (ModuleCat.of (R.obj.obj (op T)) (R.obj.obj (op T)) ⟶ N) ≃ N :=
    { toFun := fun f => f.hom 1
      invFun := fun m => ModuleCat.ofHom (LinearMap.toSpanSingleton (R.obj.obj (op T)) N m)
      left_inv := fun f => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        show x • f.hom 1 = f.hom x
        rw [← map_smul]
        congr 1
        simp [smul_eq_mul]
      right_inv := fun m => by simp }
  have hcompat (N : SheafOfModules.{1} R) {W₁ W₂ : Cᵒᵖ} (f : W₁ ⟶ W₂)
      (y : N.val.obj (op (T))) :
      N.val.map f (N.val.map (hT.from W₁.unop).op y) =
        N.val.map (hT.from W₂.unop).op y := by
    have hmorph : (hT.from W₁.unop).op ≫ f =
        (hT.from W₂.unop).op :=
      congrArg Quiver.Hom.op (hT.hom_ext _ _)
    rw [← PresheafOfModules.map_comp_apply, hmorph]
  let Φ (N : SheafOfModules.{1} R) :
      (ModuleCat.of (R.obj.obj (op T)) (R.obj.obj (op T)) ⟶ (SheafOfModules.evaluation R (op (T))).obj N) ≃
        (SheafOfModules.unit R ⟶ N) :=
    { toFun := fun h => (SheafOfModules.unitHomEquiv N).symm
        (PresheafOfModules.sectionsMk
          (fun W => N.val.map (hT.from W.unop).op (h.hom 1))
          (fun {W₁ W₂} f => hcompat N f (h.hom 1)))
      invFun := fun g => (unitEquiv _).symm
        ((SheafOfModules.unitHomEquiv N g).eval (op (T)))
      left_inv := fun h => by
        have hfrom : hT.from (T) = 𝟙 _ :=
          hT.hom_ext _ _
        have hev : (PresheafOfModules.sectionsMk
            (fun W => N.val.map (hT.from W.unop).op (h.hom 1))
            (fun {W₁ W₂} f => hcompat N f (h.hom 1))).eval
            (op (T)) = h.hom 1 := by
          show N.val.map (hT.from (T)).op (h.hom 1) = h.hom 1
          rw [hfrom]
          show N.val.map (𝟙 (op T)) (h.hom 1) = h.hom 1
          exact Stacks.PresheafOfModules.map_id_apply N.val (op T) (h.hom 1)
        show (unitEquiv _).symm
            ((SheafOfModules.unitHomEquiv N ((SheafOfModules.unitHomEquiv N).symm _)).eval
              (op (T))) = h
        rw [Equiv.apply_symm_apply, hev]
        exact (unitEquiv _).symm_apply_apply h
      right_inv := fun g => by
        apply (SheafOfModules.unitHomEquiv N).injective
        rw [Equiv.apply_symm_apply]
        apply PresheafOfModules.sections_ext
        intro W
        show N.val.map (hT.from W.unop).op
            (((unitEquiv _).symm
              ((SheafOfModules.unitHomEquiv N g).eval (op (T)))).hom 1) =
          (SheafOfModules.unitHomEquiv N g).eval W
        have h1 : ((unitEquiv _).symm
            ((SheafOfModules.unitHomEquiv N g).eval (op (T)))).hom 1 =
            (SheafOfModules.unitHomEquiv N g).eval (op (T)) :=
          (unitEquiv _).right_inv _
        rw [h1]
        show N.val.map (hT.from W.unop).op
            ((SheafOfModules.unitHomEquiv N g).val (op (T))) =
          (SheafOfModules.unitHomEquiv N g).val W
        rw [SheafOfModules.unitHomEquiv_apply_coe, SheafOfModules.unitHomEquiv_apply_coe]
        have hnat2 : (g.val.app W)
              (((SheafOfModules.unit R).val.map (hT.from W.unop).op) (1 : R.obj.obj (op (T)))) =
            (N.val.map (hT.from W.unop).op) ((g.val.app (op T)) (1 : R.obj.obj (op (T)))) := by
          have h := LinearMap.congr_fun
            (congrArg ModuleCat.Hom.hom (g.val.naturality
              (hT.from W.unop).op))
            (1 : R.obj.obj (op (T)))
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
          exact h
        rw [← hnat2]
        show (ConcreteCategory.hom (g.val.app W))
            (((SheafOfModules.unit R).val.map (hT.from W.unop).op)
              (1 : R.obj.obj (op (T)))) =
          (ConcreteCategory.hom (g.val.app W)) (1 : R.obj.obj W)
        congr 1
        exact PresheafOfModules.unit_map_one R.obj (hT.from W.unop).op }
  have nat {N₁ N₂ : SheafOfModules.{1} R} (h : ModuleCat.of (R.obj.obj (op T)) (R.obj.obj (op T)) ⟶ evalT.obj N₁)
      (g : N₁ ⟶ N₂) : Φ N₂ (h ≫ evalT.map g) = Φ N₁ h ≫ g := by
    have hkey : Φ N₂ (h ≫ evalT.map g) = (SheafOfModules.unitHomEquiv N₂).symm
        (SheafOfModules.sectionsMap g
          (PresheafOfModules.sectionsMk
            (fun W => N₁.val.map (hT.from W.unop).op (h.hom 1))
            (fun {W₁ W₂} f => hcompat N₁ f (h.hom 1)))) := by
      apply (SheafOfModules.unitHomEquiv N₂).injective
      show (SheafOfModules.unitHomEquiv N₂) ((SheafOfModules.unitHomEquiv N₂).symm
          (PresheafOfModules.sectionsMk
            (fun W => N₂.val.map (hT.from W.unop).op
              ((h ≫ evalT.map g).hom 1))
            (fun {W₁ W₂} f => hcompat N₂ f ((h ≫ evalT.map g).hom 1)))) =
        (SheafOfModules.unitHomEquiv N₂) ((SheafOfModules.unitHomEquiv N₂).symm
          (SheafOfModules.sectionsMap g
            (PresheafOfModules.sectionsMk
              (fun W => N₁.val.map (hT.from W.unop).op (h.hom 1))
              (fun {W₁ W₂} f => hcompat N₁ f (h.hom 1)))))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      apply PresheafOfModules.sections_ext
      intro W
      show N₂.val.map (hT.from W.unop).op
          (g.val.app (op (T)) (h.hom 1)) =
        g.val.app W (N₁.val.map (hT.from W.unop).op (h.hom 1))
      exact (LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (g.val.naturality
          (hT.from W.unop).op)) (h.hom 1)).symm
    rw [hkey]
    exact (SheafOfModules.unitHomEquiv_symm_comp _ g).symm
  let e (N : SheafOfModules.{1} R) : (F.obj (ModuleCat.of (R.obj.obj (op T)) (R.obj.obj (op T))) ⟶ N) ≃
      (SheafOfModules.unit R ⟶ N) :=
    (adj.homEquiv _ N).trans (Φ N)
  have enat {N₁ N₂ : SheafOfModules.{1} R}
      (f : F.obj (ModuleCat.of (R.obj.obj (op T)) (R.obj.obj (op T))) ⟶ N₁) (g : N₁ ⟶ N₂) :
      e N₂ (f ≫ g) = e N₁ f ≫ g := by
    show Φ N₂ (adj.homEquiv _ N₂ (f ≫ g)) = Φ N₁ (adj.homEquiv _ N₁ f) ≫ g
    rw [adj.homEquiv_naturality_right]
    exact nat _ g
  let u := (e (SheafOfModules.unit R)).symm (𝟙 _)
  let v := e (F.obj (ModuleCat.of (R.obj.obj (op T)) (R.obj.obj (op T)))) (𝟙 _)
  have hv : v ≫ u = 𝟙 _ := by
    change e _ (𝟙 _) ≫ u = _
    rw [← enat, Category.id_comp]
    exact (e _).apply_symm_apply _
  refine ⟨u, v, ?_, hv⟩
  apply (e _).injective
  rw [enat, show e _ u = 𝟙 _ from (e _).apply_symm_apply _, Category.id_comp]

/-- The scalar extension of the complex numbers at a scheme chart is its ring. -/
def frameLocalMF_unit_isoAt {J : Type} (A : J → Scheme) (j : J) [Algebra ℂ Γ(A j, ⊤)] :
    (frameLocalMF Γ(A j, ⊤)).obj (ModuleCat.of ℂ ℂ) ≅
      ModuleCat.of Γ(A j, ⊤) Γ(A j, ⊤) := by
  let MF₁ := frameLocalMF Γ(A j, ⊤)
  refine ⟨ModuleCat.ofHom
    { toFun := TensorProduct.rid ℂ Γ(A j, ⊤)
      map_add' := (TensorProduct.rid ℂ Γ(A j, ⊤)).map_add
      map_smul' := by
        intro s x
        induction x using TensorProduct.inductionOn with
        | tmul γ' c =>
          simp only [TensorProduct.rid_tmul, TensorProduct.smul_tmul', smul_eq_mul,
            Algebra.smul_def, RingHom.id_apply]
          ring
        | add x y hx hy => simp [map_add, mul_add, hx, hy] },
    ModuleCat.ofHom
    { toFun := fun γ => γ ⊗ₜ[ℂ] (1 : ℂ)
      map_add' := by intro γ₁ γ₂; simp [TensorProduct.add_tmul]
      map_smul' := by
        intro s γ
        simp [TensorProduct.smul_tmul', smul_eq_mul] }, ?_, ?_⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul γ' c =>
      show (fun γ => γ ⊗ₜ[ℂ] (1 : ℂ))
          (TensorProduct.rid ℂ Γ(A j, ⊤) (γ' ⊗ₜ[ℂ] c)) = γ' ⊗ₜ[ℂ] c
      simp only [TensorProduct.rid_tmul, Algebra.smul_def]
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    | add x y hx hy =>
      simp only [ModuleCat.comp_apply, map_add] at hx hy ⊢
      rw [hx, hy]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro γ
    show TensorProduct.rid ℂ Γ(A j, ⊤) (γ ⊗ₜ[ℂ] (1 : ℂ)) = γ
    simp


/-- A family of coordinate isomorphisms compatible with vector space maps and a pair of coactions transfers along a counit which is invertible on the objects in question. -/
theorem frameLocalTensorTransport
    {C D S A E : Type*} [Category* C] [Category* D] [Category* S] [Category* A] [Category* E]
    (U : D ⥤ S) (F : A ⥤ S) (V : S ⥤ A) (adj : F ⊣ V)
    (T : S ⥤ E) (P : D ⥤ E) (t : ∀ Y, T.obj (U.obj Y) ≅ P.obj Y)
    (ht : ∀ {Y Y'} (f : Y ⟶ Y'), T.map (U.map f) ≫ (t Y').hom = (t Y).hom ≫ P.map f)
    (MF : C ⥤ A) (N : C ⥤ D) (R : C ⥤ C)
    (H : C) (X : D) (Δ : H ⟶ R.obj H) (γ : X ⟶ N.obj H)
    (d : ∀ Z, R.obj Z ⟶ R.obj (R.obj Z)) (δ : ∀ Z, N.obj Z ⟶ N.obj (R.obj Z))
    [IsIso (adj.counit.app (U.obj X))] [∀ Z, IsIso (adj.counit.app (U.obj (N.obj Z)))]
    (mX : V.obj (U.obj X) ≅ MF.obj H)
    (m : ∀ Z, V.obj (U.obj (N.obj Z)) ≅ MF.obj (R.obj Z))
    (hn : ∀ {Z W} (g : Z ⟶ W), V.map (U.map (N.map g)) ≫ (m W).hom =
      (m Z).hom ≫ MF.map (R.map g))
    (hc : V.map (U.map γ) ≫ (m H).hom = mX.hom ≫ MF.map Δ)
    (hd : ∀ Z, V.map (U.map (δ Z)) ≫ (m (R.obj Z)).hom = (m Z).hom ≫ MF.map (d Z)) :
    let G := MF ⋙ F ⋙ T
    ∃ (b : G.obj H ≅ P.obj X) (e : R ⋙ G ≅ N ⋙ P),
      b.hom ≫ P.map γ = G.map Δ ≫ e.hom.app H ∧
      ∀ Z, e.hom.app Z ≫ P.map (δ Z) = G.map (d Z) ≫ e.hom.app (R.obj Z) := by
  let G := MF ⋙ F ⋙ T
  let a (Y : D) (Z : C) [IsIso (adj.counit.app (U.obj Y))]
      (q : V.obj (U.obj Y) ≅ MF.obj Z) : G.obj Z ≅ P.obj Y :=
    T.mapIso (F.mapIso q.symm ≪≫ asIso (adj.counit.app (U.obj Y))) ≪≫ t Y
  have nat {Y Y' : D} {Z Z' : C} [IsIso (adj.counit.app (U.obj Y))]
      [IsIso (adj.counit.app (U.obj Y'))] (q : V.obj (U.obj Y) ≅ MF.obj Z)
      (q' : V.obj (U.obj Y') ≅ MF.obj Z') (f : Y ⟶ Y') (g : Z ⟶ Z')
      (h : V.map (U.map f) ≫ q'.hom = q.hom ≫ MF.map g) :
      G.map g ≫ (a Y' Z' q').hom = (a Y Z q).hom ≫ P.map f := by
    have eq : MF.map g ≫ q'.inv = q.inv ≫ V.map (U.map f) := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have he := adj.counit.naturality (U.map f)
    change F.map (V.map (U.map f)) ≫ _ = _ ≫ U.map f at he
    change T.map (F.map (MF.map g)) ≫ T.map (F.map q'.inv ≫ adj.counit.app (U.obj Y')) ≫
      (t Y').hom = (T.map (F.map q.inv ≫ adj.counit.app (U.obj Y)) ≫ (t Y).hom) ≫ P.map f
    rw [Category.assoc, ← ht, ← Category.assoc, ← Category.assoc, ← T.map_comp, ← T.map_comp,
      ← Category.assoc, ← F.map_comp, eq, F.map_comp, Category.assoc, he, Category.assoc]
  let e : R ⋙ G ≅ N ⋙ P := NatIso.ofComponents
    (fun Z => a (N.obj Z) (R.obj Z) (m Z))
    (fun {Z W} g => nat (m Z) (m W) (N.map g) (R.map g) (hn g))
  exact ⟨a X H mX,e,(nat mX (m H) γ Δ hc).symm,
    fun Z => (nat (m Z) (m (R.obj Z)) (δ Z) (d Z) (hd Z)).symm⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- At a regular chart the evaluated atlas module and its vector space tensors identify with scalar extensions, naturally and compatibly with the two coaction maps. -/
theorem frameLocalTensorEvaluation
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C} {O : Sheaf J RingCat.{1}}
    {I : Type*} {V : I → C} {X : SheafOfModules.{1} O}
    (D : FrameChartAlgebraData ℂ V X) (n : FrameChartTensorData D) (j : I)
    {S0 : RingCat.{1}} (ιZc : S0 →+* O.obj.obj (op (V j)))
    (A : CommRingCat.{0}) [Algebra ℂ A] (e0 : S0 ≃+* A)
    (bAlg : D.B j ≃ₐ[ℂ] D.H ⊗[ℂ] A)
    (hb1 : ∀ c, bAlg (D.scalar j (ιZc c)) = 1 ⊗ₜ[ℂ] e0 c)
    (hbθ : ∀ x, Algebra.TensorProduct.map (AlgHom.id ℂ D.H) bAlg.toAlgHom (D.θ j x) =
      (TensorProduct.assoc ℂ D.H D.H A) (Algebra.TensorProduct.map
        (Bialgebra.comulAlgHom ℂ D.H) (AlgHom.id ℂ _) (bAlg x))) :
    let Q := SheafOfModules.evaluation O (op (V j)) ⋙ ModuleCat.restrictScalars ιZc
    let MF := frameLocalMF A ⋙ ModuleCat.uliftFunctor.{1,0} A ⋙
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e0).functor
    let R := tensorRight (ModuleCat.of ℂ D.H)
    let Δ := Coalgebra.comul (R := ℂ) (A := D.H)
    ∃ (mX : Q.obj X ≅ MF.obj (ModuleCat.of ℂ D.H))
      (m : ∀ Z, Q.obj (n.N.obj Z) ≅ MF.obj (R.obj Z)),
      (∀ {Z W} (g : Z ⟶ W), Q.map (n.N.map g) ≫ (m W).hom = (m Z).hom ≫ MF.map (R.map g)) ∧
      Q.map n.coact ≫ (m (ModuleCat.of ℂ D.H)).hom = mX.hom ≫ MF.map (ModuleCat.ofHom Δ) ∧
      ∀ Z, Q.map (n.δ.app Z) ≫ (m (R.obj Z)).hom =
        (m Z).hom ≫ MF.map (ModuleCat.ofHom ((TensorProduct.assoc ℂ Z D.H D.H).symm.toLinearMap ∘ₗ
          Δ.lTensor Z)) := by
  intro Q MF R Δ
  letI : Module S0 ↥(Q.obj X) := (Q.obj X).isModule
  letI : Module S0 ↥(MF.obj (ModuleCat.of ℂ D.H)) := (MF.obj (ModuleCat.of ℂ D.H)).isModule
  let mXlin : ↥(Q.obj X) ≃ₗ[S0] ↥(MF.obj (ModuleCat.of ℂ D.H)) :=
      { toFun := fun x => ULift.up (TensorProduct.comm ℂ D.H A (bAlg (D.E j x)))
        map_add' := fun x₁ x₂ => by simp only [map_add] <;> rfl
        map_smul' := by
          intro s x
          have hx : D.E j (s • x) = D.scalar j (ιZc s) * D.E j x :=
            D.smul j (ιZc s) x
          show ULift.up (TensorProduct.comm ℂ D.H A (bAlg (D.E j (s • x)))) =
            ULift.up (e0 s • TensorProduct.comm ℂ D.H A (bAlg (D.E j x)))
          rw [hx, map_mul, hb1 s]
          exact congrArg ULift.up (tensorComm_map_one_mul (e0 s) (bAlg (D.E j x)))
        invFun := fun y => (D.E j).symm
          (bAlg.symm ((TensorProduct.comm ℂ D.H A).symm (ULift.down (α := A ⊗[ℂ] D.H) y)))
        left_inv := fun x => by
          show (D.E j).symm (bAlg.symm ((TensorProduct.comm ℂ D.H A).symm
            (TensorProduct.comm ℂ D.H A (bAlg (D.E j x))))) = x
          simp only [LinearEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
            AddEquiv.symm_apply_apply]
        right_inv := fun y => by
          show ULift.up (TensorProduct.comm ℂ D.H A (bAlg (D.E j
            ((D.E j).symm (bAlg.symm ((TensorProduct.comm ℂ D.H A).symm
              (ULift.down (α := A ⊗[ℂ] D.H) y))))))) = y
          rw [show ((D.E j).symm (bAlg.symm ((TensorProduct.comm ℂ D.H A).symm
              (ULift.down (α := A ⊗[ℂ] D.H) y)))) = (D.E j).symm
            (bAlg.symm ((TensorProduct.comm ℂ D.H A).symm
              (ULift.down (α := A ⊗[ℂ] D.H) y))) from rfl]
          simp only [AddEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
            LinearEquiv.apply_symm_apply, ULift.up_down] }
  let mX' : ModuleCat.of S0 ↥(Q.obj X) ≅
      ModuleCat.of S0 ↥(MF.obj (ModuleCat.of ℂ D.H)) :=
    LinearEquiv.toModuleIso mXlin
  let mX : Q.obj X ≅ MF.obj (ModuleCat.of ℂ D.H) := mX'
  let mlin (Z : ModuleCat.{0} ℂ) :
      ↥(Q.obj (n.N.obj Z)) ≃ₗ[S0] ↥(MF.obj (R.obj Z)) :=
    { toFun := fun x => ULift.up (TensorProduct.comm ℂ (Z ⊗[ℂ] D.H) A
        ((TensorProduct.assoc ℂ Z D.H A).symm
          (TensorProduct.map LinearMap.id bAlg.toLinearMap (n.e Z j x))))
      map_add' := by intro x y; simp only [map_add]; rfl
      map_smul' := by
        intro s x
        have hx := n.smul j (ιZc s) (LinearMap.mulLeft ℂ (D.scalar j (ιZc s)))
          (D.smul j (ιZc s)) Z x
        exact congrArg ULift.up ((congrArg (fun y : Z ⊗[ℂ] D.B j =>
          TensorProduct.comm ℂ (Z ⊗[ℂ] D.H) A
            ((TensorProduct.assoc ℂ Z D.H A).symm
              (TensorProduct.map LinearMap.id bAlg.toLinearMap y))) hx).trans
                (tensorCommAssoc_map_mulLeft bAlg (hb1 s) (n.e Z j x)))
      invFun := fun y => (n.e Z j).symm (TensorProduct.map LinearMap.id bAlg.symm.toLinearMap
        ((TensorProduct.assoc ℂ Z D.H A)
          ((TensorProduct.comm ℂ (Z ⊗[ℂ] D.H) A).symm
            (ULift.down (α := A ⊗[ℂ] (Z ⊗[ℂ] D.H)) y))))
      left_inv := fun x => (congrArg (n.e Z j).symm
        (tensorMapAssocComm_inv_left bAlg (n.e Z j x))).trans ((n.e Z j).symm_apply_apply x)
      right_inv := by
        intro y
        simp only [AddEquiv.apply_symm_apply]
        exact congrArg ULift.up (tensorCommAssocMap_inv_right (Z := Z) bAlg (ULift.down y)) }
  let m (Z : ModuleCat.{0} ℂ) : Q.obj (n.N.obj Z) ≅ MF.obj (R.obj Z) :=
    LinearEquiv.toModuleIso (mlin Z)
  have htheta : ∀ y, TensorProduct.map LinearMap.id bAlg.toLinearMap (D.θ j y) =
      TensorProduct.assoc ℂ D.H D.H A
        (TensorProduct.map (Bialgebra.comulAlgHom ℂ D.H).toLinearMap LinearMap.id (bAlg y)) :=
    hbθ
  refine ⟨mX,m,?_,?_,?_⟩
  · intro Z W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg ULift.up ((congrArg (fun y : W ⊗[ℂ] D.B j =>
      TensorProduct.comm ℂ (W ⊗[ℂ] D.H) A
        ((TensorProduct.assoc ℂ W D.H A).symm
          (TensorProduct.map LinearMap.id bAlg.toLinearMap y))) (n.map Z W f j x)).trans
            (tensorCommAssoc_map_rTensor bAlg f.hom (n.e Z j x)))
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg ULift.up ((congrArg (fun y : D.H ⊗[ℂ] D.B j =>
      TensorProduct.comm ℂ (D.H ⊗[ℂ] D.H) A
        ((TensorProduct.assoc ℂ D.H D.H A).symm
          (TensorProduct.map LinearMap.id bAlg.toLinearMap y))) (n.coact_app j x)).trans
            (tensorCommAssoc_map_comul (D.θ j) bAlg htheta (D.E j x)))
  · intro Z
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply congrArg ULift.up
    change TensorProduct.comm ℂ ((Z ⊗[ℂ] D.H) ⊗[ℂ] D.H) A
        ((TensorProduct.assoc ℂ (Z ⊗[ℂ] D.H) D.H A).symm
          (TensorProduct.map LinearMap.id bAlg.toLinearMap
            (n.e (R.obj Z) j ((n.δ.app Z).val.app (op (V j)) x)))) =
      TensorProduct.map LinearMap.id
          ((TensorProduct.assoc ℂ Z D.H D.H).symm.toLinearMap ∘ₗ Δ.lTensor Z)
          (TensorProduct.comm ℂ (Z ⊗[ℂ] D.H) A
            ((TensorProduct.assoc ℂ Z D.H A).symm
              (TensorProduct.map LinearMap.id bAlg.toLinearMap (n.e Z j x))))
    rw [n.δ_app]
    induction n.e Z j x using TensorProduct.inductionOn with
    | tmul z y => exact tensorCommAssocAssoc_map_comul (D.θ j) bAlg htheta z y
    | add x y hx hy => simp only [map_add,hx,hy]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- For an affine atlas, a regular tensor description on sections of one affine étale chart induces natural sheaf isomorphisms after pullback to that chart, compatible with the coaction and comultiplication. -/
theorem frameLocalTensorComparison
    {M : StackOver (Spec (CommRingCat.of ℂ))} (hM : IsDeligneMumford M.X)
    (p : SmoothAtlas M.X.toSchPseudofunctor) (hp : IsRepresentableWith affineOverTest p.map)
    {J : Type} (A : J → Scheme.{0}) [∀ j, IsAffine (A j)]
    (v : ∀ j, StackInGroupoids.Hom (schemeStack (A j)) M.X)
    (hv : ∀ j, IsRepresentableWith (HoldsViaSome @Etale) (v j)) (j : J) :
    let V (j : J) : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor :=
      ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (A j), v j, hv j⟩
    let O := structureSheafCommRing M.X.toSchPseudofunctor
    let X : SheafOfModules.{1} (ringCatSheaf O) := (Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism p.map hM (schemeStack_isDeligneMumford p.U))).obj
      (𝟙_ (DifferentialStackModules (schemeStack p.U)))
    ∀ (D : FrameChartAlgebraData (R := ringCatSheaf O) ℂ V X) (n : FrameChartTensorData D),
      (∀ Z, ∃ B : Type, Nonempty ((∐ fun _ : B => X) ≅ n.N.obj Z)) →
      (∃ (_ : Algebra ℂ Γ(A j, ⊤)) (r : O.obj.obj (op (V j)) ≃+* Γ(A j, ⊤))
        (b : D.B j ≃ₐ[ℂ] D.H ⊗[ℂ] Γ(A j, ⊤)),
        (∀ c, b (D.scalar j c) = 1 ⊗ₜ[ℂ] r c) ∧
        ∀ x, Algebra.TensorProduct.map (AlgHom.id ℂ D.H) b.toAlgHom (D.θ j x) =
          (TensorProduct.assoc ℂ D.H D.H Γ(A j, ⊤)) (Algebra.TensorProduct.map
            (Bialgebra.comulAlgHom ℂ D.H) (AlgHom.id ℂ _) (b x))) →
      let P := Sheaf.modulePullback.{1} O
        (structureSheafCommRing (schemeStack (A j)).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (v j) hM (schemeStack_isDeligneMumford (A j)))
      let R := tensorRight (ModuleCat.of ℂ D.H)
      let Δ := Coalgebra.comul (R := ℂ) (A := D.H)
      ∃ (G : ModuleCat.{0} ℂ ⥤ DifferentialStackModules (schemeStack (A j)))
        (_ : PreservesColimitsOfSize.{1,1} G)
        (_ : G.obj (ModuleCat.of ℂ ℂ) ≅ 𝟙_ (DifferentialStackModules (schemeStack (A j))))
        (b : G.obj (ModuleCat.of ℂ D.H) ≅ P.obj X) (e : R ⋙ G ≅ n.N ⋙ P),
        b.hom ≫ P.map n.coact = G.map (ModuleCat.ofHom Δ) ≫ e.hom.app (ModuleCat.of ℂ D.H) ∧
        ∀ Z : ModuleCat.{0} ℂ, e.hom.app Z ≫ P.map (n.δ.app Z) =
          G.map (ModuleCat.ofHom ((TensorProduct.assoc ℂ Z D.H D.H).symm.toLinearMap ∘ₗ
            Δ.lTensor Z)) ≫ e.hom.app (R.obj Z) := by
  intro V O X D n hcop hreg P R Δ
  obtain ⟨algΓ, r, bAlg, hb1, hbθ⟩ := hreg
  letI := algΓ
  -- Slice abbreviations.
  let Zc : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor := V j
  let R' := (structureSheaf M.X.toSchPseudofunctor).over Zc
  let Rsl := (ringCatSheaf O).over Zc
  let α : R' ⟶ Rsl := CategoryTheory.InducedCategory.Hom.mk
    (Functor.whiskerLeft (Over.forget Zc).op ((structureSheafComparison M.X).symm.hom).hom)
  have hαiso : IsIso α := by
    refine ⟨⟨CategoryTheory.InducedCategory.Hom.mk
      (Functor.whiskerLeft (Over.forget Zc).op
        ((structureSheafComparison M.X).symm.inv).hom), ?_, ?_⟩⟩
    · ext W x
      exact ConcreteCategory.congr_hom
        (congrArg (fun f => f.hom.app (op (unop W).left))
          (structureSheafComparison M.X).inv_hom_id) x
    · ext W x
      exact ConcreteCategory.congr_hom
        (congrArg (fun f => f.hom.app (op (unop W).left))
          (structureSheafComparison M.X).hom_inv_id) x
  haveI := hαiso
  let S0 := R'.obj.obj (op (Over.mk (𝟙 Zc)))
  let adj := associatedSheafAdjunction R' Over.mkIdTerminal
  let F := associatedSheafFunctor R' Over.mkIdTerminal
  let eval' : SheafOfModules.{1} R' ⥤ ModuleCat.{1} S0 := SheafOfModules.evaluation R' (op (Over.mk (𝟙 Zc)))
  let ιZc : (structureSheaf M.X.toSchPseudofunctor).obj.obj (op Zc) ≃+* O.obj.obj (op Zc) :=
    RingEquiv.ofBijective
      (asIso (((structureSheafComparison M.X).symm.hom).hom.app (op Zc))).hom.hom
      (ConcreteCategory.bijective_of_isIso _)
  let e0 : S0 ≃+* Γ(A j, ⊤) := ιZc.trans r
  let MF₁ : ModuleCat.{0} ℂ ⥤ ModuleCat.{0} Γ(A j, ⊤) := frameLocalMF Γ(A j, ⊤)
  have hMF₁tmul : ∀ {Z W : ModuleCat.{0} ℂ} (f : Z ⟶ W) (γ : Γ(A j, ⊤)) (z : Z),
      (MF₁.map f).hom (γ ⊗ₜ[ℂ] z) = γ ⊗ₜ[ℂ] (f.hom z) :=
    fun f γ z => TensorProduct.map_tmul LinearMap.id f.hom γ z
  let MF : ModuleCat.{0} ℂ ⥤ ModuleCat.{1} S0 :=
    MF₁ ⋙
      ModuleCat.uliftFunctor.{1,0} Γ(A j, ⊤) ⋙
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e0).functor
  let rF := SheafOfModules.restrictScalars (asIso α).symm.hom
  let rF' := SheafOfModules.restrictScalars α
  let NC := normalChartSliceModules hM Zc
  let G : ModuleCat.{0} ℂ ⥤ DifferentialStackModules (schemeStack (A j)) :=
    MF ⋙ F ⋙ rF ⋙ NC
  let overF := SheafOfModules.overFunctor.{1} (ringCatSheaf O) Zc
  let eΓ : Γ(A j, ⊤) ≃ₗ[ℂ] ↥((ModuleCat.restrictScalars (algebraMap ℂ Γ(A j, ⊤))).obj
        (ModuleCat.of Γ(A j, ⊤) Γ(A j, ⊤))) :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c γ =>
        (Algebra.smul_def c γ).trans
          ((smul_eq_mul (algebraMap ℂ Γ(A j, ⊤) c) γ).symm.trans
            (ModuleCat.restrictScalars.smul_def (algebraMap ℂ Γ(A j, ⊤))
              (M := ModuleCat.of Γ(A j, ⊤) Γ(A j, ⊤)) c γ).symm) }
  let isoMF1 : MF₁ ≅ ModuleCat.extendScalars (algebraMap ℂ Γ(A j, ⊤)) :=
    NatIso.ofComponents (fun Z =>
      { hom := ModuleCat.ofHom
          { toFun := TensorProduct.congr eΓ (LinearEquiv.refl ℂ Z)
            map_add' := by simp [map_add]
            map_smul' := by
              intro γ x
              induction x using TensorProduct.inductionOn with
              | tmul γ' z =>
                simp [eΓ, TensorProduct.congr_tmul, TensorProduct.smul_tmul']
              | add x y hx hy => simp only [map_add, smul_add, hx, hy] }
        inv := ModuleCat.ofHom
          { toFun := (TensorProduct.congr eΓ (LinearEquiv.refl ℂ Z)).symm
            map_add' := by simp [map_add]
            map_smul' := by
              intro γ x
              induction x using TensorProduct.inductionOn with
              | tmul γ' z =>
                simp [eΓ, TensorProduct.congr_tmul, TensorProduct.smul_tmul']
              | add x y hx hy => simp only [map_add, smul_add, hx, hy] }
        hom_inv_id := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          induction x using TensorProduct.inductionOn with
          | tmul γ' z =>
            show (TensorProduct.congr eΓ (LinearEquiv.refl ℂ Z)).symm
                ((TensorProduct.congr eΓ (LinearEquiv.refl ℂ Z)) (γ' ⊗ₜ[ℂ] z)) =
              γ' ⊗ₜ[ℂ] z
            simp [TensorProduct.congr_tmul]
          | add x y hx hy =>
            simp only [ModuleCat.comp_apply, map_add] at hx hy ⊢
            rw [hx, hy]
        inv_hom_id := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          induction x using TensorProduct.inductionOn with
          | tmul γ' z =>
            show (TensorProduct.congr eΓ (LinearEquiv.refl ℂ Z))
                ((TensorProduct.congr eΓ (LinearEquiv.refl ℂ Z)).symm (γ' ⊗ₜ[ℂ] z)) =
              γ' ⊗ₜ[ℂ] z
            simp [TensorProduct.congr_tmul]
          | add x y hx hy =>
            simp only [ModuleCat.comp_apply, map_add] at hx hy ⊢
            rw [hx, hy] }) (by
      intro Z W f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul γ' z =>
        show (TensorProduct.congr eΓ (LinearEquiv.refl ℂ W)) (γ' ⊗ₜ[ℂ] (f.hom z)) =
          (ModuleCat.extendScalars (algebraMap ℂ Γ(A j, ⊤))).map f
            ((TensorProduct.congr eΓ (LinearEquiv.refl ℂ Z)) (γ' ⊗ₜ[ℂ] z))
        simp [TensorProduct.congr_tmul, ModuleCat.ExtendScalars.map_tmul]
      | add x y hx hy =>
        simp only [ModuleCat.comp_apply, map_add] at hx hy ⊢
        rw [hx, hy])
  have hMF1pres : PreservesColimitsOfSize.{1,1} MF₁ :=
    preservesColimits_of_natIso isoMF1.symm
  -- The pullback is restriction to the slice followed by chart transport.
  obtain ⟨sP⟩ := etaleSchemeChartPullbackSliceIsoGeneral hM (v j) (hv j)
  have hZcaff : IsAffineEtaleObject Zc := ⟨A j, inferInstance, ⟨Iso.refl _⟩⟩
  have hXqc : X.IsQuasicoherent :=
    affine_moduleDirectImage_isQuasicoherent p.map hM _ hp _
      (inferInstanceAs (SheafOfModules.unit
        (ringCatSheaf (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor))).IsQuasicoherent)
  -- Adjunction unit iso on the slice, from affinity of the chart.
  haveI : IsIso adj.unit :=
    affineSlice_associatedSheaf_unit_isIso M.X hM Zc hZcaff
  haveI : F.Faithful := adj.fullyFaithfulLOfIsIsoUnit.faithful
  haveI : F.Full := adj.fullyFaithfulLOfIsIsoUnit.full
  -- Counit iso for the transported chart sheaf X.
  let XF := rF'.obj (overF.obj X)
  have hcounitX : IsIso (adj.counit.app XF) := by
    have hpres : Nonempty XF.Presentation := by
      haveI := hXqc
      haveI := etaleSite_hasPullbacks M.X.toSchPseudofunctor
      haveI := etaleSite_hasBinaryProducts M.X hM
      have hqc : XF.IsQuasicoherent :=
        isQuasicoherent_restrictScalars_of_iso (asIso α)
          (SheafOfModules.isQuasicoherent_over X Zc)
      exact affineSlice_qcoh_presentation M.X hM Zc hZcaff XF hqc
    exact associatedSheafAdjunction_counit_app_isIso_of_presentation R' Over.mkIdTerminal hpres
  -- G preserves colimits.
  have hMFpres : PreservesColimitsOfSize.{1,1} MF := by
    have hu : PreservesColimitsOfSize.{1,1} (ModuleCat.uliftFunctor.{1,0} Γ(A j, ⊤)) := by
      have h1 : (forget₂ (ModuleCat.{0} Γ(A j, ⊤)) AddCommGrpCat.{0}).IsLeftAdjoint :=
        Stacks.AlgebraicGeometry.ProEtale.isLeftAdjoint_forget₂_moduleCat.{0,0} Γ(A j, ⊤)
      let e : ModuleCat.uliftFunctor.{1,0} Γ(A j, ⊤) ⋙
            forget₂ (ModuleCat.{1} Γ(A j, ⊤)) AddCommGrpCat.{1} ≅
          forget₂ (ModuleCat.{0} Γ(A j, ⊤)) AddCommGrpCat.{0} ⋙
            AddCommGrpCat.uliftFunctor.{1,0} := Iso.refl _
      have h2 : PreservesColimitsOfSize.{1,1}
          (ModuleCat.uliftFunctor.{1,0} Γ(A j, ⊤) ⋙
            forget₂ (ModuleCat.{1} Γ(A j, ⊤)) AddCommGrpCat.{1}) :=
        preservesColimits_of_natIso e.symm
      have h3 : ReflectsColimitsOfSize.{1,1}
          (forget₂ (ModuleCat.{1} Γ(A j, ⊤)) AddCommGrpCat.{1}) :=
        { reflectsColimitsOfShape := fun {_} _ => inferInstance }
      exact preservesColimits_of_reflects_of_preserves
        (ModuleCat.uliftFunctor.{1,0} Γ(A j, ⊤))
        (forget₂ (ModuleCat.{1} Γ(A j, ⊤)) AddCommGrpCat.{1})
    haveI := hu
    haveI := hMF1pres
    show PreservesColimitsOfSize.{1,1}
      (MF₁ ⋙
        ModuleCat.uliftFunctor.{1,0} Γ(A j, ⊤) ⋙
        (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e0).functor)
    infer_instance
  have hGpres : PreservesColimitsOfSize.{1,1} G := by
    haveI := hMFpres
    haveI : F.IsLeftAdjoint := adj.isLeftAdjoint
    haveI : PreservesColimitsOfSize.{1,1} rF := by infer_instance
    haveI := normalChartSliceModules_isEquivalence_general hM Zc
    show PreservesColimitsOfSize.{1,1} (MF ⋙ F ⋙ rF ⋙ NC)
    infer_instance
  -- Unit isomorphisms for the scalar-extension steps.
  have step1 : MF₁.obj (ModuleCat.of ℂ ℂ) ≅ ModuleCat.of Γ(A j, ⊤) Γ(A j, ⊤) :=
    frameLocalMF_unit_isoAt A j
  have step2 : (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e0).functor.obj
        ((ModuleCat.uliftFunctor.{1,0} Γ(A j, ⊤)).obj
          (ModuleCat.of Γ(A j, ⊤) Γ(A j, ⊤))) ≅ ModuleCat.of S0 S0 := by
    rw [ModuleCat.restrictScalarsEquivalenceOfRingEquiv_functor, ModuleCat.uliftFunctor_obj]
    letI : Module S0 (ULift.{1} Γ(A j, ⊤)) :=
      (ULift.ringEquiv.symm.toRingHom.comp e0.toRingHom).toModule
    exact LinearEquiv.toModuleIso
      { __ := (ULift.ringEquiv.trans e0.symm : ULift.{1} Γ(A j, ⊤) ≃+* S0)
        map_smul' := by
          intro s x
          obtain ⟨γ⟩ := x
          show e0.symm (e0 s * γ) = s * e0.symm γ
          rw [map_mul, RingEquiv.symm_apply_apply] }
  -- Unit for the associated sheaf functor, by Yoneda through sections.
  have step3 : F.obj (ModuleCat.of S0 S0) ≅ SheafOfModules.unit R' :=
    associatedSheafFunctor_obj_of_iso_unit R' Over.mkIdTerminal
  obtain ⟨step4⟩ := restrictScalars_unit_of_iso (asIso α).symm
  -- Unit for chart transport.
  have step5 : SheafOfModules.unit
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace Zc.V).toSchPseudofunctor)) ≅
      NC.obj (SheafOfModules.unit Rsl) := by
    let Jt := (etaleTopology M.X.toSchPseudofunctor).over Zc
    let K := etaleTopology (ofAlgSpace Zc.V).toSchPseudofunctor
    letI := sliceChartDense hM Zc
    let t : ringCatSheaf (structureSheafCommRing (ofAlgSpace Zc.V).toSchPseudofunctor) ⟶
        ((sliceChartFunctor hM Zc).sheafPushforwardContinuous RingCat.{1} K Jt).obj
          (ringCatSheaf ((structureSheafCommRing M.X.toSchPseudofunctor).over Zc)) :=
      (sheafCompose K (forget₂ CommRingCat RingCat.{1})).map
        (normalChartSliceStructureIso hM Zc).inv
    haveI : IsIso t := by
      dsimp [t]
      infer_instance
    haveI : IsIso (SheafOfModules.unitToPushforwardObjUnit t) :=
      Stacks.SheafOfModules.isIso_unitToPushforwardObjUnit
        (J := K) (K := Jt) (Fun := sliceChartFunctor hM Zc)
        (S := ringCatSheaf (structureSheafCommRing (ofAlgSpace Zc.V).toSchPseudofunctor))
        (Rg := ringCatSheaf ((structureSheafCommRing M.X.toSchPseudofunctor).over Zc)) t
    change SheafOfModules.unit
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace Zc.V).toSchPseudofunctor)) ≅
      (SheafOfModules.pushforward.{1} t).obj
        (SheafOfModules.unit
          (ringCatSheaf ((structureSheafCommRing M.X.toSchPseudofunctor).over Zc)))
    exact asIso (SheafOfModules.unitToPushforwardObjUnit t)
  have hGunit : G.obj (ModuleCat.of ℂ ℂ) ≅
      𝟙_ (DifferentialStackModules (schemeStack (A j))) :=
    NC.mapIso (rF.mapIso (F.mapIso
      ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv e0).functor.mapIso
        ((ModuleCat.uliftFunctor.{1,0} Γ(A j, ⊤)).mapIso step1) ≪≫ step2) ≪≫ step3)
      ≪≫ step4) ≪≫ step5.symm
  -- Transport from the slice back to the chart pullback.
  let U := overF ⋙ rF'
  let T := rF ⋙ NC
  have hcN (Z : ModuleCat.{0} ℂ) : IsIso (adj.counit.app (U.obj (n.N.obj Z))) := by
    obtain ⟨I,⟨eI⟩⟩ := hcop Z
    have hq := frameCoproductQuasicoherent hXqc I eI
    haveI := etaleSite_hasPullbacks M.X.toSchPseudofunctor
    haveI := etaleSite_hasBinaryProducts M.X hM
    have hqc : (U.obj (n.N.obj Z)).IsQuasicoherent :=
      isQuasicoherent_restrictScalars_of_iso (asIso α)
        (SheafOfModules.isQuasicoherent_over (n.N.obj Z) Zc)
    exact associatedSheafAdjunction_counit_app_isIso_of_presentation R' Over.mkIdTerminal
      (affineSlice_qcoh_presentation M.X hM Zc hZcaff _ hqc)
  have hx : IsIso (adj.counit.app (U.obj X)) := hcounitX
  let iso : U ⋙ T ≅ P :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft overF
      (Stacks.SheafOfModules.RestrictScalars.equivalence α).unitIso.symm) NC ≪≫ sP.symm
  obtain ⟨mX,m,hn,hc,hd⟩ := frameLocalTensorEvaluation D n j (S0 := S0)
    ιZc.toRingHom Γ(A j, ⊤) e0 bAlg (fun c => hb1 (ιZc c)) hbθ
  refine ⟨G,hGpres,hGunit,frameLocalTensorTransport U F eval' adj T P iso.app
    (fun {_ _} f => iso.hom.naturality f) MF n.N R
    (ModuleCat.of ℂ D.H) X (ModuleCat.ofHom Δ) n.coact
    (fun Z => ModuleCat.ofHom ((TensorProduct.assoc ℂ Z D.H D.H).symm.toLinearMap ∘ₗ
      Δ.lTensor Z)) n.δ.app mX m hn hc hd⟩

end HodgeAtoms
