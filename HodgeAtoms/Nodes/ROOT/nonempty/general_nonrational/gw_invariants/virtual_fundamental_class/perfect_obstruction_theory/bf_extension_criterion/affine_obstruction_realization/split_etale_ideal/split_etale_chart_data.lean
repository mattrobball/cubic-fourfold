module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.comparisonIdeal
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.square_zero_etale_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.square_zero_etale_locally_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.Concepts.EtaleNilpotentThickeningMapLift
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_covering_for_fu
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.f_u_representable_eval
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseShortExact
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.PullbackTensorProduct
import StacksFrontier.AlgebraicGeometry.Topologies.Etale.SmallAffineEtaleBaseChange

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)


/-- The inclusion of the trivial square-zero thickening followed by the
projection is the identity. Step of `split_square_zero_etale_ideal`. -/
theorem splitEtale_comp_projection
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) (J : ModuleCat.{u} R)
    [Module (MulOpposite R) J] [IsCentralScalar R J] :
    (eU.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom)) ≫
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R J)) ≫ eU.inv) = 𝟙 U := by
  have hcomp : CommRingCat.ofHom (TrivSqZeroExt.inlHom R J) ≫
      CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom = 𝟙 R := by
    ext r
    rfl
  rw [Category.assoc, ← Category.assoc
    (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom)),
    ← Spec.map_comp, hcomp]
  refine (congrArg (fun f => eU.hom ≫ f ≫ eU.inv) (Spec.map_id R)).trans ?_
  erw [Category.id_comp]
  exact eU.hom_inv_id

/-- The trivial square-zero extension of an affine scheme is a square-zero
thickening. Step of `split_square_zero_etale_ideal`. -/
theorem splitEtale_isSquareZero
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) (J : ModuleCat.{u} R)
    [Module (MulOpposite R) J] [IsCentralScalar R J] :
    HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
      (eU.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom)) := by
  have hsurj : Function.Surjective
      (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom) := by
    intro r
    exact ⟨TrivSqZeroExt.inl r, by simp⟩
  haveI : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  have hker2 : (eU.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom)).ker ^ 2 = 0 := by
    rw [Scheme.Hom.ker_comp_of_isIso, Scheme.Hom.ker_Spec_map, ← Scheme.IdealSheafData.ofIdealTop_pow]
    have hker : RingHom.ker (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom).hom ^ 2 = ⊥ := by
      rw [pow_two, eq_bot_iff, Ideal.mul_le]
      intro x hx y hy
      rw [RingHom.mem_ker] at hx hy
      have hx0 : x = TrivSqZeroExt.inr x.snd := by
        apply TrivSqZeroExt.ext
        · exact hx
        · rfl
      have hy0 : y = TrivSqZeroExt.inr y.snd := by
        apply TrivSqZeroExt.ext
        · exact hy
        · rfl
      rw [hx0, hy0]
      simp
    have hI : (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (TrivSqZeroExt R J))).inv.hom
        (RingHom.ker (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom).hom)) ^ 2 = ⊥ := by
      rw [← Ideal.map_pow, hker, Ideal.map_bot]
    rw [hI]
    simp
  exact ⟨inferInstance, hker2⟩

/-- Chart pullback data for the split thickening: for an affine étale chart
`A` over `U`, the pullback `A'` of `A` along the retraction `ρ` is affine,
the section `c : A → A'` is a square-zero thickening forming a pullback
square over `i`, and global sections of `A'` are the tensor product of
global sections. Step of `split_square_zero_etale_ideal`. -/
theorem splitEtale_chart_data
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) (J : ModuleCat.{u} R)
    [Module (MulOpposite R) J] [IsCentralScalar R J]
    (A : U.Etale) (hA : IsAffine A.left) :
    ∃ (A' : Scheme.{u}) (_ : IsAffine A') (c : A.left ⟶ A')
      (q : A' ⟶ Spec (CommRingCat.of (TrivSqZeroExt R J))),
      IsPullback c A.hom q
        (eU.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom)) ∧
      HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening c ∧
      Etale q ∧
      (letI : Algebra Γ(U, ⊤) Γ(A.left, ⊤) := A.hom.appTop.hom.toAlgebra
       letI : Algebra Γ(U, ⊤) Γ(Spec (CommRingCat.of (TrivSqZeroExt R J)), ⊤) :=
         (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R J)) ≫ eU.inv).appTop.hom.toAlgebra
       ∃ γ : Γ(A.left, ⊤) ⊗[Γ(U, ⊤)] Γ(Spec (CommRingCat.of (TrivSqZeroExt R J)), ⊤) ≃+* Γ(A', ⊤),
         ∀ b x, c.appTop.hom (γ (b ⊗ₜ[Γ(U, ⊤)] x)) =
           Mul.mul b (A.hom.appTop.hom
             ((eU.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom)).appTop.hom x))) := by
  have hρ : (eU.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom)) ≫
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R J)) ≫ eU.inv) = 𝟙 U :=
    splitEtale_comp_projection R U eU J
  obtain ⟨hci, hsq⟩ := splitEtale_isSquareZero R U eU J
  let ρ : Spec (CommRingCat.of (TrivSqZeroExt R J)) ⟶ U :=
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R J)) ≫ eU.inv
  let i : U ⟶ Spec (CommRingCat.of (TrivSqZeroExt R J)) :=
    eU.hom ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R J).toRingHom)
  have hρi : i ≫ ρ = 𝟙 U := hρ
  haveI := hA
  haveI : IsAffine U := ⟨by
    refine ⟨Spec.map eU.hom.appTop ≫ (Spec R).isoSpec.inv ≫ eU.inv, ?_, ?_⟩
    · calc U.toSpecΓ ≫ Spec.map eU.hom.appTop ≫ (Spec R).isoSpec.inv ≫ eU.inv
          = (U.toSpecΓ ≫ Spec.map eU.hom.appTop) ≫ (Spec R).isoSpec.inv ≫ eU.inv := by
            rw [← Category.assoc, ← Category.assoc]
        _ = (eU.hom ≫ (Spec R).toSpecΓ) ≫ (Spec R).isoSpec.inv ≫ eU.inv := by
            rw [← Scheme.toSpecΓ_naturality]
        _ = eU.hom ≫ eU.inv := by simp [Scheme.toSpecΓ_isoSpec_inv]
        _ = 𝟙 U := eU.hom_inv_id
    · calc (Spec.map eU.hom.appTop ≫ (Spec R).isoSpec.inv ≫ eU.inv) ≫ U.toSpecΓ
          = Spec.map eU.hom.appTop ≫ (Spec R).isoSpec.inv ≫ (eU.inv ≫ U.toSpecΓ) := by
            rw [Category.assoc, Category.assoc]
        _ = Spec.map eU.hom.appTop ≫ (Spec R).isoSpec.inv ≫
            ((Spec R).toSpecΓ ≫ Spec.map eU.inv.appTop) := by
            rw [Scheme.toSpecΓ_naturality]
        _ = Spec.map eU.hom.appTop ≫ Spec.map eU.inv.appTop := by
            simp [Scheme.isoSpec_inv_toSpecΓ]
        _ = 𝟙 (Spec Γ(U, ⊤)) := by
            simp [← Spec.map_comp, ← Scheme.Hom.comp_appTop]⟩
  haveI : IsAffineHom ρ := by
    show IsAffineHom (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R J)) ≫ eU.inv)
    infer_instance
  let c : A.left ⟶ pullback A.hom ρ :=
    pullback.lift (𝟙 A.left) (A.hom ≫ i) (by simp [hρi])
  have hc_fst : c ≫ pullback.fst _ _ = 𝟙 A.left := pullback.lift_fst _ _ _
  have hc_snd : c ≫ pullback.snd _ _ = A.hom ≫ i := pullback.lift_snd _ _ _
  have hc_pull : IsPullback c A.hom (pullback.snd A.hom ρ) i := by
    let e1 : A.left ≅ pullback (pullback.snd A.hom ρ) i :=
      { hom := pullback.lift c A.hom hc_snd
        inv := pullback.fst _ _ ≫ pullback.fst _ _
        hom_inv_id := by simp [Category.assoc, hc_fst]
        inv_hom_id := by
          have key1 : (pullback.fst (pullback.snd A.hom ρ) i ≫ pullback.fst A.hom ρ) ≫ A.hom =
              pullback.snd (pullback.snd A.hom ρ) i := by
            calc (pullback.fst (pullback.snd A.hom ρ) i ≫ pullback.fst A.hom ρ) ≫ A.hom
                = pullback.fst (pullback.snd A.hom ρ) i ≫ pullback.snd A.hom ρ ≫ ρ := by
                  rw [Category.assoc, pullback.condition]
              _ = pullback.snd (pullback.snd A.hom ρ) i ≫ i ≫ ρ := by
                  rw [pullback.condition_assoc]
              _ = pullback.snd (pullback.snd A.hom ρ) i := by
                  rw [hρi, Category.comp_id]
          apply pullback.hom_ext
          · calc ((pullback.fst (pullback.snd A.hom ρ) i ≫ pullback.fst A.hom ρ) ≫
                  pullback.lift c A.hom hc_snd) ≫ pullback.fst (pullback.snd A.hom ρ) i
                = (pullback.fst (pullback.snd A.hom ρ) i ≫ pullback.fst A.hom ρ) ≫ c := by
                  rw [Category.assoc, pullback.lift_fst]
              _ = pullback.fst (pullback.snd A.hom ρ) i := by
                  apply pullback.hom_ext
                  · rw [Category.assoc, hc_fst]
                    exact Category.comp_id _
                  · calc ((pullback.fst (pullback.snd A.hom ρ) i ≫ pullback.fst A.hom ρ) ≫ c) ≫
                          pullback.snd A.hom ρ
                        = (pullback.fst (pullback.snd A.hom ρ) i ≫ pullback.fst A.hom ρ) ≫
                            (A.hom ≫ i) := by
                          rw [Category.assoc, hc_snd]
                      _ = pullback.fst (pullback.snd A.hom ρ) i ≫ pullback.snd A.hom ρ := by
                          rw [← Category.assoc, key1, pullback.condition]
              _ = (𝟙 (pullback (pullback.snd A.hom ρ) i)) ≫
                  pullback.fst (pullback.snd A.hom ρ) i := by
                  rw [Category.id_comp]
          · calc ((pullback.fst (pullback.snd A.hom ρ) i ≫ pullback.fst A.hom ρ) ≫
                  pullback.lift c A.hom hc_snd) ≫ pullback.snd (pullback.snd A.hom ρ) i
                = (pullback.fst (pullback.snd A.hom ρ) i ≫ pullback.fst A.hom ρ) ≫ A.hom := by
                  rw [Category.assoc, pullback.lift_snd]
              _ = pullback.snd (pullback.snd A.hom ρ) i := key1
              _ = (𝟙 (pullback (pullback.snd A.hom ρ) i)) ≫
                  pullback.snd (pullback.snd A.hom ρ) i := by
                  rw [Category.id_comp] }
    exact (IsPullback.of_hasPullback (pullback.snd A.hom ρ) i).of_iso' e1 (Iso.refl _)
      (Iso.refl _) (Iso.refl _)
      (by show pullback.lift c A.hom hc_snd ≫ pullback.fst (pullback.snd A.hom ρ) i =
          c ≫ (Iso.refl _).hom; simp [pullback.lift_fst])
      (by show pullback.lift c A.hom hc_snd ≫ pullback.snd (pullback.snd A.hom ρ) i =
          A.hom ≫ (Iso.refl _).hom; simp [pullback.lift_snd])
      (by simp) (by simp)
  refine ⟨pullback A.hom ρ, ?_, c, pullback.snd _ _, hc_pull, ?_, ?_, ?_⟩
  · haveI : IsAffine ((𝟭 Scheme).obj A.left) := hA
    exact Stacks.AlgebraicGeometry.isAffine_of_isPullback_of_isAffineHom
      (IsPullback.of_hasPullback A.hom ρ).flip
  · exact ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback hc_pull.flip hci,
      Stacks.Thickenings.ker_pow_eq_bot_of_isPullback hc_pull hci hsq⟩
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback A.hom ρ) inferInstance
  · refine ⟨Stacks.AlgebraicGeometry.tensorProductΓEquivOfIsPullback
      (IsPullback.of_hasPullback A.hom ρ), fun b x => ?_⟩
    rw [Stacks.AlgebraicGeometry.tensorProductΓEquivOfIsPullback_tmul, map_mul]
    congr 1
    · calc c.appTop.hom ((pullback.fst A.hom ρ).appTop.hom b)
          = ((c ≫ pullback.fst A.hom ρ).appTop).hom b := by
            rw [Scheme.Hom.comp_appTop]; rfl
        _ = b := by rw [hc_fst]; simp
    · calc c.appTop.hom ((pullback.snd A.hom ρ).appTop.hom x)
          = ((c ≫ pullback.snd A.hom ρ).appTop).hom x := by
            rw [Scheme.Hom.comp_appTop]; rfl
        _ = ((A.hom ≫ i).appTop).hom x := by rw [hc_snd]
        _ = A.hom.appTop.hom (i.appTop.hom x) := by
            rw [Scheme.Hom.comp_appTop]; rfl

end HodgeAtoms.Stack
