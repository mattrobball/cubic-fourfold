module

public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_arrow.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_sequence
public import HodgeAtoms.Nodes.Concepts.is_moving_euler_correction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_sequence.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_sum_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_sum_pullback
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.split_sequence
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.index_stabilize
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_etale
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_diagonal_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_quasi_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_etale
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_alt_clopen_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_projective_bundle_euler_api.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv
import StacksFrontier.RingTheory.LocalCohomology.LocalizationTriangle.CechExact
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Flat
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans ZeroObject

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

/-- Twist by the character lines and sum three lists of bundles after
extension by zero to the common character group. -/
theorem bigJFixed_bundle_sum (X : AffineEquivariantDMStack ℂ 1)
    (Z : StackOver (Spec (CommRingCat.of ℂ))) (hZ : IsDeligneMumford Z.X)
    (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base)
    (p : StackInGroupoids.Hom (stackActionQuotient T(ℂ,1) X.stack X.action).X Z.X)
    {I : Type} (l : List I) (hl : l.Nodup) (hall : ∀ j, j ∈ l)
    (C : I → StackFiniteLocallyFreeModule Z.X) (d : I → ℕ)
    (hd : ∀ j y, ∀ u : y.base, ((C j).pullback y).rank u = d j)
    (a : I → Fin 1 →₀ ℤ) (ha : Function.Injective a) (han : ∀ j, a j ≠ 0)
    (c : I → ULift.{0} (Fin 1) →₀ ℤ)
    (hc : ∀ j, Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
      (-(a j)) = c j)
    (m n : List (Fin 1 →₀ ℤ)) (hm : m.Nodup) (hn : n.Nodup) (hm0 : 0 ∉ m) (hn0 : 0 ∉ n)
    (E : {b // b ∈ m} → StackFiniteLocallyFreeModule Z.X)
    (B : {b // b ∈ n} → StackFiniteLocallyFreeModule Z.X)
    (e : {b // b ∈ m} → ℕ) (r : {b // b ∈ n} → ℕ)
    (he : ∀ j y, ∀ u : y.base, ((E j).pullback y).rank u = e j)
    (hr : ∀ j y, ∀ u : y.base, ((B j).pullback y).rank u = r j)
    (hs : ∀ b : Fin 1 →₀ ℤ, b ≠ 0 →
      let z := fun _ : Fin 1 →₀ ℤ => stackFiniteLocallyFree_zero Z.X
      let A' := stackFiniteLocallyFree_toEtale (Function.extend a C z b)
      let E' := stackFiniteLocallyFree_toEtale (Function.extend Subtype.val E z b)
      let B' := stackFiniteLocallyFree_toEtale (Function.extend Subtype.val B z b)
      ∃ (f : A' ⟶ E') (g : E' ⟶ B') (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact) :
    bigJFixedMovingSequence X p l C d c (movingWeightBundle X p m E)
      (movingWeightBundle X p n B) (m.attach.map e).sum (n.attach.map r).sum := by
  classical
  let z : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule Z.X :=
    fun _ => stackFiniteLocallyFree_zero Z.X
  have hp : Nonempty (StackPoints Z.X) := ⟨StackPoints.ofObj x.fiber t⟩
  let L0 : List (Fin 1 →₀ ℤ) := (l.map a ++ m ++ n).eraseDups
  have hL0nodup : L0.Nodup := List.nodup_eraseDups
  have hL0mem : ∀ b, b ∈ L0 ↔ b ∈ l.map a ∨ b ∈ m ∨ b ∈ n := by
    intro b
    simp only [L0, List.mem_eraseDups, List.mem_append, or_assoc]
  have hL0ne : ∀ b ∈ L0, b ≠ 0 := by
    intro b hb
    rw [hL0mem] at hb
    rcases hb with (h | h | h)
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
      exact han j
    · exact fun hb0 => hm0 (hb0 ▸ h)
    · exact fun hb0 => hn0 (hb0 ▸ h)
  have hzeroRank : ∀ (y : Z.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (((stackFiniteLocallyFree_zero Z.X).pullback y).rank t) = 0 :=
    fun y t => (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp
      (stackFiniteLocallyFree_zero_pullback_obj_isZero y) t
  have hCext : ∀ b, ∀ y : Z.X.toSchPseudofunctor.CoGrothendieck, ∀ t : y.base,
      ((Function.extend a C z b).pullback y).rank t = Function.extend a d 0 b := by
    intro b y t
    by_cases hb : b ∈ Set.range a
    · obtain ⟨j, rfl⟩ := hb
      simp only [ha.extend_apply]
      exact hd j y t
    · rw [Function.extend_apply' _ _ _ hb, Function.extend_apply' _ _ _ hb]
      exact hzeroRank y t
  have hEext : ∀ b, ∀ y : Z.X.toSchPseudofunctor.CoGrothendieck, ∀ t : y.base,
      ((Function.extend Subtype.val E z b).pullback y).rank t =
        Function.extend Subtype.val e 0 b := by
    intro b y t
    by_cases hb : b ∈ Set.range (Subtype.val : {b // b ∈ m} → Fin 1 →₀ ℤ)
    · obtain ⟨j, rfl⟩ := hb
      simp only [Subtype.val_injective.extend_apply]
      exact he j y t
    · rw [Function.extend_apply' _ _ _ hb, Function.extend_apply' _ _ _ hb]
      exact hzeroRank y t
  have hBext : ∀ b, ∀ y : Z.X.toSchPseudofunctor.CoGrothendieck, ∀ t : y.base,
      ((Function.extend Subtype.val B z b).pullback y).rank t =
        Function.extend Subtype.val r 0 b := by
    intro b y t
    by_cases hb : b ∈ Set.range (Subtype.val : {b // b ∈ n} → Fin 1 →₀ ℤ)
    · obtain ⟨j, rfl⟩ := hb
      simp only [Subtype.val_injective.extend_apply]
      exact hr j y t
    · rw [Function.extend_apply' _ _ _ hb, Function.extend_apply' _ _ _ hb]
      exact hzeroRank y t
  have hrankb : ∀ b, b ≠ 0 → Function.extend Subtype.val e 0 b =
      Function.extend a d 0 b + Function.extend Subtype.val r 0 b := by
    intro b hb
    obtain ⟨f, g, w, hex⟩ := hs b hb
    exact bigJFixed_rank_eq_add_of_shortExact_of_point Z hZ hp _ _ _
      _ _ _ (hCext b) (hEext b) (hBext b) f g w hex
  have hsum_m : (m.attach.map e).sum =
      ∑ b ∈ m.toFinset, Function.extend Subtype.val e 0 b := by
    have h1 : (m.attach.map e).sum = ∑ j ∈ m.attach.toFinset, e j :=
      (List.sum_toFinset e (List.nodup_attach.mpr hm)).symm
    have himg : m.attach.toFinset.image Subtype.val = m.toFinset := by
      rw [← List.toFinset_map]
      congr 1
      simp
    rw [h1, ← himg, Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
    apply Finset.sum_congr rfl
    intro j _
    exact (Subtype.val_injective.extend_apply e 0 j).symm
  have hsum_n : (n.attach.map r).sum =
      ∑ b ∈ n.toFinset, Function.extend Subtype.val r 0 b := by
    have h1 : (n.attach.map r).sum = ∑ j ∈ n.attach.toFinset, r j :=
      (List.sum_toFinset r (List.nodup_attach.mpr hn)).symm
    have himg : n.attach.toFinset.image Subtype.val = n.toFinset := by
      rw [← List.toFinset_map]
      congr 1
      simp
    rw [h1, ← himg, Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
    apply Finset.sum_congr rfl
    intro j _
    exact (Subtype.val_injective.extend_apply r 0 j).symm
  have hsum_l : (l.map d).sum =
      ∑ b ∈ (l.map a).toFinset, Function.extend a d 0 b := by
    have h1 : (l.map d).sum = ∑ j ∈ l.toFinset, d j := (List.sum_toFinset d hl).symm
    have himg : l.toFinset.image a = (l.map a).toFinset := (List.toFinset_map a l).symm
    rw [h1, ← himg, Finset.sum_image (fun x _ y _ h => ha h)]
    apply Finset.sum_congr rfl
    intro j _
    exact (ha.extend_apply d 0 j).symm
  have hDb0' : ∀ b ∈ L0.toFinset, b ∉ (l.map a).toFinset →
      Function.extend a d 0 b = 0 := by
    intro b _ hb
    apply Function.extend_apply'
    rintro ⟨j, rfl⟩
    exact hb (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, hall j, rfl⟩))
  have hEb0' : ∀ b ∈ L0.toFinset, b ∉ m.toFinset →
      Function.extend Subtype.val e 0 b = 0 := by
    intro b _ hb
    apply Function.extend_apply'
    rintro ⟨j, rfl⟩
    exact hb (List.mem_toFinset.mpr j.property)
  have hRb0' : ∀ b ∈ L0.toFinset, b ∉ n.toFinset →
      Function.extend Subtype.val r 0 b = 0 := by
    intro b _ hb
    apply Function.extend_apply'
    rintro ⟨j, rfl⟩
    exact hb (List.mem_toFinset.mpr j.property)
  have hsum0_E : ∑ b ∈ L0.toFinset, Function.extend Subtype.val e 0 b =
      (m.attach.map e).sum := by
    rw [hsum_m]
    apply Eq.symm
    apply Finset.sum_subset
    · intro b hb
      rw [List.mem_toFinset] at hb ⊢
      exact (hL0mem b).mpr (Or.inr (Or.inl hb))
    · intro b hb hbnot
      exact hEb0' b hb hbnot
  have hsum0_R : ∑ b ∈ L0.toFinset, Function.extend Subtype.val r 0 b =
      (n.attach.map r).sum := by
    rw [hsum_n]
    apply Eq.symm
    apply Finset.sum_subset
    · intro b hb
      rw [List.mem_toFinset] at hb ⊢
      exact (hL0mem b).mpr (Or.inr (Or.inr hb))
    · intro b hb hbnot
      exact hRb0' b hb hbnot
  have hsum0_D : ∑ b ∈ L0.toFinset, Function.extend a d 0 b = (l.map d).sum := by
    rw [hsum_l]
    apply Eq.symm
    apply Finset.sum_subset
    · intro b hb
      rw [List.mem_toFinset] at hb ⊢
      exact (hL0mem b).mpr (Or.inl hb)
    · intro b hb hbnot
      exact hDb0' b hb hbnot
  have hrank_total : (m.attach.map e).sum = (l.map d).sum + (n.attach.map r).sum := by
    rw [← hsum0_E, ← hsum0_D, ← hsum0_R, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    exact hrankb b (hL0ne b (List.mem_toFinset.mp hb))
  have htwist : ∀ (b : Fin 1 →₀ ℤ), b ≠ 0 →
      ∀ (Ytest : StackOver (Spec (CommRingCat.of ℂ))) (hY : IsSeparatedDMFiniteType Ytest)
        (q : StackInGroupoids.Hom Ytest.X (stackActionQuotient T(ℂ,1) X.stack X.action).X),
      ∃ (f : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
            (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p
              (Function.extend a C z b))
              (stackFiniteLocallyFree_pullback
                (stackActionQuotientForget T(ℂ,1) X.stack X.action).left
                (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm
                  (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
                    (-b)))))) ⟶
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
            (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p
              (Function.extend Subtype.val E z b))
              (stackFiniteLocallyFree_pullback
                (stackActionQuotientForget T(ℂ,1) X.stack X.action).left
                (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm
                  (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
                    (-b)))))))
        (g : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
            (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p
              (Function.extend Subtype.val E z b))
              (stackFiniteLocallyFree_pullback
                (stackActionQuotientForget T(ℂ,1) X.stack X.action).left
                (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm
                  (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
                    (-b)))))) ⟶
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
            (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p
              (Function.extend Subtype.val B z b))
              (stackFiniteLocallyFree_pullback
                (stackActionQuotientForget T(ℂ,1) X.stack X.action).left
                (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm
                  (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
                    (-b)))))))
        (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact := by
    intro b hb Ytest hY q
    obtain ⟨f0, g0, w0, hex0⟩ := hs b hb
    let oblig : StackInGroupoids.Hom (stackActionQuotient T(ℂ,1) X.stack X.action).X
        (quotientStackOver T(ℂ,1).X (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))).X :=
      (stackActionQuotientForget T(ℂ,1) X.stack X.action).left
    let LineB : StackFiniteLocallyFreeModule
        (quotientStackOver T(ℂ,1).X (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))).X :=
      torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm
        (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1)) (-b))
    let r : StackInGroupoids.Hom Ytest.X Z.X := Pseudofunctor.StrongTrans.vcomp q p
    let LineY : StackFiniteLocallyFreeModule Ytest.X :=
      stackFiniteLocallyFree_pullback (Pseudofunctor.StrongTrans.vcomp q oblig) LineB
    let toCommZ : SheafOfModules.{1} (structureSheaf Z.X.toSchPseudofunctor) ⥤
        SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Z.X.toSchPseudofunctor)) :=
      SheafOfModules.restrictScalars.{1} (structureSheafComparison Z.X).hom
    let fromCommY : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Ytest.X.toSchPseudofunctor)) ⥤
        SheafOfModules.{1} (structureSheaf Ytest.X.toSchPseudofunctor) :=
      SheafOfModules.restrictScalars.{1} (structureSheafComparison Ytest.X).inv
    let toCommY : SheafOfModules.{1} (structureSheaf Ytest.X.toSchPseudofunctor) ⥤
        SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Ytest.X.toSchPseudofunctor)) :=
      SheafOfModules.restrictScalars.{1} (structureSheafComparison Ytest.X).hom
    let PB : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Z.X.toSchPseudofunctor)) ⥤
        SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Ytest.X.toSchPseudofunctor)) :=
      Sheaf.modulePullback (structureSheafCommRing Z.X.toSchPseudofunctor)
        (structureSheafCommRing Ytest.X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism r hZ hY.1)
    let Fr : SheafOfModules.{1} (structureSheaf Z.X.toSchPseudofunctor) ⥤
        SheafOfModules.{1} (structureSheaf Ytest.X.toSchPseudofunctor) :=
      toCommZ ⋙ PB ⋙ fromCommY
    haveI : toCommZ.IsEquivalence :=
      Stacks.SheafOfModules.RestrictScalars.isEquivalence _
    haveI : fromCommY.IsEquivalence :=
      Stacks.SheafOfModules.RestrictScalars.isEquivalence _
    haveI : toCommY.IsEquivalence :=
      Stacks.SheafOfModules.RestrictScalars.isEquivalence _
    haveI : PB.IsLeftAdjoint :=
      (Sheaf.modulePullbackDirectImageAdjunction.{1} _ _ _).isLeftAdjoint
    haveI : PB.Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
    have hExactEpi1 : ((ShortComplex.mk f0 g0 w0).map Fr).Exact ∧ Epi (Fr.map g0) := by
      haveI : Fr.Additive := inferInstance
      exact (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi Fr).mp
        inferInstance _ hex0
    have hMonoPB : Mono (PB.map (toCommZ.map f0)) := by
      apply CategoryTheory.Sheaf.modulePullback_mono_of_flat_cokernel _ _ _
        ((ShortComplex.mk f0 g0 w0).map toCommZ)
      · exact hex0.map_of_exact toCommZ
      · exact CategoryTheory.Sheaf.isFiniteLocallyFree_flat
          (structureSheafCommRing Z.X.toSchPseudofunctor) _
          (etaleModuleHasRank_comm_isFiniteLocallyFree hZ _ _ (hEext b))
      · exact CategoryTheory.Sheaf.isFiniteLocallyFree_flat
          (structureSheafCommRing Z.X.toSchPseudofunctor) _
          (etaleModuleHasRank_comm_isFiniteLocallyFree hZ _ _ (hBext b))
    have hMono1 : Mono (Fr.map f0) := by
      haveI := hMonoPB
      have heq : Fr.map f0 = fromCommY.map (PB.map (toCommZ.map f0)) := rfl
      rw [heq]
      infer_instance
    have hSc1 : ((ShortComplex.mk f0 g0 w0).map Fr).ShortExact :=
      { exact := hExactEpi1.1, mono_f := hMono1, epi_g := hExactEpi1.2 }
    let Lcomm : SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing Ytest.X.toSchPseudofunctor)) :=
      toCommY.obj (stackFiniteLocallyFree_toEtale LineY)
    let T : SheafOfModules.{1} (structureSheaf Ytest.X.toSchPseudofunctor) ⥤
        SheafOfModules.{1} (structureSheaf Ytest.X.toSchPseudofunctor) :=
      toCommY ⋙ MonoidalCategory.tensorLeft Lcomm ⋙ fromCommY
    have hExactEpi2 : (((ShortComplex.mk f0 g0 w0).map Fr).map T).Exact ∧
        Epi (T.map (Fr.map g0)) := by
      haveI : T.Additive := inferInstance
      exact (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi T).mp
        inferInstance _ hSc1
    have hSc1c : (((ShortComplex.mk f0 g0 w0).map Fr).map toCommY).ShortExact :=
      hSc1.map_of_exact toCommY
    have hMonoT : Mono ((MonoidalCategory.tensorLeft Lcomm).map (toCommY.map (Fr.map f0))) := by
      apply CategoryTheory.Sheaf.tensorLeft_mono_of_shortExact_flat _ _ Lcomm hSc1c
      · obtain ⟨ei⟩ := stackFiniteLocallyFree_toEtale_pullback_iso r hZ hY.1
          (Function.extend Subtype.val E z b)
        exact CategoryTheory.Sheaf.isFiniteLocallyFree_flat
          (structureSheafCommRing Ytest.X.toSchPseudofunctor) _
          ((SheafOfModules.isFiniteLocallyFree
            (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing Ytest.X.toSchPseudofunctor))).prop_of_iso
            (toCommY.mapIso ei).symm
            (etaleModuleHasRank_comm_isFiniteLocallyFree hY.1 _ _
              (fun y t => stackFiniteLocallyFree_pullback_rank r _ _ (hEext b) y t)))
      · obtain ⟨ei⟩ := stackFiniteLocallyFree_toEtale_pullback_iso r hZ hY.1
          (Function.extend Subtype.val B z b)
        exact CategoryTheory.Sheaf.isFiniteLocallyFree_flat
          (structureSheafCommRing Ytest.X.toSchPseudofunctor) _
          ((SheafOfModules.isFiniteLocallyFree
            (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing Ytest.X.toSchPseudofunctor))).prop_of_iso
            (toCommY.mapIso ei).symm
            (etaleModuleHasRank_comm_isFiniteLocallyFree hY.1 _ _
              (fun y t => stackFiniteLocallyFree_pullback_rank r _ _ (hBext b) y t)))
    have hMono2 : Mono (T.map (Fr.map f0)) := by
      haveI := hMonoT
      have heq : T.map (Fr.map f0) =
          fromCommY.map ((MonoidalCategory.tensorLeft Lcomm).map (toCommY.map (Fr.map f0))) :=
        rfl
      rw [heq]
      infer_instance
    have hSc2 : (((ShortComplex.mk f0 g0 w0).map Fr).map T).ShortExact :=
      { exact := hExactEpi2.1, mono_f := hMono2, epi_g := hExactEpi2.2 }
    have ecomp : ∀ {W' Z' Y' : StackInGroupoids.{0}} (f : W' ⟶ Z') (g : Z' ⟶ Y')
        (F : StackFiniteLocallyFreeModule Y'),
        Nonempty (stackFiniteLocallyFree_toEtale
            (stackFiniteLocallyFree_pullback f (stackFiniteLocallyFree_pullback g F)) ≅
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (f ≫ g) F)) := by
      intro W' Z' Y' f g F
      exact ⟨Iso.mk
        (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackCompIso f g F).hom)
        (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackCompIso f g F).inv)
        (by rw [← stackFiniteLocallyFree_toEtaleMap_comp,
          (stackFiniteLocallyFree_pullbackCompIso f g F).hom_inv_id,
          stackFiniteLocallyFree_toEtaleMap_id])
        (by rw [← stackFiniteLocallyFree_toEtaleMap_comp,
          (stackFiniteLocallyFree_pullbackCompIso f g F).inv_hom_id,
          stackFiniteLocallyFree_toEtaleMap_id])⟩
    have hiso : ∀ M : StackFiniteLocallyFreeModule Z.X,
        Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
            (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p M)
              (stackFiniteLocallyFree_pullback oblig LineB))) ≅
          T.obj (Fr.obj (stackFiniteLocallyFree_toEtale M))) := by
      intro M
      obtain ⟨ePB⟩ := stackFiniteLocallyFree_toEtale_pullback_iso r hZ hY.1 M
      obtain ⟨eA⟩ := stackFiniteLocallyFree_pullback_tensor_toEtale_iso' q
        (stackFiniteLocallyFree_pullback p M) (stackFiniteLocallyFree_pullback oblig LineB)
      obtain ⟨eB⟩ := ecomp q p M
      obtain ⟨eC⟩ := ecomp q oblig LineB
      obtain ⟨eD⟩ := stackFiniteLocallyFree_toEtale_tensor hY.1
        (stackFiniteLocallyFree_pullback q (stackFiniteLocallyFree_pullback p M))
        (stackFiniteLocallyFree_pullback q (stackFiniteLocallyFree_pullback oblig LineB))
      refine ⟨eA ≪≫ eD ≪≫ fromCommY.mapIso
        (TauCeti.SheafOfModules.tensorProductCongrLeft (structureSheafCommRing Ytest.X.toSchPseudofunctor) (toCommY.mapIso eB) ≪≫
          TauCeti.SheafOfModules.tensorProductCongrRight (structureSheafCommRing Ytest.X.toSchPseudofunctor) (toCommY.mapIso eC) ≪≫
          TauCeti.SheafOfModules.tensorProductComm (structureSheafCommRing Ytest.X.toSchPseudofunctor) (toCommY.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback r M))) Lcomm ≪≫
          TauCeti.SheafOfModules.tensorProductIso (structureSheafCommRing Ytest.X.toSchPseudofunctor) _ _ ≪≫
          (SheafOfModules.tensorUnderlyingIso Lcomm (toCommY.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback r M)))).symm ≪≫
          (MonoidalCategory.tensorLeft Lcomm).mapIso (toCommY.mapIso ePB.symm))⟩
    refine exists_shortExact_of_iso hSc2 (hiso _).some (hiso _).some (hiso _).some
  rw [bigJFixedMovingSequence_def]
  refine ⟨hd, hrank_total, ?_⟩
  intro Ytest hY q
  let oblig : StackInGroupoids.Hom (stackActionQuotient T(ℂ,1) X.stack X.action).X
      (quotientStackOver T(ℂ,1).X (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))).X :=
    (stackActionQuotientForget T(ℂ,1) X.stack X.action).left
  let LineOf : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule
      (quotientStackOver T(ℂ,1).X (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))).X :=
    fun b => torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm
      (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1)) (-b))
  let PA : (Fin 1 →₀ ℤ) → SheafOfModules.{1} (structureSheaf Ytest.X.toSchPseudofunctor) :=
    fun b => stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
      (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p
        (Function.extend a C z b)) (stackFiniteLocallyFree_pullback oblig (LineOf b))))
  let PE : (Fin 1 →₀ ℤ) → SheafOfModules.{1} (structureSheaf Ytest.X.toSchPseudofunctor) :=
    fun b => stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
      (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p
        (Function.extend Subtype.val E z b)) (stackFiniteLocallyFree_pullback oblig (LineOf b))))
  let PF : (Fin 1 →₀ ℤ) → SheafOfModules.{1} (structureSheaf Ytest.X.toSchPseudofunctor) :=
    fun b => stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
      (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p
        (Function.extend Subtype.val B z b)) (stackFiniteLocallyFree_pullback oblig (LineOf b))))
  let foldA : List (Fin 1 →₀ ℤ) → SheafOfModules.{1} (structureSheaf Ytest.X.toSchPseudofunctor) :=
    fun Lb => (Lb.map PA).foldr (fun X Y => X ⊞ Y) 0
  let foldE : List (Fin 1 →₀ ℤ) → SheafOfModules.{1} (structureSheaf Ytest.X.toSchPseudofunctor) :=
    fun Lb => (Lb.map PE).foldr (fun X Y => X ⊞ Y) 0
  let foldF : List (Fin 1 →₀ ℤ) → SheafOfModules.{1} (structureSheaf Ytest.X.toSchPseudofunctor) :=
    fun Lb => (Lb.map PF).foldr (fun X Y => X ⊞ Y) 0
  have ecomp2 : ∀ {W' Z' Y' : StackInGroupoids.{0}} (f : W' ⟶ Z') (g : Z' ⟶ Y')
      (F : StackFiniteLocallyFreeModule Y'),
      Nonempty (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback f (stackFiniteLocallyFree_pullback g F)) ≅
        stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (f ≫ g) F)) := by
    intro W' Z' Y' f g F
    exact ⟨Iso.mk
      (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackCompIso f g F).hom)
      (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_pullbackCompIso f g F).inv)
      (by rw [← stackFiniteLocallyFree_toEtaleMap_comp,
        (stackFiniteLocallyFree_pullbackCompIso f g F).hom_inv_id,
        stackFiniteLocallyFree_toEtaleMap_id])
      (by rw [← stackFiniteLocallyFree_toEtaleMap_comp,
        (stackFiniteLocallyFree_pullbackCompIso f g F).inv_hom_id,
        stackFiniteLocallyFree_toEtaleMap_id])⟩
  have hzPA : ∀ b, b ∉ l.map a → IsZero (PA b) := by
    intro b hb
    have hCz : Function.extend a C z b = stackFiniteLocallyFree_zero Z.X := by
      rw [Function.extend_apply' _ _ _ (by
        rintro ⟨j, rfl⟩
        exact hb (List.mem_map.mpr ⟨j, hall j, rfl⟩))]
    show IsZero (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
      (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p
        (Function.extend a C z b)) (stackFiniteLocallyFree_pullback oblig (LineOf b)))))
    rw [hCz]
    obtain ⟨eA⟩ := stackFiniteLocallyFree_pullback_tensor_toEtale_iso' q
      (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_zero Z.X))
      (stackFiniteLocallyFree_pullback oblig (LineOf b))
    obtain ⟨eD⟩ := stackFiniteLocallyFree_toEtale_tensor hY.1
      (stackFiniteLocallyFree_pullback q
        (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_zero Z.X)))
      (stackFiniteLocallyFree_pullback q (stackFiniteLocallyFree_pullback oblig (LineOf b)))
    refine IsZero.of_iso ?_ (eA ≪≫ eD)
    apply Functor.map_isZero
    refine IsZero.of_iso ?_ (TauCeti.SheafOfModules.tensorProductIso (structureSheafCommRing Ytest.X.toSchPseudofunctor) _ _)
    apply Functor.map_isZero
    have hzU : IsZero (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
        (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_zero Z.X)))) :=
      IsZero.of_iso (bigJFixed_toEtale_pullback_zero_isZero (q ≫ p)) (ecomp2 q p (stackFiniteLocallyFree_zero Z.X)).some
    have hzval : IsZero (((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison Ytest.X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
          (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_zero Z.X))))).val) :=
      (SheafOfModules.forget _).map_isZero
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Ytest.X).hom).map_isZero
          hzU)
    exact (MonoidalCategory.tensorRight _).map_isZero hzval
  have hzPE : ∀ b, b ∉ m → IsZero (PE b) := by
    intro b hb
    have hEz : Function.extend Subtype.val E z b = stackFiniteLocallyFree_zero Z.X := by
      rw [Function.extend_apply' _ _ _ (by
        rintro ⟨j, rfl⟩
        exact hb j.property)]
    show IsZero (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
      (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p
        (Function.extend Subtype.val E z b)) (stackFiniteLocallyFree_pullback oblig (LineOf b)))))
    rw [hEz]
    obtain ⟨eA⟩ := stackFiniteLocallyFree_pullback_tensor_toEtale_iso' q
      (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_zero Z.X))
      (stackFiniteLocallyFree_pullback oblig (LineOf b))
    obtain ⟨eD⟩ := stackFiniteLocallyFree_toEtale_tensor hY.1
      (stackFiniteLocallyFree_pullback q
        (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_zero Z.X)))
      (stackFiniteLocallyFree_pullback q (stackFiniteLocallyFree_pullback oblig (LineOf b)))
    refine IsZero.of_iso ?_ (eA ≪≫ eD)
    apply Functor.map_isZero
    refine IsZero.of_iso ?_ (TauCeti.SheafOfModules.tensorProductIso (structureSheafCommRing Ytest.X.toSchPseudofunctor) _ _)
    apply Functor.map_isZero
    have hzU : IsZero (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
        (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_zero Z.X)))) :=
      IsZero.of_iso (bigJFixed_toEtale_pullback_zero_isZero (q ≫ p)) (ecomp2 q p (stackFiniteLocallyFree_zero Z.X)).some
    have hzval : IsZero (((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison Ytest.X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
          (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_zero Z.X))))).val) :=
      (SheafOfModules.forget _).map_isZero
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Ytest.X).hom).map_isZero
          hzU)
    exact (MonoidalCategory.tensorRight _).map_isZero hzval
  have hzPF : ∀ b, b ∉ n → IsZero (PF b) := by
    intro b hb
    have hBz : Function.extend Subtype.val B z b = stackFiniteLocallyFree_zero Z.X := by
      rw [Function.extend_apply' _ _ _ (by
        rintro ⟨j, rfl⟩
        exact hb j.property)]
    show IsZero (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
      (stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p
        (Function.extend Subtype.val B z b)) (stackFiniteLocallyFree_pullback oblig (LineOf b)))))
    rw [hBz]
    obtain ⟨eA⟩ := stackFiniteLocallyFree_pullback_tensor_toEtale_iso' q
      (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_zero Z.X))
      (stackFiniteLocallyFree_pullback oblig (LineOf b))
    obtain ⟨eD⟩ := stackFiniteLocallyFree_toEtale_tensor hY.1
      (stackFiniteLocallyFree_pullback q
        (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_zero Z.X)))
      (stackFiniteLocallyFree_pullback q (stackFiniteLocallyFree_pullback oblig (LineOf b)))
    refine IsZero.of_iso ?_ (eA ≪≫ eD)
    apply Functor.map_isZero
    refine IsZero.of_iso ?_ (TauCeti.SheafOfModules.tensorProductIso (structureSheafCommRing Ytest.X.toSchPseudofunctor) _ _)
    apply Functor.map_isZero
    have hzU : IsZero (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
        (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_zero Z.X)))) :=
      IsZero.of_iso (bigJFixed_toEtale_pullback_zero_isZero (q ≫ p)) (ecomp2 q p (stackFiniteLocallyFree_zero Z.X)).some
    have hzval : IsZero (((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison Ytest.X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
          (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_zero Z.X))))).val) :=
      (SheafOfModules.forget _).map_isZero
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Ytest.X).hom).map_isZero
          hzU)
    exact (MonoidalCategory.tensorRight _).map_isZero hzval
  have hzIsoL : ∀ X' : SheafOfModules.{1} (structureSheaf Ytest.X.toSchPseudofunctor),
      Nonempty ((0 : SheafOfModules.{1} (structureSheaf Ytest.X.toSchPseudofunctor)) ⊞ X' ≅ X') :=
    fun X' => ⟨Iso.mk biprod.snd biprod.inr
      (by apply biprod.hom_ext <;> simp <;> exact (isZero_zero _).eq_of_tgt _ _) biprod.inr_snd⟩
  have hfold_perm : ∀ (Pb : (Fin 1 →₀ ℤ) →
        SheafOfModules.{1} (structureSheaf Ytest.X.toSchPseudofunctor))
      (L₁ L₂ : List (Fin 1 →₀ ℤ)), L₁.Perm L₂ →
      Nonempty (((L₁.map Pb).foldr (fun X Y => X ⊞ Y) 0) ≅
        ((L₂.map Pb).foldr (fun X Y => X ⊞ Y) 0)) := by
    intro Pb L₁ L₂ hperm
    induction hperm with
    | nil => exact ⟨Iso.refl _⟩
    | cons b _ ih =>
      obtain ⟨e⟩ := ih
      exact ⟨biprod.mapIso (Iso.refl _) e⟩
    | swap b c Lb =>
      exact ⟨(biprod.associator _ _ _).symm ≪≫
        biprod.mapIso (biprod.braiding _ _) (Iso.refl _) ≪≫ biprod.associator _ _ _⟩
    | trans _ _ ih1 ih2 =>
      obtain ⟨e1⟩ := ih1
      obtain ⟨e2⟩ := ih2
      exact ⟨e1 ≪≫ e2⟩
  have hfold_filter : ∀ (Pb : (Fin 1 →₀ ℤ) →
        SheafOfModules.{1} (structureSheaf Ytest.X.toSchPseudofunctor))
      (P : (Fin 1 →₀ ℤ) → Prop) [DecidablePred P] (L : List (Fin 1 →₀ ℤ)),
      (∀ b, ¬P b → IsZero (Pb b)) →
      Nonempty (((L.map Pb).foldr (fun X Y => X ⊞ Y) 0) ≅
        (((L.filter P).map Pb).foldr (fun X Y => X ⊞ Y) 0)) := by
    intro Pb P _ L hzero
    induction L with
    | nil => exact ⟨Iso.refl _⟩
    | cons b Lb ih =>
      obtain ⟨e⟩ := ih
      by_cases hb : P b
      · have hf : (b :: Lb).filter P = b :: Lb.filter P := by simp [List.filter_cons, hb]
        rw [hf]
        exact ⟨biprod.mapIso (Iso.refl _) e⟩
      · have hf : (b :: Lb).filter P = Lb.filter P := by simp [List.filter_cons, hb]
        rw [hf]
        exact ⟨biprod.mapIso (IsZero.iso (hzero b hb) (isZero_zero _)) (Iso.refl _) ≪≫
          (hzIsoL _).some ≪≫ e⟩
  have hfold_seq : ∀ Lb : List (Fin 1 →₀ ℤ), (∀ b ∈ Lb, b ≠ 0) →
      ∃ (f : foldA Lb ⟶ foldE Lb) (g : foldE Lb ⟶ foldF Lb) (w : f ≫ g = 0),
        (ShortComplex.mk f g w).ShortExact := by
    intro Lb
    induction Lb with
    | nil =>
      intro _
      exact ⟨0, 0, by simp, Stacks.LocalCohomology.shortExact_of_isZero _
        (isZero_zero _) (isZero_zero _) (isZero_zero _)⟩
    | cons b Lb ih =>
      intro hb
      obtain ⟨f1, g1, w1, h1⟩ := htwist b (hb b (by simp)) Ytest hY q
      obtain ⟨f2, g2, w2, h2⟩ := ih (fun c hc => hb c (List.mem_cons_of_mem _ hc))
      refine ⟨biprod.map f1 f2, biprod.map g1 g2, ?_, h1.biprod h2⟩
      apply biprod.hom_ext <;> simp [w1, w2]
  have iA : Nonempty (foldA L0 ≅ stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback q ((l.map (fun j =>
        stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p (C j))
          (stackFiniteLocallyFree_pullback oblig
            (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (c j))))).foldr
        stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)))) := by
    have hpermA : (L0.filter (fun b => b ∈ l.map a)).Perm (l.map a) := by
      apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ hL0nodup)
        (hl.map_on (fun x _ y _ h => ha h))).mpr
      intro b
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨(hL0mem b).mpr (Or.inl h), h⟩
    have hmapA : (l.map a).map (fun b => stackFiniteLocallyFree_tensor
          (stackFiniteLocallyFree_pullback p (Function.extend a C z b))
          (stackFiniteLocallyFree_pullback oblig (LineOf b))) =
        l.map (fun j => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p (C j))
          (stackFiniteLocallyFree_pullback oblig
            (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (c j)))) := by
      rw [List.map_map]
      congr 1
      funext j
      show stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p
            (Function.extend a C z (a j)))
          (stackFiniteLocallyFree_pullback oblig
            (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm
              (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift (Fin 1))
                (-(a j))))) =
        stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p (C j))
          (stackFiniteLocallyFree_pullback oblig
            (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (c j)))
      rw [ha.extend_apply, hc j]
    obtain ⟨e1⟩ := hfold_filter PA (fun b => b ∈ l.map a) L0 hzPA
    obtain ⟨e2⟩ := hfold_perm PA _ _ hpermA
    obtain ⟨e3⟩ := bigJFixed_fold_toEtale q (fun b => stackFiniteLocallyFree_tensor
      (stackFiniteLocallyFree_pullback p (Function.extend a C z b))
      (stackFiniteLocallyFree_pullback oblig (LineOf b))) (l.map a)
    exact ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ eqToIso (congrArg
      (fun F => stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q F))
      (congrArg (fun Lb => Lb.foldr stackFiniteLocallyFree_biprod
        (stackFiniteLocallyFree_zero _)) hmapA))⟩
  have iE : Nonempty (foldE L0 ≅ stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback q (movingWeightBundle X p m E))) := by
    have hpermE : (L0.filter (fun b => b ∈ m)).Perm m := by
      apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ hL0nodup) hm).mpr
      intro b
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨(hL0mem b).mpr (Or.inr (Or.inl h)), h⟩
    have hmapE : m.map (fun b => stackFiniteLocallyFree_tensor
          (stackFiniteLocallyFree_pullback p (Function.extend Subtype.val E z b))
          (stackFiniteLocallyFree_pullback oblig (LineOf b))) =
        m.attach.map (fun j => stackFiniteLocallyFree_tensor
          (stackFiniteLocallyFree_pullback p (E j))
          (stackFiniteLocallyFree_pullback oblig (LineOf j.val))) := by
      have h1 : m.map (fun b => stackFiniteLocallyFree_tensor
            (stackFiniteLocallyFree_pullback p (Function.extend Subtype.val E z b))
            (stackFiniteLocallyFree_pullback oblig (LineOf b))) =
          m.attach.map (fun j => ((fun b => stackFiniteLocallyFree_tensor
            (stackFiniteLocallyFree_pullback p (Function.extend Subtype.val E z b))
            (stackFiniteLocallyFree_pullback oblig (LineOf b))) j.val)) := by
        simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
      rw [h1]
      congr 1
      funext j
      show stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p
            (Function.extend Subtype.val E z j.val))
          (stackFiniteLocallyFree_pullback oblig (LineOf j.val)) =
        stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p (E j))
          (stackFiniteLocallyFree_pullback oblig (LineOf j.val))
      rw [Subtype.val_injective.extend_apply]
    obtain ⟨e1⟩ := hfold_filter PE (fun b => b ∈ m) L0 hzPE
    obtain ⟨e2⟩ := hfold_perm PE _ _ hpermE
    obtain ⟨e3⟩ := bigJFixed_fold_toEtale q (fun b => stackFiniteLocallyFree_tensor
      (stackFiniteLocallyFree_pullback p (Function.extend Subtype.val E z b))
      (stackFiniteLocallyFree_pullback oblig (LineOf b))) m
    refine ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ eqToIso (congrArg
      (fun F => stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q F))
      (congrArg (fun Lb => Lb.foldr stackFiniteLocallyFree_biprod
        (stackFiniteLocallyFree_zero _)) hmapE)) ≪≫ ?_⟩
    exact eqToIso (congrArg
      (fun F => stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q F))
      (movingWeightBundle_eq X p m E).symm)
  have iB : Nonempty (foldF L0 ≅ stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback q (movingWeightBundle X p n B))) := by
    have hpermB : (L0.filter (fun b => b ∈ n)).Perm n := by
      apply (List.perm_ext_iff_of_nodup (List.Nodup.filter _ hL0nodup) hn).mpr
      intro b
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨(hL0mem b).mpr (Or.inr (Or.inr h)), h⟩
    have hmapB : n.map (fun b => stackFiniteLocallyFree_tensor
          (stackFiniteLocallyFree_pullback p (Function.extend Subtype.val B z b))
          (stackFiniteLocallyFree_pullback oblig (LineOf b))) =
        n.attach.map (fun j => stackFiniteLocallyFree_tensor
          (stackFiniteLocallyFree_pullback p (B j))
          (stackFiniteLocallyFree_pullback oblig (LineOf j.val))) := by
      have h1 : n.map (fun b => stackFiniteLocallyFree_tensor
            (stackFiniteLocallyFree_pullback p (Function.extend Subtype.val B z b))
            (stackFiniteLocallyFree_pullback oblig (LineOf b))) =
          n.attach.map (fun j => ((fun b => stackFiniteLocallyFree_tensor
            (stackFiniteLocallyFree_pullback p (Function.extend Subtype.val B z b))
            (stackFiniteLocallyFree_pullback oblig (LineOf b))) j.val)) := by
        simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
      rw [h1]
      congr 1
      funext j
      show stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p
            (Function.extend Subtype.val B z j.val))
          (stackFiniteLocallyFree_pullback oblig (LineOf j.val)) =
        stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p (B j))
          (stackFiniteLocallyFree_pullback oblig (LineOf j.val))
      rw [Subtype.val_injective.extend_apply]
    obtain ⟨e1⟩ := hfold_filter PF (fun b => b ∈ n) L0 hzPF
    obtain ⟨e2⟩ := hfold_perm PF _ _ hpermB
    obtain ⟨e3⟩ := bigJFixed_fold_toEtale q (fun b => stackFiniteLocallyFree_tensor
      (stackFiniteLocallyFree_pullback p (Function.extend Subtype.val B z b))
      (stackFiniteLocallyFree_pullback oblig (LineOf b))) n
    refine ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ eqToIso (congrArg
      (fun F => stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q F))
      (congrArg (fun Lb => Lb.foldr stackFiniteLocallyFree_biprod
        (stackFiniteLocallyFree_zero _)) hmapB)) ≪≫ ?_⟩
    exact eqToIso (congrArg
      (fun F => stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q F))
      (movingWeightBundle_eq X p n B).symm)
  obtain ⟨fseq, gseq, wseq, hseq⟩ := hfold_seq L0 (fun b hb => hL0ne b hb)
  refine exists_shortExact_of_iso hseq ?_ ?_ ?_
  · exact iA.some.symm
  · exact iE.some.symm
  · exact iB.some.symm

end HodgeAtoms
