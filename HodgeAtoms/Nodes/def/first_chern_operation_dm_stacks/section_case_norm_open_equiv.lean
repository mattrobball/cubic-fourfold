module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Pullbacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comm_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unique_component_length_one
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.AffineDerivedSectionsEtaleLocal
import StacksFrontier.AlgebraicGeometry.RelativeProjBridge.LocalConditions
import StacksFrontier.AlgebraicGeometry.RelativeProjSituation.ChartProjBaseChange
import StacksFrontier.RingTheory.Spectrum.Prime.Specialization

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A finite morphism of schemes whose base change along an étale surjective morphism is an
isomorphism is itself an isomorphism. -/
theorem isIso_of_isFinite_of_isPullback_etale_surjective
    {X Y Y' X' : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (g : Y' ⟶ Y) [Etale g] [Surjective g]
    {p₁ : X' ⟶ X} {p₂ : X' ⟶ Y'} (hpb : IsPullback p₁ p₂ f g) [IsIso p₂] :
    IsIso f := by
  classical
  have hAff_rest : ∀ (U : Y.affineOpens), IsIso (f ∣_ U.1) := by
    intro U
    have hpreU : IsAffineOpen (f ⁻¹ᵁ U.1) := U.2.preimage f
    have hcov_all : ∀ y ∈ (U.1 : Set Y), ∃ V : Y'.affineOpens,
        V.1 ≤ g ⁻¹ᵁ U.1 ∧ y ∈ g '' (V.1 : Set Y') := by
      intro y hy
      obtain ⟨y', rfl⟩ := g.surjective y
      obtain ⟨_, ⟨Vop, hVaff, rfl⟩, hy'V, hVle⟩ :=
        Y'.isBasis_affineOpens.exists_subset_of_mem_open (show y' ∈ (g ⁻¹ᵁ U.1 : Set Y') from hy)
          (g ⁻¹ᵁ U.1).isOpen
      exact ⟨⟨Vop, hVaff⟩, hVle, ⟨y', hy'V, rfl⟩⟩
    have hg_open : ∀ V : Y'.affineOpens, IsOpen (g '' (V.1 : Set Y')) := by
      intro V
      have : Flat g := inferInstance
      have : LocallyOfFinitePresentation g := inferInstance
      rw [isOpen_iff_forall_mem_open]
      rintro y ⟨y', hy'V, rfl⟩
      obtain ⟨_, ⟨Wop0, hWaff0, rfl⟩, hgyW, -⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g y')) isOpen_univ
      let Wop : Y.Opens := Wop0
      have hWaff : IsAffineOpen Wop := hWaff0
      obtain ⟨_, ⟨Zop0, hZaff0, rfl⟩, hy'Z, hZle⟩ :=
        Y'.isBasis_affineOpens.exists_subset_of_mem_open
          (show y' ∈ (V.1 ⊓ g ⁻¹ᵁ Wop : Set Y') from ⟨hy'V, hgyW⟩) (V.1 ⊓ g ⁻¹ᵁ Wop).isOpen
      let Zop : Y'.Opens := Zop0
      have hZaff : IsAffineOpen Zop := hZaff0
      have hZ_sub : Zop ≤ g ⁻¹ᵁ Wop := hZle.trans inf_le_right
      let φ : Γ(Y, Wop) →+* Γ(Y', Zop) := (g.appLE Wop Zop hZ_sub).hom
      have hφ_flat : φ.Flat :=
        AlgebraicGeometry.Flat.flat_appLE g hWaff hZaff hZ_sub
      have hφ_fp : φ.FinitePresentation :=
        AlgebraicGeometry.LocallyOfFinitePresentation.finitePresentation_appLE g hWaff hZaff hZ_sub
      let : Algebra Γ(Y, Wop) Γ(Y', Zop) := φ.toAlgebra
      have : Module.Flat Γ(Y, Wop) Γ(Y', Zop) := hφ_flat
      have : Algebra.FinitePresentation Γ(Y, Wop) Γ(Y', Zop) :=
        RingHom.finitePresentation_algebraMap.mp hφ_fp
      have hopen_comap : IsOpenMap (PrimeSpectrum.comap φ) :=
        Stacks.primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation Γ(Y, Wop) Γ(Y', Zop)
      have hZ_img : g '' (Zop : Set Y') = Wop.ι '' (hWaff.isoSpec.inv ''
          (PrimeSpectrum.comap φ '' Set.univ)) := by
        have hcompat := Stacks.RelativeProj.isoSpec_inv_resLE (g := g) (W := Wop) (W' := Zop)
          hWaff hZaff hZ_sub
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨hWaff.isoSpec.inv (PrimeSpectrum.comap φ (hZaff.isoSpec.hom ⟨w, hw⟩)),
            ⟨PrimeSpectrum.comap φ (hZaff.isoSpec.hom ⟨w, hw⟩), ⟨_, trivial, rfl⟩, rfl⟩, ?_⟩
          have h1 := congrArg (fun k : Spec Γ(Y', Zop) ⟶ Wop.toScheme =>
            Wop.ι (k (hZaff.isoSpec.hom ⟨w, hw⟩))) hcompat
          have h2 : Wop.ι (((hZaff.isoSpec.inv ≫ g.resLE Wop Zop hZ_sub)
              (hZaff.isoSpec.hom ⟨w, hw⟩))) = g w := by
            have hw' : hZaff.isoSpec.inv (hZaff.isoSpec.hom ⟨w, hw⟩) = ⟨w, hw⟩ := by
              change (hZaff.isoSpec.hom ≫ hZaff.isoSpec.inv) ⟨w, hw⟩ = ⟨w, hw⟩
              rw [Iso.hom_inv_id]; rfl
            change (g.resLE Wop Zop hZ_sub ≫ Wop.ι)
              (hZaff.isoSpec.inv (hZaff.isoSpec.hom ⟨w, hw⟩)) = g w
            rw [hw', Scheme.Hom.resLE_comp_ι]; rfl
          rw [h2] at h1
          exact h1.symm
        · rintro ⟨_, ⟨_, ⟨p, -, rfl⟩, rfl⟩, rfl⟩
          let w : Zop.toScheme := hZaff.isoSpec.inv p
          refine ⟨w.1, w.2, ?_⟩
          have h1 := congrArg (fun k : Spec Γ(Y', Zop) ⟶ Wop.toScheme => Wop.ι (k p)) hcompat
          have h2 : Wop.ι (((hZaff.isoSpec.inv ≫ g.resLE Wop Zop hZ_sub) p)) = g w.1 := by
            change (g.resLE Wop Zop hZ_sub ≫ Wop.ι) w = g w.1
            rw [Scheme.Hom.resLE_comp_ι]; rfl
          rw [h2] at h1
          exact h1
      refine ⟨g '' (Zop : Set Y'), Set.image_mono (hZle.trans inf_le_left), ?_, ⟨y', hy'Z, rfl⟩⟩
      rw [hZ_img]
      exact Wop.ι.isOpenEmbedding.isOpenMap _
        (hWaff.isoSpec.inv.homeomorph.isOpenMap _ (hopen_comap _ isOpen_univ))
    let S_all := {V : Y'.affineOpens // V.1 ≤ g ⁻¹ᵁ U.1}
    obtain ⟨t, ht⟩ := U.2.isCompact.elim_finite_subcover
      (fun V : S_all => g '' (V.1.1 : Set Y'))
      (fun V => hg_open V.1)
      (fun y hy => by
        obtain ⟨V, hVle, hyV⟩ := hcov_all y hy
        exact Set.mem_iUnion.mpr ⟨⟨V, hVle⟩, hyV⟩)
    let ι := t
    let V : ι → Y'.Opens := fun i => i.1.1.1
    have hVaff : ∀ i : ι, IsAffineOpen (V i) := fun i => i.1.1.2
    have hVle : ∀ i : ι, V i ≤ g ⁻¹ᵁ U.1 := fun i => i.1.2
    have hcov : ∀ y ∈ U.1, ∃ i : ι, ∃ y' ∈ V i, g y' = y := by
      intro y hy
      have hy' := ht hy
      simp only [Set.mem_iUnion, exists_prop] at hy'
      obtain ⟨s, hs, y', hy's, rfl⟩ := hy'
      exact ⟨⟨s, hs⟩, y', hy's, rfl⟩
    let A := Γ(Y, U.1)
    let B := Γ(X, f ⁻¹ᵁ U.1)
    let C : ι → CommRingCat.{u} := fun i => Γ(Y', V i)
    let φ : ∀ i : ι, A →+* C i := fun i => (g.appLE U.1 (V i) (hVle i)).hom
    have hφ_flat : ∀ i : ι, (φ i).Flat := fun i =>
      AlgebraicGeometry.Flat.flat_appLE g U.2 (hVaff i) (hVle i)
    have hff : (RingHom.pi φ).FaithfullyFlat :=
      Stacks.AlgebraicGeometry.RelativeProjBridge.faithfullyFlat_pi_appLE g U.2 V hVaff hVle hcov
    let : Algebra A B := (f.app U.1).hom.toAlgebra
    let fMod : ModuleCat.of A A ⟶ ModuleCat.of A B :=
      ModuleCat.ofHom (Algebra.linearMap A B)
    have hfMod_iso : IsIso fMod := by
      refine Stacks.ModuleCat.isIso_of_isIso_extendScalars_of_faithfullyFlat_pi φ hφ_flat hff fMod ?_
      intro i
      let : Algebra A (C i) := (φ i).toAlgebra
      let g_i : (V i).toScheme ⟶ U.1.toScheme := g.resLE U.1 (V i) (hVle i)
      have hpb_i : IsIso (pullback.snd (f ∣_ U.1) g_i) := by
        let pbX' : Scheme.{u} := pullback p₂ (V i).ι
        have hIso_snd : IsIso (pullback.snd p₂ (V i).ι) :=
          (IsPullback.of_hasPullback p₂ (V i).ι).isIso_snd_of_isIso
        have hcond_f : (pullback.fst p₂ (V i).ι ≫ p₁) '' Set.univ ⊆ (f ⁻¹ᵁ U.1 : Set X) := by
          rintro _ ⟨w, -, rfl⟩
          change f (p₁ (pullback.fst p₂ (V i).ι w)) ∈ U.1
          have h1 : (pullback.fst p₂ (V i).ι ≫ p₁ ≫ f) w =
              (pullback.snd p₂ (V i).ι ≫ (V i).ι ≫ g) w := by
            rw [hpb.w, ← Category.assoc, pullback.condition, Category.assoc]
          change (pullback.fst p₂ (V i).ι ≫ p₁ ≫ f) w ∈ U.1
          rw [h1]
          exact hVle i (pullback.snd p₂ (V i).ι w).2
        let q₁ : pbX' ⟶ (f ⁻¹ᵁ U.1).toScheme :=
          IsOpenImmersion.lift (f ⁻¹ᵁ U.1).ι (pullback.fst p₂ (V i).ι ≫ p₁)
            (by simpa [Set.image_univ] using hcond_f)
        have hq₁ : q₁ ≫ (f ⁻¹ᵁ U.1).ι = pullback.fst p₂ (V i).ι ≫ p₁ :=
          IsOpenImmersion.lift_fac _ _ _
        have hsq_comm : q₁ ≫ (f ∣_ U.1) = pullback.snd p₂ (V i).ι ≫ g_i := by
          apply (cancel_mono U.1.ι).mp
          rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hq₁, Category.assoc, hpb.w,
            ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
            Scheme.Hom.resLE_comp_ι]
        have hsq_pb : IsPullback q₁ (pullback.snd p₂ (V i).ι) (f ∣_ U.1) g_i := by
          refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hsq_comm
            (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s m hm1 hm2 => ?_))
          · have h1 : (s.fst ≫ (f ⁻¹ᵁ U.1).ι) ≫ f = (s.snd ≫ (V i).ι) ≫ g := by
              rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, s.condition, Category.assoc,
                Scheme.Hom.resLE_comp_ι, ← Category.assoc]
            exact pullback.lift (hpb.lift (s.fst ≫ (f ⁻¹ᵁ U.1).ι) (s.snd ≫ (V i).ι) h1) s.snd
              (by rw [hpb.lift_snd])
          · apply (cancel_mono (f ⁻¹ᵁ U.1).ι).mp
            rw [Category.assoc, hq₁, ← Category.assoc, pullback.lift_fst, hpb.lift_fst]
          · exact pullback.lift_snd _ _ _
          · apply pullback.hom_ext
            · apply hpb.hom_ext
              · rw [Category.assoc, ← hq₁, ← Category.assoc, hm1, pullback.lift_fst, hpb.lift_fst]
              · rw [Category.assoc, pullback.condition, ← Category.assoc, hm2, pullback.lift_fst,
                  hpb.lift_snd]
            · rw [hm2, pullback.lift_snd]
        let ePB : pbX' ≅ pullback (f ∣_ U.1) g_i := hsq_pb.isoPullback
        have hfac : ePB.inv ≫ pullback.snd p₂ (V i).ι = pullback.snd (f ∣_ U.1) g_i :=
          hsq_pb.isoPullback_inv_snd
        rw [← hfac]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ ePB.isIso_inv hIso_snd
      have hf_eq : f ∣_ U.1 = hpreU.isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ U.2.isoSpec.inv := by
        have hcompat := Stacks.RelativeProj.isoSpec_inv_resLE (g := f) (W := U.1) (W' := f ⁻¹ᵁ U.1)
          U.2 hpreU le_rfl
        rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] at hcompat
        exact (Iso.inv_comp_eq hpreU.isoSpec).mp hcompat
      have hg_eq : g_i = (hVaff i).isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap A (C i))) ≫ U.2.isoSpec.inv := by
        have hcompat := Stacks.RelativeProj.isoSpec_inv_resLE (g := g) (W := U.1) (W' := V i)
          U.2 (hVaff i) (hVle i)
        exact (Iso.inv_comp_eq (hVaff i).isoSpec).mp hcompat
      let fSpec : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
      let gSpec : Spec (.of (C i)) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A (C i)))
      have hSpec_snd_iso : IsIso (pullback.snd fSpec gSpec) := by
        let ePull : pullback (f ∣_ U.1) g_i ≅ pullback fSpec gSpec :=
          pullback.congrHom hf_eq hg_eq ≪≫
            { hom := pullback.lift (pullback.fst _ _ ≫ hpreU.isoSpec.hom)
                (pullback.snd _ _ ≫ (hVaff i).isoSpec.hom)
                (by
                  apply (cancel_mono U.2.isoSpec.inv).mp
                  simpa only [Category.assoc] using pullback.condition)
              inv := pullback.lift (pullback.fst _ _ ≫ hpreU.isoSpec.inv)
                (pullback.snd _ _ ≫ (hVaff i).isoSpec.inv)
                (by
                  simp only [Category.assoc, Iso.inv_hom_id_assoc]
                  rw [pullback.condition_assoc])
              hom_inv_id := by apply pullback.hom_ext <;> simp
              inv_hom_id := by apply pullback.hom_ext <;> simp }
        have hcomm : ePull.inv ≫ pullback.snd (f ∣_ U.1) g_i ≫ (hVaff i).isoSpec.hom =
            pullback.snd fSpec gSpec := by
          dsimp [ePull]
          simp [Category.assoc]
        rw [← hcomm]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ ePull.isIso_inv
          (@IsIso.comp_isIso _ _ _ _ _ _ _ hpb_i inferInstance)
      have hAffStep : ∀ (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
          [Algebra R S] [Algebra R T],
          IsIso (pullback.snd
            (Spec.map (CommRingCat.ofHom (algebraMap R S)))
            (Spec.map (CommRingCat.ofHom (algebraMap R T)))) →
          IsIso ((ModuleCat.extendScalars (algebraMap R T)).map
            (ModuleCat.ofHom (R := R) (Algebra.linearMap R S))) := by
        intro R S T _ _ _ _ _ hSpecIso
        let inclR : T →+* S ⊗[R] T :=
          (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := T) : T →+* S ⊗[R] T)
        have hIncl_spec_iso : IsIso (Spec.map (CommRingCat.ofHom inclR)) := by
          have h := AlgebraicGeometry.pullbackSpecIso_hom_snd R S T
          have : IsIso ((pullbackSpecIso R S T).hom ≫ Spec.map (CommRingCat.ofHom inclR)) := by
            simpa [inclR, h] using hSpecIso
          exact IsIso.of_isIso_comp_left (pullbackSpecIso R S T).hom _
        have : IsIso (Scheme.Spec.map (CommRingCat.ofHom inclR).op) := hIncl_spec_iso
        have : IsIso (CommRingCat.ofHom inclR).op :=
          isIso_of_reflects_iso (CommRingCat.ofHom inclR).op Scheme.Spec
        have hIncl_ring_iso : IsIso (CommRingCat.ofHom inclR) :=
          isIso_of_op (CommRingCat.ofHom inclR)
        have hIncl_bij : Function.Bijective
            (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := T)) :=
          (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom inclR)).mp hIncl_ring_iso
        let e1 : ((ModuleCat.restrictScalars (algebraMap R T)).obj (ModuleCat.of T T)) ≃ₗ[R] T :=
          { toFun := fun t => (t : T)
            invFun := fun t => t
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun r t => by
              let t' : T := t
              change algebraMap R T r * t' = r • t'
              exact (Algebra.smul_def r t').symm }
        let eDom : ((ModuleCat.extendScalars (algebraMap R T)).obj (ModuleCat.of R R)) ≃ T :=
          (TensorProduct.congr e1 (LinearEquiv.refl R R) ≪≫ₗ TensorProduct.rid R T).toEquiv
        let eCod : ((ModuleCat.extendScalars (algebraMap R T)).obj (ModuleCat.of R S)) ≃ S ⊗[R] T :=
          (TensorProduct.congr e1 (LinearEquiv.refl R S) ≪≫ₗ TensorProduct.comm R T S).toEquiv
        have hExt_eq : ∀ t : T,
            eCod ((ModuleCat.extendScalars (algebraMap R T)).map
              (ModuleCat.ofHom (R := R) (Algebra.linearMap R S)) (eDom.symm t)) =
              Algebra.TensorProduct.includeRight t := by
          intro t
          change eCod ((ModuleCat.extendScalars (algebraMap R T)).map
            (ModuleCat.ofHom (R := R) (Algebra.linearMap R S))
            (@TensorProduct.tmul R _ _ _ _ _ (Module.compHom _ (algebraMap R T)) _ t (1 : R))) =
            1 ⊗ₜ[R] t
          rw [ModuleCat.ExtendScalars.map_tmul]
          change (algebraMap R S 1) ⊗ₜ[R] t = 1 ⊗ₜ[R] t
          rw [map_one]
        have hExt_bij : Function.Bijective ((ModuleCat.extendScalars (algebraMap R T)).map
            (ModuleCat.ofHom (R := R) (Algebra.linearMap R S))) := by
          have hcomp : (fun t : T =>
              eCod ((ModuleCat.extendScalars (algebraMap R T)).map
                (ModuleCat.ofHom (R := R) (Algebra.linearMap R S)) (eDom.symm t))) =
              Algebra.TensorProduct.includeRight := funext hExt_eq
          have h1 : Function.Bijective (fun t : T =>
              eCod ((ModuleCat.extendScalars (algebraMap R T)).map
                (ModuleCat.ofHom (R := R) (Algebra.linearMap R S)) (eDom.symm t))) :=
            hcomp.symm ▸ hIncl_bij
          have h2 : Function.Bijective (fun x =>
              eCod ((ModuleCat.extendScalars (algebraMap R T)).map
                (ModuleCat.ofHom (R := R) (Algebra.linearMap R S)) x)) :=
            (Function.Bijective.of_comp_iff _ eDom.symm.bijective).mp h1
          exact (Function.Bijective.of_comp_iff' eCod.bijective _).mp h2
        exact (ConcreteCategory.isIso_iff_bijective _).mpr hExt_bij
      exact hAffStep A B (C i) hSpec_snd_iso
    have hApp_bij : Function.Bijective (f.app U.1).hom :=
      (ConcreteCategory.isIso_iff_bijective fMod).mp hfMod_iso
    have hApp_iso : IsIso (f.app U.1) :=
      (ConcreteCategory.isIso_iff_bijective (f.app U.1)).mpr hApp_bij
    have hcompat := Stacks.RelativeProj.isoSpec_inv_resLE (g := f) (W := U.1) (W' := f ⁻¹ᵁ U.1)
      U.2 hpreU le_rfl
    rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] at hcompat
    have hf_eq : f ∣_ U.1 = hpreU.isoSpec.hom ≫ Spec.map (f.app U.1) ≫ U.2.isoSpec.inv :=
      (Iso.inv_comp_eq hpreU.isoSpec).mp hcompat
    rw [hf_eq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      (@IsIso.comp_isIso _ _ _ _ _ _ _
        (Scheme.Spec.mapIso (@asIso _ _ _ _ (f.app U.1) hApp_iso).op).isIso_hom inferInstance)
  rw [AlgebraicGeometry.isIso_iff_isIso_stalkMap]
  have hres_val : ∀ (U : Y.affineOpens) (w : (f ⁻¹ᵁ U.1).toScheme),
      ((f ∣_ U.1) w).1 = f w.1 := fun U w =>
    congrArg (fun k : (f ⁻¹ᵁ U.1).toScheme ⟶ Y => k w) (morphismRestrict_ι f U.1)
  have hf_bij : Function.Bijective f.base := by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ hx
      obtain ⟨_, ⟨Uop, hUaff, rfl⟩, hfxU, -⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x₁)) isOpen_univ
      let U : Y.affineOpens := ⟨Uop, hUaff⟩
      have hIsoU := hAff_rest U
      have hx₁ : x₁ ∈ f ⁻¹ᵁ U.1 := hfxU
      have hx₂ : x₂ ∈ f ⁻¹ᵁ U.1 := show f x₂ ∈ U.1 from hx ▸ hfxU
      have hEq : (f ∣_ U.1) ⟨x₁, hx₁⟩ = (f ∣_ U.1) ⟨x₂, hx₂⟩ :=
        Subtype.ext ((hres_val U ⟨x₁, hx₁⟩).trans (hx.trans (hres_val U ⟨x₂, hx₂⟩).symm))
      have hInj : Function.Injective (f ∣_ U.1).base :=
        (TopCat.homeoOfIso (asIso (f ∣_ U.1).base)).injective
      exact congrArg Subtype.val (hInj hEq)
    · intro y
      obtain ⟨_, ⟨Uop, hUaff, rfl⟩, hyU, -⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
      let U : Y.affineOpens := ⟨Uop, hUaff⟩
      have hIsoU := hAff_rest U
      obtain ⟨w, hw⟩ :=
        (TopCat.homeoOfIso (asIso (f ∣_ U.1).base)).surjective ⟨y, hyU⟩
      exact ⟨w.1, (hres_val U w).symm.trans (congrArg Subtype.val hw)⟩
  have hf_open : IsOpenMap f.base := by
    intro W hW
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨x, hxW, rfl⟩
    obtain ⟨_, ⟨Uop, hUaff, rfl⟩, hfxU, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
    let U : Y.affineOpens := ⟨Uop, hUaff⟩
    have hIsoU := hAff_rest U
    let WU : Set (f ⁻¹ᵁ U.1).toScheme := (f ⁻¹ᵁ U.1).ι ⁻¹' W
    have hWU : IsOpen WU := hW.preimage (f ⁻¹ᵁ U.1).ι.continuous
    have hImgOpen : IsOpen (U.1.ι '' ((f ∣_ U.1) '' WU)) :=
      U.1.ι.isOpenEmbedding.isOpenMap _
        ((TopCat.homeoOfIso (asIso (f ∣_ U.1).base)).isOpenMap _ hWU)
    refine ⟨U.1.ι '' ((f ∣_ U.1) '' WU), ?_, hImgOpen, ?_⟩
    · rintro _ ⟨_, ⟨w, hwW, rfl⟩, rfl⟩
      exact ⟨w.1, hwW, (hres_val U w).symm⟩
    · exact ⟨(f ∣_ U.1) ⟨x, hfxU⟩, ⟨⟨x, hfxU⟩, hxW, rfl⟩, hres_val U ⟨x, hfxU⟩⟩
  let eEquiv : X ≃ Y := Equiv.ofBijective f.base hf_bij
  let eHomeo : X ≃ₜ Y :=
    { toEquiv := eEquiv
      continuous_toFun := f.continuous
      continuous_invFun := by
        rw [continuous_def]
        intro U hU
        have hpre : eEquiv.symm ⁻¹' U = f.base '' U := by
          ext y
          constructor
          · intro hy
            exact ⟨eEquiv.symm y, hy, eEquiv.apply_symm_apply y⟩
          · rintro ⟨x, hx, rfl⟩
            change eEquiv.symm (eEquiv x) ∈ U
            rwa [eEquiv.symm_apply_apply]
        change IsOpen (eEquiv.symm ⁻¹' U)
        rw [hpre]
        exact hf_open U hU }
  have hBaseIso : IsIso f.base := by
    have heq : (TopCat.isoOfHomeo eHomeo).hom = f.base := by
      ext x; rfl
    rw [← heq]
    exact (TopCat.isoOfHomeo eHomeo).isIso_hom
  refine ⟨hBaseIso, ?_⟩
  intro x
  obtain ⟨_, ⟨Uop, hUaff, rfl⟩, hfxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  let U : Y.affineOpens := ⟨Uop, hUaff⟩
  have hIsoU := hAff_rest U
  let xU : (f ⁻¹ᵁ U.1).toScheme := ⟨x, hfxU⟩
  have h1 : IsIso ((f ∣_ U.1).stalkMap xU) :=
    ((AlgebraicGeometry.isIso_iff_isIso_stalkMap (f ∣_ U.1)).mp hIsoU).2 xU
  have h2 : IsIso (U.1.ι.stalkMap ((f ∣_ U.1) xU)) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := U.1.ι)).mp inferInstance).2 _
  have h3 : IsIso ((f ⁻¹ᵁ U.1).ι.stalkMap xU) :=
    ((IsOpenImmersion.iff_isIso_stalkMap (f := (f ⁻¹ᵁ U.1).ι)).mp inferInstance).2 xU
  have hcomp : IsIso (((f ∣_ U.1) ≫ U.1.ι).stalkMap xU) := by
    rw [Scheme.Hom.stalkMap_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h1
  rw [morphismRestrict_ι, Scheme.Hom.stalkMap_comp] at hcomp
  have : IsIso ((f ⁻¹ᵁ U.1).ι.stalkMap xU) := h3
  have : IsIso (f.stalkMap ((f ⁻¹ᵁ U.1).ι xU) ≫ (f ⁻¹ᵁ U.1).ι.stalkMap xU) := hcomp
  exact IsIso.of_isIso_comp_right (f.stalkMap ((f ⁻¹ᵁ U.1).ι xU)) ((f ⁻¹ᵁ U.1).ι.stalkMap xU)

/-- Over the open subset `Ω ⊆ |V₀|` covered by an étale chart `q_int|_U_s : h_{U_s} ⟶ V₀` where
the pulled-back normalization `π ∣_ U_s` is an isomorphism, the base change of `a.nu.left` along
any scheme morphism `y : h_T ⟶ V₀` whose points land in `Ω` is an isomorphism of schemes. -/
theorem section_case_norm_open_isIso_pullback
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (V₀ : IntegralClosedSubstack X)
    (a : normalizationDatum X V₀)
    (U_int : Scheme.{u})
    (q_int : StackInGroupoids.Hom (schemeStack U_int) V₀.W.toStack)
    (hq_int : IsRepresentableWith (HoldsViaSome @Etale) q_int)
    (U_tilde : Scheme.{u}) (π : U_tilde ⟶ U_int)
    (q_tilde : StackInGroupoids.Hom (schemeStack U_tilde) a.source.X)
    (hCart : IsTwoCartesian q_tilde (HodgeAtoms.schemeStackMap π) a.nu.left q_int)
    (U_s : U_int.Opens) (hIsoUs : IsIso (π ∣_ U_s))
    {T : Scheme.{u}} (y : StackInGroupoids.Hom (schemeStack T) V₀.W.toStack)
    (hy_in : ∀ t : T, dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack T y t ∈
      Set.range (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_s.toScheme
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map U_s.ι)).vcomp q_int))) :
    ∃ (R_T : SpaceRep a.nu.left y) (T' : Scheme.{u}) (eT' : yoneda.obj T' ≅ R_T.space)
      (π_T : T' ⟶ T),
      yoneda.map π_T = eT'.hom ≫ R_T.toBase ∧ IsIso π_T := by
  classical
  -- 1. Extract the finite scheme pullback `π_T : T' ⟶ T` of `a.nu.left` along `y`.
  obtain ⟨R_T, hRT_fin⟩ := a.finite.2.2 T y
  obtain ⟨T', eT', hπT_fin⟩ := (finite_presheaf_iff R_T.toBase).mp hRT_fin
  let π_T : T' ⟶ T := yoneda.preimage (eT'.hom ≫ R_T.toBase)
  have : IsFinite π_T := hπT_fin
  have hπT_eq : yoneda.map π_T = eT'.hom ≫ R_T.toBase := yoneda.map_preimage _
  -- 2. Pull back `q_Us` along `y` via `HoldsViaSome @Etale` to get an étale cover `g_T : T_s ⟶ T`.
  let q_Us : StackInGroupoids.Hom (schemeStack U_s.toScheme) V₀.W.toStack :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map U_s.ι)).vcomp q_int
  have hq_Us : IsRepresentableWith (HoldsViaSome @Etale) q_Us :=
    isRepresentableWith_etale_ofPresheafHom_vcomp U_s.ι q_int hq_int
  obtain ⟨R_s, chart_s, hchart_et⟩ := hq_Us.2.2 T y
  let T_s : Scheme.{u} := chart_s.U
  let g_T : T_s ⟶ T := yoneda.preimage (chart_s.a ≫ R_s.toBase)
  have : Etale g_T := hchart_et
  have hgT_eq : yoneda.map g_T = chart_s.a ≫ R_s.toBase := yoneda.map_preimage _
  have : Surjective g_T := by
    refine ⟨fun t => ?_⟩
    obtain ⟨u, hu⟩ := hy_in t
    obtain ⟨L, hL, iU, jT, -, hjT, ⟨eLU⟩⟩ :=
      pointedEtaleChartRefinementCommonFieldPoint q_Us y u t hu
    obtain ⟨K, hK, ⟨eK⟩⟩ := hL
    let : Field K := hK.toField
    let ptL : L := eK.inv (IsLocalRing.closedPoint K)
    let cL : CategoricalPullback (q_Us.app ⟨op L⟩).toFunctor (y.app ⟨op L⟩).toFunctor :=
      ⟨⟨⟨iU⟩⟩, ⟨⟨jT⟩⟩, eLU⟩
    have : (R_s.equiv (op L)).IsEquivalence := R_s.isEquivalence (op L)
    let zL := (R_s.equiv (op L)).objPreimage cL
    let ezL := (R_s.equiv (op L)).objObjPreimageIso cL
    have hzL_base : R_s.toBase.app (op L) (pt R_s.space zL) = jT :=
      hom_eq (yoneda.obj T) ezL.hom.snd
    let hsurj_a : MorphismProperty.presheaf (@AlgebraicGeometry.Surjective) chart_s.a :=
      chart_s.isEtaleAtlas.2
    let fzL : yoneda.obj L ⟶ R_s.space := yonedaEquiv.symm (pt R_s.space zL)
    have : Surjective (hsurj_a.rep.snd fzL) := hsurj_a.property_snd fzL
    obtain ⟨w, hw⟩ := (hsurj_a.property_snd fzL).surj ptL
    let w_Ts : T_s := (hsurj_a.rep.fst' fzL) w
    refine ⟨w_Ts, ?_⟩
    have hfac : yoneda.map (hsurj_a.rep.fst' fzL) ≫ chart_s.a =
        yoneda.map (hsurj_a.rep.snd fzL) ≫ fzL := by
      rw [hsurj_a.rep.map_fst', hsurj_a.rep.w]
    have hcomp_gT : hsurj_a.rep.fst' fzL ≫ g_T = hsurj_a.rep.snd fzL ≫ jT := by
      apply yoneda.map_injective
      rw [Functor.map_comp, hgT_eq, ← Category.assoc, hfac, Category.assoc]
      ext S m
      change R_s.toBase.app S (R_s.space.map (m ≫ hsurj_a.rep.snd fzL).op (pt R_s.space zL)) =
        m ≫ hsurj_a.rep.snd fzL ≫ jT
      have hnat := congrArg (fun η => η (pt R_s.space zL))
        (R_s.toBase.naturality (m ≫ hsurj_a.rep.snd fzL).op)
      change R_s.toBase.app S (R_s.space.map (m ≫ hsurj_a.rep.snd fzL).op (pt R_s.space zL)) =
        (m ≫ hsurj_a.rep.snd fzL) ≫ R_s.toBase.app (op L) (pt R_s.space zL) at hnat
      rw [hnat, hzL_base, Category.assoc]
    have h1 : g_T w_Ts = (hsurj_a.rep.fst' fzL ≫ g_T) w := rfl
    rw [h1, hcomp_gT]
    change jT ((hsurj_a.rep.snd fzL) w) = t
    rw [hw]
    exact hjT ptL
  -- 3. Show `pullback.snd π_T g_T` is an isomorphism via Yoneda!
  let f_s : T_s ⟶ U_s.toScheme :=
    pt (yoneda.obj U_s.toScheme)
      ((R_s.equiv (op T_s)).obj ⟨⟨chart_s.a.app (op T_s) (𝟙 T_s)⟩⟩).fst
  have hIso_pb : IsIso (pullback.snd π_T g_T) := by
    obtain ⟨cell_cart, hEquiv_cart⟩ :=
      HodgeAtoms.Stack.IsTwoCartesian.exists_lift_isEquivalence hCart
    -- Extract for any `h : S ⟶ T_s` the iso `q_Us(h ≫ f_s) ≅ y(h ≫ g_T)`.
    have hObj_s : ∀ {S : Scheme.{u}} (h : S ⟶ T_s),
        ((q_int.app ⟨op S⟩).toFunctor.obj ⟨⟨h ≫ f_s ≫ U_s.ι⟩⟩ ≅
          (y.app ⟨op S⟩).toFunctor.obj ⟨⟨h ≫ g_T⟩⟩) := by
      intro S h
      let z0 := (show (Pseudofunctor.ofPresheaf.{u + 1} R_s.space).obj ⟨op T_s⟩ from
        ⟨⟨chart_s.a.app (op T_s) (𝟙 T_s)⟩⟩)
      let c0 := (R_s.equiv (op T_s)).obj z0
      have hc0_snd : pt (yoneda.obj T) c0.snd = g_T := by
        change R_s.toBase.app (op T_s) (chart_s.a.app (op T_s) (𝟙 T_s)) = g_T
        have h1 := congrArg (fun η => η.app (op T_s) (𝟙 T_s)) hgT_eq.symm
        simpa using h1
      have hc0_fst : pt (yoneda.obj U_s.toScheme) c0.fst = f_s := rfl
      have hnat_q : (q_Us.app ⟨op S⟩).toFunctor.obj ⟨⟨h ≫ f_s⟩⟩ ≅
          (V₀.W.toStack.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
            ((q_Us.app ⟨op T_s⟩).toFunctor.obj c0.fst) := by
        have h1 : (show (schemeStack U_s.toScheme).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨h ≫ f_s⟩⟩) =
            ((schemeStack U_s.toScheme).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj c0.fst := by
          rcases c0 with ⟨⟨⟨p0⟩⟩, _, _⟩
          dsimp only at hc0_fst
          rw [← hc0_fst]; rfl
        exact eqToIso (congrArg (q_Us.app ⟨op S⟩).toFunctor.obj h1) ≪≫
          (Cat.Hom.toNatIso (q_Us.naturality h.op.toLoc)).app c0.fst
      have hnat_y : (V₀.W.toStack.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
            ((y.app ⟨op T_s⟩).toFunctor.obj c0.snd) ≅
          (y.app ⟨op S⟩).toFunctor.obj ⟨⟨h ≫ g_T⟩⟩ := by
        have h1 : (show (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨h ≫ g_T⟩⟩) =
            ((schemeStack T).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj c0.snd := by
          rcases c0 with ⟨_, ⟨⟨p0⟩⟩, _⟩
          dsimp only at hc0_snd
          rw [← hc0_snd]; rfl
        exact ((Cat.Hom.toNatIso (y.naturality h.op.toLoc)).app c0.snd).symm ≪≫
          eqToIso (congrArg (y.app ⟨op S⟩).toFunctor.obj h1.symm)
      have hqUs_eq : (q_Us.app ⟨op S⟩).toFunctor.obj ⟨⟨h ≫ f_s⟩⟩ =
          (q_int.app ⟨op S⟩).toFunctor.obj ⟨⟨h ≫ f_s ≫ U_s.ι⟩⟩ := by
        change (q_int.app ⟨op S⟩).toFunctor.obj ⟨⟨(h ≫ f_s) ≫ U_s.ι⟩⟩ = _
        rw [Category.assoc]
      exact eqToIso hqUs_eq.symm ≪≫ hnat_q ≪≫
        (V₀.W.toStack.toSchPseudofunctor.map h.op.toLoc).toFunctor.mapIso c0.iso ≪≫ hnat_y
    -- Prove `yoneda.map (pullback.snd π_T g_T)` is an iso by building an inverse for each `S`.
    have hYonIso : IsIso (yoneda.map (pullback.snd π_T g_T)) := by
      have hAppBij : ∀ S : Scheme.{u}ᵒᵖ,
          Function.Bijective ((yoneda.map (pullback.snd π_T g_T)).app S) := by
        rintro ⟨S⟩
        rw [Function.bijective_iff_existsUnique]
        intro h_raw
        let h : S ⟶ T_s := h_raw
        -- Build `k : S ⟶ U_tilde` over `h ≫ f_s ≫ U_s.ι`.
        let k : S ⟶ U_tilde := h ≫ f_s ≫ inv (π ∣_ U_s) ≫ (π ⁻¹ᵁ U_s).ι
        have hkπ : k ≫ π = h ≫ f_s ≫ U_s.ι := by
          dsimp [k]
          rw [Category.assoc, Category.assoc, Category.assoc, ← morphismRestrict_ι,
            IsIso.inv_hom_id_assoc]
        let k_obj : (schemeStack U_tilde).toSchPseudofunctor.obj ⟨op S⟩ := ⟨⟨k⟩⟩
        let hfUs_obj : (schemeStack U_int).toSchPseudofunctor.obj ⟨op S⟩ := ⟨⟨h ≫ f_s ≫ U_s.ι⟩⟩
        have hkπ_obj : ((HodgeAtoms.schemeStackMap π).app ⟨op S⟩).toFunctor.obj k_obj = hfUs_obj := by
          rw [HodgeAtoms.schemeStackMap_def]
          exact congrArg (fun g => (⟨⟨g⟩⟩ : (schemeStack U_int).toSchPseudofunctor.obj ⟨op S⟩)) hkπ
        let ek : (a.nu.left.app ⟨op S⟩).toFunctor.obj ((q_tilde.app ⟨op S⟩).toFunctor.obj k_obj) ≅
            (q_int.app ⟨op S⟩).toFunctor.obj hfUs_obj :=
          TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} a.nu.left q_int q_tilde
              (HodgeAtoms.schemeStackMap π) cell_cart ⟨op S⟩ k_obj ≪≫
            eqToIso (congrArg (q_int.app ⟨op S⟩).toFunctor.obj hkπ_obj)
        let c_h : CategoricalPullback (a.nu.left.app ⟨op S⟩).toFunctor (y.app ⟨op S⟩).toFunctor :=
          ⟨(q_tilde.app ⟨op S⟩).toFunctor.obj k_obj, ⟨⟨h ≫ g_T⟩⟩, ek ≪≫ hObj_s h⟩
        have : (R_T.equiv (op S)).IsEquivalence := R_T.isEquivalence (op S)
        let z_h := (R_T.equiv (op S)).objPreimage c_h
        let ez_h := (R_T.equiv (op S)).objObjPreimageIso c_h
        let u_h : S ⟶ T' := eT'.inv.app (op S) (pt R_T.space z_h)
        have hu_h : u_h ≫ π_T = h ≫ g_T := by
          have h1 : (yoneda.map π_T).app (op S) u_h = R_T.toBase.app (op S) (pt R_T.space z_h) := by
            rw [hπT_eq]
            change R_T.toBase.app (op S) ((eT'.inv ≫ eT'.hom).app (op S) (pt R_T.space z_h)) = _
            rw [eT'.inv_hom_id]; rfl
          exact h1.trans (hom_eq (yoneda.obj T) ez_h.hom.snd)
        refine ⟨pullback.lift u_h h hu_h,
          show pullback.lift u_h h hu_h ≫ pullback.snd π_T g_T = h from pullback.lift_snd _ _ _,
          fun w hw => ?_⟩
        have hw' : w ≫ pullback.snd π_T g_T = h := hw
        apply pullback.hom_ext
        · rw [pullback.lift_fst]
          let u' : S ⟶ T' := w ≫ pullback.fst π_T g_T
          have hu' : u' ≫ π_T = h ≫ g_T := by
            dsimp [u']; rw [Category.assoc, pullback.condition, ← Category.assoc, hw']
          let z' : (Pseudofunctor.ofPresheaf.{u + 1} R_T.space).obj ⟨op S⟩ :=
            ⟨⟨eT'.hom.app (op S) u'⟩⟩
          let c' := (R_T.equiv (op S)).obj z'
          let hgT_obj : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩ := ⟨⟨h ≫ g_T⟩⟩
          have hc'_snd : c'.snd = hgT_obj := by
            have h1 : pt (yoneda.obj T) c'.snd = u' ≫ π_T := by
              change R_T.toBase.app (op S) (eT'.hom.app (op S) u') = (yoneda.map π_T).app (op S) u'
              rw [hπT_eq]; rfl
            exact congrArg (fun g => (⟨⟨g⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩))
              (h1.trans hu')
          let c'_cart : CategoricalPullback (a.nu.left.app ⟨op S⟩).toFunctor (q_int.app ⟨op S⟩).toFunctor :=
            ⟨c'.fst, hfUs_obj,
              c'.iso ≪≫ (y.app ⟨op S⟩).toFunctor.mapIso (eqToIso hc'_snd) ≪≫ (hObj_s h).symm⟩
          have : ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a.nu.left q_int q_tilde
              (HodgeAtoms.schemeStackMap π) cell_cart).app ⟨op S⟩).toFunctor.IsEquivalence :=
            hEquiv_cart (op S)
          let k'_obj := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a.nu.left q_int q_tilde
              (HodgeAtoms.schemeStackMap π) cell_cart).app ⟨op S⟩).toFunctor.objPreimage c'_cart
          let ek'_obj := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} a.nu.left q_int q_tilde
              (HodgeAtoms.schemeStackMap π) cell_cart).app ⟨op S⟩).toFunctor.objObjPreimageIso c'_cart
          let k' : S ⟶ U_tilde := k'_obj.down.as
          have hk'π : k' ≫ π = h ≫ f_s ≫ U_s.ι := by
            have h1 := hom_eq (yoneda.obj U_int) ek'_obj.hom.snd
            change pt (yoneda.obj U_int)
                (((HodgeAtoms.schemeStackMap π).app ⟨op S⟩).toFunctor.obj k'_obj) =
              h ≫ f_s ≫ U_s.ι at h1
            rw [HodgeAtoms.schemeStackMap_def] at h1
            exact h1
          have hk'_eq : k' = k := by
            have hrange : Set.range k' ⊆ (π ⁻¹ᵁ U_s : Set U_tilde) := by
              rintro _ ⟨s0, rfl⟩
              change π (k' s0) ∈ U_s
              have h1 : π (k' s0) = (k' ≫ π) s0 := rfl
              rw [h1, hk'π]
              exact (f_s (h s0)).2
            let k'_s : S ⟶ (π ⁻¹ᵁ U_s).toScheme :=
              IsOpenImmersion.lift (π ⁻¹ᵁ U_s).ι k' (by simpa using hrange)
            have hk'_s_fac : k'_s ≫ (π ⁻¹ᵁ U_s).ι = k' := IsOpenImmersion.lift_fac _ _ _
            have hk'_s_π : k'_s ≫ (π ∣_ U_s) = h ≫ f_s := by
              apply (cancel_mono U_s.ι).mp
              rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hk'_s_fac, hk'π, Category.assoc]
            have hk'_s_eq : k'_s = h ≫ f_s ≫ inv (π ∣_ U_s) := by
              rw [← Category.assoc, ← hk'_s_π, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
            rw [← hk'_s_fac, hk'_s_eq, Category.assoc, Category.assoc]
          -- Transport `ek'_obj.fst : q_tilde(k') ≅ c'.fst` to `c_h ⟶ c'`.
          have hk_eq_k'obj : k_obj = k'_obj := by
            rcases k'_obj with ⟨⟨p0⟩⟩
            exact congrArg (fun g => (⟨⟨g⟩⟩ : (schemeStack U_tilde).toSchPseudofunctor.obj ⟨op S⟩))
              hk'_eq.symm
          let efst_raw : (q_tilde.app ⟨op S⟩).toFunctor.obj k'_obj ≅ c'.fst :=
            { hom := ek'_obj.hom.fst
              inv := ek'_obj.inv.fst
              hom_inv_id := congrArg CategoricalPullback.Hom.fst ek'_obj.hom_inv_id
              inv_hom_id := congrArg CategoricalPullback.Hom.fst ek'_obj.inv_hom_id }
          let efst : c_h.fst ≅ c'.fst :=
            (q_tilde.app ⟨op S⟩).toFunctor.mapIso (eqToIso hk_eq_k'obj) ≪≫ efst_raw
          let m_ch_c' : CategoricalPullback.Hom c_h c' :=
            { fst := efst.hom
              snd := eqToHom hc'_snd.symm
              w := by
                let F := (a.nu.left.app ⟨op S⟩).toFunctor
                let G := (q_tilde.app ⟨op S⟩).toFunctor
                let H := (y.app ⟨op S⟩).toFunctor
                have hw_cart := ek'_obj.hom.w
                change F.map ek'_obj.hom.fst ≫
                    (c'.iso.hom ≫ H.map (eqToHom hc'_snd) ≫ (hObj_s h).inv) =
                  (cell_cart.hom.as.app ⟨op S⟩).toNatTrans.app k'_obj ≫
                    (q_int.app ⟨op S⟩).toFunctor.map ek'_obj.hom.snd at hw_cart
                have hcell_nat : F.map (G.map (eqToHom hk_eq_k'obj)) ≫
                      (cell_cart.hom.as.app ⟨op S⟩).toNatTrans.app k'_obj =
                    (cell_cart.hom.as.app ⟨op S⟩).toNatTrans.app k_obj ≫
                      (((HodgeAtoms.schemeStackMap π).vcomp q_int).app ⟨op S⟩).toFunctor.map (eqToHom hk_eq_k'obj) :=
                  (cell_cart.hom.as.app ⟨op S⟩).toNatTrans.naturality (eqToHom hk_eq_k'obj)
                have hq_disc : (((HodgeAtoms.schemeStackMap π).vcomp q_int).app ⟨op S⟩).toFunctor.map
                      (eqToHom hk_eq_k'obj) ≫ (q_int.app ⟨op S⟩).toFunctor.map ek'_obj.hom.snd =
                    (q_int.app ⟨op S⟩).toFunctor.map (eqToHom hkπ_obj) := by
                  let Q := (q_int.app ⟨op S⟩).toFunctor
                  let φ₁ := ((HodgeAtoms.schemeStackMap π).app ⟨op S⟩).toFunctor.map (eqToHom hk_eq_k'obj)
                  have hcomp : Q.map φ₁ ≫ Q.map ek'_obj.hom.snd = Q.map (φ₁ ≫ ek'_obj.hom.snd) :=
                    (CategoryTheory.Functor.map_comp Q φ₁ ek'_obj.hom.snd).symm
                  have hmor : φ₁ ≫ ek'_obj.hom.snd = eqToHom hkπ_obj :=
                    @Subsingleton.elim _
                      (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
                        (yoneda.obj U_int) _ _) _ _
                  exact hcomp.trans (congrArg Q.map hmor)
                have hEqTo : (q_int.app ⟨op S⟩).toFunctor.map (eqToHom hkπ_obj) =
                    eqToHom (congrArg (q_int.app ⟨op S⟩).toFunctor.obj hkπ_obj) :=
                  eqToHom_map (q_int.app ⟨op S⟩).toFunctor hkπ_obj
                have hL1 : F.map (G.map (eqToHom hk_eq_k'obj)) ≫
                      F.map ek'_obj.hom.fst ≫
                      (c'.iso.hom ≫ H.map (eqToHom hc'_snd) ≫ (hObj_s h).inv) =
                    ek.hom :=
                  (congrArg (F.map (G.map (eqToHom hk_eq_k'obj)) ≫ ·) hw_cart).trans
                    ((Category.assoc _ _ _).symm.trans
                      ((congrArg (· ≫ (q_int.app ⟨op S⟩).toFunctor.map ek'_obj.hom.snd) hcell_nat).trans
                        ((Category.assoc _ _ _).trans
                          ((congrArg ((cell_cart.hom.as.app ⟨op S⟩).toNatTrans.app k_obj ≫ ·)
                            (hq_disc.trans hEqTo))))))
                have hcancel : (c'.iso.hom ≫ H.map (eqToHom hc'_snd) ≫ (hObj_s h).inv) ≫
                    ((hObj_s h).hom ≫ H.map (eqToHom hc'_snd.symm)) = c'.iso.hom := by
                  have hinv : (hObj_s h).inv ≫ (hObj_s h).hom ≫ H.map (eqToHom hc'_snd.symm) =
                      H.map (eqToHom hc'_snd.symm) :=
                    (Category.assoc _ _ _).symm.trans
                      ((congrArg (· ≫ H.map (eqToHom hc'_snd.symm)) (hObj_s h).inv_hom_id).trans
                        (Category.id_comp _))
                  have hmapId : H.map (eqToHom hc'_snd) ≫ H.map (eqToHom hc'_snd.symm) = 𝟙 _ :=
                    (CategoryTheory.Functor.map_comp H (eqToHom hc'_snd) (eqToHom hc'_snd.symm)).symm.trans
                      ((congrArg H.map (eqToHom_trans hc'_snd hc'_snd.symm)).trans
                        ((congrArg H.map (eqToHom_refl _ rfl)).trans (CategoryTheory.Functor.map_id H _)))
                  exact (Category.assoc _ _ _).trans
                    ((congrArg (c'.iso.hom ≫ ·) ((Category.assoc _ _ _).trans
                      ((congrArg (H.map (eqToHom hc'_snd) ≫ ·) hinv).trans hmapId))).trans
                      (Category.comp_id _))
                have hL2 : F.map (G.map (eqToHom hk_eq_k'obj)) ≫ F.map ek'_obj.hom.fst ≫ c'.iso.hom =
                    ek.hom ≫ (hObj_s h).hom ≫ H.map (eqToHom hc'_snd.symm) := by
                  have hstep := congrArg (· ≫ ((hObj_s h).hom ≫ H.map (eqToHom hc'_snd.symm))) hL1
                  exact (congrArg (F.map (G.map (eqToHom hk_eq_k'obj)) ≫ ·)
                    ((congrArg (F.map ek'_obj.hom.fst ≫ ·) hcancel.symm).trans (Category.assoc _ _ _).symm)).trans
                    ((Category.assoc _ _ _).symm.trans hstep)
                have hmap : F.map (G.map (eqToHom hk_eq_k'obj) ≫ ek'_obj.hom.fst) =
                    F.map (G.map (eqToHom hk_eq_k'obj)) ≫ F.map ek'_obj.hom.fst :=
                  CategoryTheory.Functor.map_comp F (G.map (eqToHom hk_eq_k'obj)) ek'_obj.hom.fst
                exact (congrArg (· ≫ c'.iso.hom) hmap).trans
                  ((Category.assoc _ _ _).trans (hL2.trans (Category.assoc _ _ _).symm)) }
          let m : (R_T.equiv (op S)).obj z_h ⟶ (R_T.equiv (op S)).obj z' :=
            ez_h.hom ≫ m_ch_c'
          have hz_eq : pt R_T.space z_h = pt R_T.space z' :=
            hom_eq R_T.space ((R_T.equiv (op S)).preimage m)
          have hu_eq : u' = u_h := by
            dsimp [u_h]
            rw [hz_eq]
            change u' = (eT'.hom ≫ eT'.inv).app (op S) u'
            rw [eT'.hom_inv_id]; rfl
          exact hu_eq
        · rw [pullback.lift_snd, hw']
      have : ∀ S : Scheme.{u}ᵒᵖ, IsIso ((yoneda.map (pullback.snd π_T g_T)).app S) := fun S =>
        (isIso_iff_bijective _).mpr (hAppBij S)
      exact NatIso.isIso_of_isIso_app _
    exact isIso_of_reflects_iso _ yoneda
  have hIsIso_πT : IsIso π_T :=
    isIso_of_isFinite_of_isPullback_etale_surjective π_T g_T (IsPullback.of_hasPullback π_T g_T)
  exact ⟨R_T, T', eT', π_T, hπT_eq, hIsIso_πT⟩

/-- Over the open subset `Ω ⊆ |V₀|` where `π ∣_ U_s` is an isomorphism, any scheme morphism
`y : h_T ⟶ V₀` landing in `Ω` lifts to `x : h_T ⟶ a.source` with `x ≫ a.nu ≅ y`, and for any
two objects `x₁, x₂ ∈ a.source(T)` whose images lie in `Ω`, `a.nu` induces a bijection on
isomorphisms `x₁ ≅ x₂`. -/
theorem section_case_norm_open_unique_lift
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (V₀ : IntegralClosedSubstack X)
    (a : normalizationDatum X V₀)
    (U_int : Scheme.{u})
    (q_int : StackInGroupoids.Hom (schemeStack U_int) V₀.W.toStack)
    (hq_int : IsRepresentableWith (HoldsViaSome @Etale) q_int)
    (U_tilde : Scheme.{u}) (π : U_tilde ⟶ U_int)
    (q_tilde : StackInGroupoids.Hom (schemeStack U_tilde) a.source.X)
    (hCart : IsTwoCartesian q_tilde (HodgeAtoms.schemeStackMap π) a.nu.left q_int)
    (U_s : U_int.Opens) (hIsoUs : IsIso (π ∣_ U_s))
    {T : Scheme.{u}} (y : StackInGroupoids.Hom (schemeStack T) V₀.W.toStack)
    (hy_in : ∀ t : T, dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack T y t ∈
      Set.range (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_s.toScheme
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map U_s.ι)).vcomp q_int))) :
    (∃ x : StackInGroupoids.Hom (schemeStack T) a.source.X,
      Nonempty ((show (schemeStack T).toSchPseudofunctor ⟶ V₀.W.toStack.toSchPseudofunctor from
        x.vcomp a.nu.left) ≅ y)) ∧
    (∀ (x₁ x₂ : a.source.X.toSchPseudofunctor.obj ⟨op T⟩)
      (_e₂ : (a.nu.left.app ⟨op T⟩).toFunctor.obj x₂ ≅ (y.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
      (β : (a.nu.left.app ⟨op T⟩).toFunctor.obj x₁ ≅ (a.nu.left.app ⟨op T⟩).toFunctor.obj x₂),
      ∃! α : x₁ ≅ x₂, (a.nu.left.app ⟨op T⟩).toFunctor.map α.hom = β.hom) := by
  classical
  obtain ⟨R_T, T', eT', π_T, hπT_eq, hIso_πT⟩ :=
    section_case_norm_open_isIso_pullback X V₀ a U_int q_int hq_int U_tilde π q_tilde hCart
      U_s hIsoUs y hy_in
  have : IsIso π_T := hIso_πT
  constructor
  · -- Build `x : h_T ⟶ a.source` by composing `inv π_T : h_T ⟶ h_{T'}` with `T' ⟶ R_T ⟶ a.source`.
    let mT' : (schemeStack T').toSchPseudofunctor ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R_T.space :=
      HodgeAtoms.Stack.ofPresheafHom eT'.hom
    let qT' : StackInGroupoids.Hom (schemeStack T') a.source.X :=
      mT'.vcomp (R_T.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.nu.left y))
    have hCommT' : (show (schemeStack T').toSchPseudofunctor ⟶ V₀.W.toStack.toSchPseudofunctor from
        qT'.vcomp a.nu.left) ≅ (HodgeAtoms.schemeStackMap π_T).vcomp y := by
      have hcomm0 := spaceRep_commIso a.nu.left y R_T eT'
      exact hcomm0 ≪≫ eqToIso (by
        congr 1
        rw [HodgeAtoms.schemeStackMap_def, HodgeAtoms.schemeStackMap_def]
        congr 1
        apply yoneda.map_injective
        rw [hπT_eq, yoneda.map_preimage])
    let x : StackInGroupoids.Hom (schemeStack T) a.source.X :=
      (HodgeAtoms.schemeStackMap (inv π_T)).vcomp qT'
    refine ⟨x, ⟨?_⟩⟩
    have h1 : x.vcomp a.nu.left = (HodgeAtoms.schemeStackMap (inv π_T)).vcomp (qT'.vcomp a.nu.left) :=
      strongTrans_vcomp_assoc _ qT' a.nu.left
    have h2 : (HodgeAtoms.schemeStackMap (inv π_T)).vcomp ((HodgeAtoms.schemeStackMap π_T).vcomp y) =
        ((HodgeAtoms.schemeStackMap (inv π_T)).vcomp (HodgeAtoms.schemeStackMap π_T)).vcomp y :=
      (strongTrans_vcomp_assoc _ _ y).symm
    have h3 : (HodgeAtoms.schemeStackMap (inv π_T)).vcomp (HodgeAtoms.schemeStackMap π_T) =
        Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor := by
      rw [← schemeStackMap_comp_eq, IsIso.inv_hom_id, schemeStackMap_id_eq]
    have hIdIso : (show (schemeStack T).toSchPseudofunctor ⟶ V₀.W.toStack.toSchPseudofunctor from
        (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor).vcomp y) ≅ y :=
      Bicategory.leftUnitor (B := SchPseudofunctor.{u}) y
    exact eqToIso h1 ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (HodgeAtoms.schemeStackMap (inv π_T)) hCommT' ≪≫
      eqToIso h2 ≪≫
      eqToIso (congrArg (fun φ : (schemeStack T).toSchPseudofunctor ⟶
        (schemeStack T).toSchPseudofunctor => φ.vcomp y) h3) ≪≫
      hIdIso
  · intro x₁ x₂ e₂ β
    let c₁ : CategoricalPullback (a.nu.left.app ⟨op T⟩).toFunctor (y.app ⟨op T⟩).toFunctor :=
      ⟨x₁, ⟨⟨𝟙 T⟩⟩, β ≪≫ e₂⟩
    let c₂ : CategoricalPullback (a.nu.left.app ⟨op T⟩).toFunctor (y.app ⟨op T⟩).toFunctor :=
      ⟨x₂, ⟨⟨𝟙 T⟩⟩, e₂⟩
    have : (R_T.equiv (op T)).IsEquivalence := R_T.isEquivalence (op T)
    let z₁ := (R_T.equiv (op T)).objPreimage c₁
    let ez₁ := (R_T.equiv (op T)).objObjPreimageIso c₁
    let z₂ := (R_T.equiv (op T)).objPreimage c₂
    let ez₂ := (R_T.equiv (op T)).objObjPreimageIso c₂
    have hz₁_base : R_T.toBase.app (op T) (pt R_T.space z₁) = 𝟙 T :=
      hom_eq (yoneda.obj T) ez₁.hom.snd
    have hz₂_base : R_T.toBase.app (op T) (pt R_T.space z₂) = 𝟙 T :=
      hom_eq (yoneda.obj T) ez₂.hom.snd
    have hz_eq : z₁ = z₂ := by
      have hu : eT'.inv.app (op T) (pt R_T.space z₁) = eT'.inv.app (op T) (pt R_T.space z₂) := by
        apply (cancel_mono π_T).mp
        have h1 : eT'.inv.app (op T) (pt R_T.space z₁) ≫ π_T = R_T.toBase.app (op T) (pt R_T.space z₁) := by
          change (yoneda.map π_T).app (op T) (eT'.inv.app (op T) (pt R_T.space z₁)) = _
          rw [hπT_eq]
          change R_T.toBase.app (op T) ((eT'.inv ≫ eT'.hom).app (op T) (pt R_T.space z₁)) = _
          rw [eT'.inv_hom_id]; rfl
        have h2 : eT'.inv.app (op T) (pt R_T.space z₂) ≫ π_T = R_T.toBase.app (op T) (pt R_T.space z₂) := by
          change (yoneda.map π_T).app (op T) (eT'.inv.app (op T) (pt R_T.space z₂)) = _
          rw [hπT_eq]
          change R_T.toBase.app (op T) ((eT'.inv ≫ eT'.hom).app (op T) (pt R_T.space z₂)) = _
          rw [eT'.inv_hom_id]; rfl
        rw [h1, h2, hz₁_base, hz₂_base]
      have hpt : pt R_T.space z₁ = pt R_T.space z₂ := by
        have h := congrArg (eT'.hom.app (op T)) hu
        change (eT'.inv ≫ eT'.hom).app (op T) (pt R_T.space z₁) =
          (eT'.inv ≫ eT'.hom).app (op T) (pt R_T.space z₂) at h
        rw [eT'.inv_hom_id] at h
        exact h
      rcases z₁ with ⟨⟨p₁⟩⟩; rcases z₂ with ⟨⟨p₂⟩⟩
      exact congrArg (fun p => ULift.up (Discrete.mk p)) hpt
    let γ := ez₁.symm.trans (((R_T.equiv (op T)).mapIso (eqToIso hz_eq)).trans ez₂)
    let α : x₁ ≅ x₂ :=
      { hom := γ.hom.fst
        inv := γ.inv.fst
        hom_inv_id := congrArg CategoricalPullback.Hom.fst γ.hom_inv_id
        inv_hom_id := congrArg CategoricalPullback.Hom.fst γ.inv_hom_id }
    have hα : (a.nu.left.app ⟨op T⟩).toFunctor.map α.hom = β.hom := by
      have hw := γ.hom.w
      have hsnd : γ.hom.snd = 𝟙 c₁.snd := by
        have : ∀ {p : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩} (m : p ⟶ p), m = 𝟙 p := by
          rintro ⟨⟨p0⟩⟩ ⟨⟨_⟩⟩; rfl
        exact this γ.hom.snd
      change (a.nu.left.app ⟨op T⟩).toFunctor.map α.hom ≫ e₂.hom =
        (β.hom ≫ e₂.hom) ≫ (y.app ⟨op T⟩).toFunctor.map γ.hom.snd at hw
      have hw1 : (a.nu.left.app ⟨op T⟩).toFunctor.map α.hom ≫ e₂.hom = β.hom ≫ e₂.hom := by
        refine hw.trans ?_
        have h1 : (y.app ⟨op T⟩).toFunctor.map γ.hom.snd = 𝟙 _ := by
          rw [hsnd]; exact CategoryTheory.Functor.map_id _ _
        exact (congrArg ((β.hom ≫ e₂.hom) ≫ ·) h1).trans (Category.comp_id _)
      have hw2 := congrArg (· ≫ e₂.inv) hw1
      exact (Category.comp_id _).symm.trans
        ((congrArg (_ ≫ ·) e₂.hom_inv_id.symm).trans
          ((Category.assoc _ _ _).symm.trans
            (hw2.trans
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) e₂.hom_inv_id).trans (Category.comp_id _))))))
    refine ⟨α, hα, fun α' hα' => ?_⟩
    let k₁ : CategoricalPullback.Hom c₁ c₂ :=
      { fst := α.hom
        snd := 𝟙 c₁.snd
        w := by
          change (a.nu.left.app ⟨op T⟩).toFunctor.map α.hom ≫ e₂.hom =
            (β.hom ≫ e₂.hom) ≫ (y.app ⟨op T⟩).toFunctor.map (𝟙 c₁.snd)
          exact (congrArg (· ≫ e₂.hom) hα).trans
            ((Category.comp_id _).symm.trans
              (congrArg ((β.hom ≫ e₂.hom) ≫ ·) (CategoryTheory.Functor.map_id _ _).symm)) }
    let k₂ : CategoricalPullback.Hom c₁ c₂ :=
      { fst := α'.hom
        snd := 𝟙 c₁.snd
        w := by
          change (a.nu.left.app ⟨op T⟩).toFunctor.map α'.hom ≫ e₂.hom =
            (β.hom ≫ e₂.hom) ≫ (y.app ⟨op T⟩).toFunctor.map (𝟙 c₁.snd)
          exact (congrArg (· ≫ e₂.hom) hα').trans
            ((Category.comp_id _).symm.trans
              (congrArg ((β.hom ≫ e₂.hom) ≫ ·) (CategoryTheory.Functor.map_id _ _).symm)) }
    have hk_eq : k₁ = k₂ := by
      have hm1 : ez₁.hom ≫ k₁ ≫ ez₂.inv = ez₁.hom ≫ k₂ ≫ ez₂.inv := by
        have hpre : (R_T.equiv (op T)).preimage (ez₁.hom ≫ k₁ ≫ ez₂.inv) =
            (R_T.equiv (op T)).preimage (ez₁.hom ≫ k₂ ≫ ez₂.inv) :=
          Subsingleton.elim _ _
        have h1 := (R_T.equiv (op T)).map_preimage (ez₁.hom ≫ k₁ ≫ ez₂.inv)
        have h2 := (R_T.equiv (op T)).map_preimage (ez₁.hom ≫ k₂ ≫ ez₂.inv)
        rw [← h1, ← h2, hpre]
      exact (cancel_epi ez₁.hom).mp ((cancel_mono ez₂.inv).mp (by simpa [Category.assoc] using hm1))
    apply Iso.ext
    exact (congrArg CategoricalPullback.Hom.fst hk_eq).symm

/-- Over the open subset `Ω ⊆ |V₀|` where `π ∣_ U_s` is an isomorphism, the continuous point-space
map `fPts : |a.source| → |V₀|` is injective on `fPts ⁻¹' Ω`. -/
theorem section_case_norm_open_points_inj
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (V₀ : IntegralClosedSubstack X)
    (a : normalizationDatum X V₀)
    (U_int : Scheme.{u})
    (q_int : StackInGroupoids.Hom (schemeStack U_int) V₀.W.toStack)
    (hq_int : IsRepresentableWith (HoldsViaSome @Etale) q_int)
    (U_tilde : Scheme.{u}) (π : U_tilde ⟶ U_int)
    (q_tilde : StackInGroupoids.Hom (schemeStack U_tilde) a.source.X)
    (hCart : IsTwoCartesian q_tilde (HodgeAtoms.schemeStackMap π) a.nu.left q_int)
    (U_s : U_int.Opens) (hIsoUs : IsIso (π ∣_ U_s))
    (fPts : dmFiniteTypeProperStacks.points a.source.X →
      dmFiniteTypeProperStacks.points V₀.W.toStack)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) a.source.X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme a.source.X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack T (t.vcomp a.nu.left) s)
    {x₁ x₂ : dmFiniteTypeProperStacks.points a.source.X}
    (hx : fPts x₁ = fPts x₂)
    (hmem : fPts x₂ ∈ Set.range (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_s.toScheme
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map U_s.ι)).vcomp q_int))) :
    x₁ = x₂ := by
  classical
  obtain ⟨U_a, p_a, hp_a_et, hp_a_surj⟩ := a.sourceWhole.isDeligneMumford.exists_etale_atlas
  have hp_a_sm : IsRepresentableWith (HoldsViaSome @Smooth) p_a := by
    refine ⟨hp_a_et.1, hp_a_et.2.1, fun T t => ?_⟩
    obtain ⟨R, π', hπ'⟩ := hp_a_et.2.2 T t
    have : Etale (yoneda.preimage (π'.a ≫ R.toBase)) := hπ'
    exact ⟨R, π', inferInstance⟩
  let atlas_a : SmoothAtlas a.source.X.toSchPseudofunctor := ⟨U_a, p_a, hp_a_sm, hp_a_surj⟩
  obtain ⟨u₁, hu₁⟩ := (points_atlas_and_space_agreement.2 atlas_a).2.2 x₁
  obtain ⟨u₂, hu₂⟩ := (points_atlas_and_space_agreement.2 atlas_a).2.2 x₂
  have hpt_eq : StackPoints.ofScheme (p_a.vcomp a.nu.left) u₁ =
      StackPoints.ofScheme (p_a.vcomp a.nu.left) u₂ := by
    change dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_a (p_a.vcomp a.nu.left) u₁ =
      dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_a (p_a.vcomp a.nu.left) u₂
    rw [← hfPtsEq U_a p_a u₁, ← hfPtsEq U_a p_a u₂, hu₁, hu₂, hx]
  obtain ⟨L, hL, i₁, i₂, hi₁, hi₂, ⟨β⟩⟩ :=
    pointedEtaleChartRefinementCommonFieldPoint (p_a.vcomp a.nu.left) (p_a.vcomp a.nu.left)
      u₁ u₂ hpt_eq
  let y : StackInGroupoids.Hom (schemeStack L) V₀.W.toStack :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₂)).vcomp (p_a.vcomp a.nu.left)
  have hy_in : ∀ l : L, dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack L y l ∈
      Set.range (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_s.toScheme
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map U_s.ι)).vcomp q_int)) := by
    intro l
    rw [pointOfScheme_vcomp_ofPresheafHom, hi₂ l, ← hfPtsEq U_a p_a u₂, hu₂]
    exact hmem
  let o₁ : a.source.X.toSchPseudofunctor.obj ⟨op L⟩ := (p_a.app ⟨op L⟩).toFunctor.obj ⟨⟨i₁⟩⟩
  let o₂ : a.source.X.toSchPseudofunctor.obj ⟨op L⟩ := (p_a.app ⟨op L⟩).toFunctor.obj ⟨⟨i₂⟩⟩
  have he₂ : (a.nu.left.app ⟨op L⟩).toFunctor.obj o₂ ≅ (y.app ⟨op L⟩).toFunctor.obj ⟨⟨𝟙 L⟩⟩ :=
    eqToIso (by
      change ((p_a.vcomp a.nu.left).app ⟨op L⟩).toFunctor.obj ⟨⟨i₂⟩⟩ =
        ((p_a.vcomp a.nu.left).app ⟨op L⟩).toFunctor.obj ⟨⟨𝟙 L ≫ i₂⟩⟩
      rw [Category.id_comp])
  obtain ⟨α, -, -⟩ := (section_case_norm_open_unique_lift X V₀ a U_int q_int hq_int U_tilde π q_tilde
    hCart U_s hIsoUs y hy_in).2 o₁ o₂ he₂ β
  obtain ⟨K, hK, ⟨eK⟩⟩ := hL
  let : Field K := hK.toField
  let ptL : L := eK.inv (IsLocalRing.closedPoint K)
  have hof : ∀ (u : U_a) (i : L ⟶ U_a), (∀ l : L, i l = u) →
      dmFiniteTypeProperStacks.pointOfScheme a.source.X U_a p_a u =
        Quot.mk _ ⟨L, ⟨K, hK, ⟨eK⟩⟩, (p_a.app ⟨op L⟩).toFunctor.obj ⟨⟨i⟩⟩⟩ := by
    intro u i hi
    have hpre := StackPoints.ofScheme_precomp p_a i ptL
    rw [hi ptL] at hpre
    change StackPoints.ofScheme p_a u = _
    rw [← hpre]
    refine Quot.sound ⟨Spec (L.residueField ptL),
      ⟨L.residueField ptL, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, L.fromSpecResidueField ptL, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (a.source.X.toSchPseudofunctor.mapId _)).app _ ≪≫
      (a.source.X.toSchPseudofunctor.map (L.fromSpecResidueField ptL).op.toLoc).toFunctor.mapIso
        (eqToIso (by
          change (p_a.app ⟨op L⟩).toFunctor.obj ⟨⟨𝟙 L ≫ i⟩⟩ = (p_a.app ⟨op L⟩).toFunctor.obj ⟨⟨i⟩⟩
          rw [Category.id_comp]))
  rw [← hu₁, ← hu₂, hof u₁ i₁ hi₁, hof u₂ i₂ hi₂]
  refine Quot.sound ⟨L, ⟨K, hK, ⟨eK⟩⟩, 𝟙 L, 𝟙 L, ⟨?_⟩⟩
  exact (a.source.X.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.mapIso α

/-- Over the open subset `Ω ⊆ |V₀|` where `π ∣_ U_s` is an isomorphism, for every field `K` and
every `K`-point `x` of `a.source` mapping into `Ω`, the normalization `a.nu` induces an
isomorphism of automorphism groups `Aut x ≃* Aut (a.nu x)`. -/
theorem section_case_norm_open_aut_equiv
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (V₀ : IntegralClosedSubstack X)
    (a : normalizationDatum X V₀)
    (U_int : Scheme.{u})
    (q_int : StackInGroupoids.Hom (schemeStack U_int) V₀.W.toStack)
    (hq_int : IsRepresentableWith (HoldsViaSome @Etale) q_int)
    (U_tilde : Scheme.{u}) (π : U_tilde ⟶ U_int)
    (q_tilde : StackInGroupoids.Hom (schemeStack U_tilde) a.source.X)
    (hCart : IsTwoCartesian q_tilde (HodgeAtoms.schemeStackMap π) a.nu.left q_int)
    (U_s : U_int.Opens) (hIsoUs : IsIso (π ∣_ U_s))
    (K : Type u) [Field K]
    (x : a.source.X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
    (hx_in : (show dmFiniteTypeProperStacks.points V₀.W.toStack from
        Quot.mk _ ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩,
          (a.nu.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj x⟩) ∈
      Set.range (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_s.toScheme
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map U_s.ι)).vcomp q_int))) :
    Nonempty (Aut x ≃* Aut ((a.nu.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj x)) := by
  classical
  let S := Spec (CommRingCat.of K)
  let y_obj : V₀.W.toStack.toSchPseudofunctor.obj ⟨op S⟩ :=
    (a.nu.left.app ⟨op S⟩).toFunctor.obj x
  let y : StackInGroupoids.Hom (schemeStack S) V₀.W.toStack :=
    HodgeAtoms.Stack.projectiveBundlePoint (Y := V₀.W.toStack) ⟨S, y_obj⟩
  have he₂_inv : (y.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅ y_obj :=
    (Cat.Hom.toNatIso (V₀.W.toStack.toSchPseudofunctor.mapId (.mk (op S)))).app y_obj
  have hy_in : ∀ t : S, dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack S y t ∈
      Set.range (dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack U_s.toScheme
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map U_s.ι)).vcomp q_int)) := by
    intro t
    have hpt : dmFiniteTypeProperStacks.pointOfScheme V₀.W.toStack S y t =
        Quot.mk _ ⟨S, ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, y_obj⟩ := by
      simp only [dmFiniteTypeProperStacks_pointOfScheme, StackPoints.ofScheme_eq_ofObj,
        StackPoints.ofObj]
      refine Quot.sound ⟨Spec (S.residueField t),
        ⟨S.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, S.fromSpecResidueField t, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (V₀.W.toStack.toSchPseudofunctor.mapId _)).app _ ≪≫
        (V₀.W.toStack.toSchPseudofunctor.map (S.fromSpecResidueField t).op.toLoc).toFunctor.mapIso
          he₂_inv
    rw [hpt]
    exact hx_in
  have he₂ : y_obj ≅ (y.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ := he₂_inv.symm
  have huniq := (section_case_norm_open_unique_lift X V₀ a U_int q_int hq_int U_tilde π q_tilde
    hCart U_s hIsoUs y hy_in).2 x x he₂
  let F := (a.nu.left.app ⟨op S⟩).toFunctor
  let φ : Aut x →* Aut (F.obj x) :=
    { toFun := fun g => Aut.of (F.mapIso g.asIso)
      map_one' := Aut.ext (Iso.ext (CategoryTheory.Functor.map_id F x))
      map_mul' := fun g₁ g₂ => Aut.ext (Iso.ext (CategoryTheory.Functor.map_comp F g₂.asIso.hom g₁.asIso.hom)) }
  have hbij : Function.Bijective φ := by
    rw [Function.bijective_iff_existsUnique]
    intro β
    obtain ⟨α, hα, hαu⟩ := huniq β.asIso
    refine ⟨Aut.of α, Aut.ext (Iso.ext hα), fun α' hα' =>
      Aut.ext (hαu α'.asIso (congrArg (fun z : Aut (F.obj x) => z.asIso.hom) hα'))⟩
  exact ⟨MulEquiv.ofBijective φ hbij⟩

end HodgeAtoms.Stack
