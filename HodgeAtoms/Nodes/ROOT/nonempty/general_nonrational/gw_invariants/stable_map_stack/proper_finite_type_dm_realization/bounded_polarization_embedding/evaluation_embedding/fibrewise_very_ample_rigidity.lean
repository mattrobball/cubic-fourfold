module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.invertible_sheaf_projective_bundle_pi_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.epi_of_geometric_fiber_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.is_closed_immersion_of_is_proper_of_geometric_fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change.acyclic_flat_pushforward_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Hironaka.Scheme.ProjectiveBundle.Proper
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.DirectImageSystem
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.AffineComparisonCoherence

import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalClosed
open scoped MonoidalCategory

namespace HodgeAtoms

/-- A sheaf that is very ample with vanishing first cohomology and constant section rank on every
geometric fibre has finite locally free pushforward commuting with base change. -/
private theorem fibrewiseVeryAmple_pushforwardBaseChange
    {S : Scheme.{0}} {n : ℕ} (P : PointedPrestableFamily S n)
    (A : InvertibleSheaf P.total) (r : ℕ)
    (hfib : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      let Cₛ := Limits.pullback P.toBase s
      letI : Cₛ.Over (Spec (.of K)) := ⟨Limits.pullback.snd P.toBase s⟩
      ∃ L : InvertibleSheaf Cₛ, IsVeryAmple K Cₛ L ∧
        Nonempty (L ≅ (InvertibleSheaf.pullback (Limits.pullback.fst P.toBase s)).obj A) ∧
        Subsingleton (Scheme.Modules.Cohomology L.obj 1) ∧
        Module.finrank K (Scheme.Modules.Cohomology L.obj 0) = r) :
    let π := P.toBase
    let F := (Scheme.Modules.pushforward π).obj A.obj
    Scheme.Modules.isFiniteLocallyFree S F ∧
      ∀ (T : Scheme) (g : T ⟶ S),
        IsIso ((Scheme.Modules.pushforwardBaseChange
          (CommSq.mk (pullback.condition (f := π) (g := g)))).app A.obj) := by
  intro π F
  have : PrestableFamily π := P.prestableFamily
  have hA : Scheme.Modules.isFiniteLocallyFree _ A.obj :=
    ((InvertibleSheaf.toFiniteLocallyFree _).obj A).property
  have hGeom : ∀ (K : Type) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      let C_K := pullback π g
      let p := pullback.fst π g
      letI : C_K.Over (Spec (.of K)) := ⟨pullback.snd π g⟩
      let A_K := (InvertibleSheaf.pullback p).obj A
      (∀ i : ℕ, 1 ≤ i → Subsingleton (Scheme.Modules.Cohomology A_K.obj i)) ∧
        Module.finrank K (Scheme.Modules.Cohomology A_K.obj 0) = r := by
    intro K _ _ g C_K p
    let : C_K.Over (Spec (.of K)) := ⟨pullback.snd π g⟩
    intro A_K
    have : PrestableFamily (C_K ↘ Spec (.of K)) := (P.pullback g).prestableFamily
    have hFD := hfib K g
    dsimp only at hFD
    obtain ⟨L, _hLVA, ⟨ePol⟩, hL1, hL0⟩ := hFD
    let eObj : L.obj ≅ A_K.obj := (ObjectProperty.ι _).mapIso ePol
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso K eObj 1).toEquiv.subsingleton_congr.mp hL1
      · have hnoeth : TopologicalSpace.NoetherianSpace C_K := by
          have : IsLocallyNoetherian C_K :=
            LocallyOfFiniteType.isLocallyNoetherian (C_K ↘ Spec (.of K))
          have : CompactSpace C_K :=
            QuasiCompact.compactSpace_of_compactSpace (C_K ↘ Spec (.of K))
          have : IsNoetherian C_K := {}
          infer_instance
        have hnodal :=
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.prestableFamily_geometricFiber_nodal
            π K g
        have hdim : topologicalKrullDim C_K ≤ 1 := by
          rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
          refine iSup_le fun Z ↦ ?_
          exact le_of_eq (hnodal.2.1 Z.1 Z.2)
        exact HodgeAtoms.noetherian_dim_one_cohomology_vanishes C_K hdim
          ((SheafOfModules.toSheaf C_K.ringCatSheaf).obj A_K.obj) j (by omega)
    · rw [← (Scheme.Modules.cohomologyBaseLinearEquivOfIso K eObj 0).finrank_eq]
      exact hL0
  have hFibre : ∀ (s : S) (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (π.fiberι s)).obj A.obj) i) := by
    intro s j hj
    let K := AlgebraicClosure (S.residueField s)
    let φ : Spec (.of K) ⟶ Spec (S.residueField s) :=
      Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) K))
    let g : Spec (.of K) ⟶ S := φ ≫ S.fromSpecResidueField s
    let C_K := pullback π g
    let p : C_K ⟶ P.total := pullback.fst π g
    let π_K : C_K ⟶ Spec (.of K) := pullback.snd π g
    let : C_K.Over (Spec (.of K)) := ⟨π_K⟩
    let := π.fiberOverSpecResidueField s
    have hFibPB : IsPullback (π.fiberι s) (π.fiberToSpecResidueField s) π
        (S.fromSpecResidueField s) :=
      IsPullback.of_hasPullback π (S.fromSpecResidueField s)
    have hTotPB : IsPullback p π_K π (φ ≫ S.fromSpecResidueField s) :=
      IsPullback.of_hasPullback π g
    let q : C_K ⟶ π.fiber s :=
      hFibPB.lift p (π_K ≫ φ) (by simpa [Category.assoc] using hTotPB.w)
    have hq_fst : q ≫ π.fiberι s = p := hFibPB.lift_fst _ _ _
    have hq_snd : q ≫ π.fiberToSpecResidueField s = π_K ≫ φ := hFibPB.lift_snd _ _ _
    have hPB : IsPullback q π_K (π.fiberToSpecResidueField s) φ :=
      IsPullback.of_right (by simpa [hq_fst] using hTotPB) hq_snd hFibPB
    have : ((Scheme.Modules.pullback (π.fiberι s)).obj A.obj).IsQuasicoherent := by
      have : A.obj.IsQuasicoherent :=
        InvertibleSheaf.isQuasicoherent_obj A
      infer_instance
    have : CompactSpace (π.fiber s) :=
      QuasiCompact.compactSpace_of_compactSpace (π.fiberToSpecResidueField s)
    have : QuasiSeparatedSpace (π.fiber s) :=
      quasiSeparatedSpace_of_quasiSeparated (π.fiberToSpecResidueField s)
    have eBC := cohomologyBaseChangeLinearEquiv (R := S.residueField s) (R' := K) hPB
      ((Scheme.Modules.pullback (π.fiberι s)).obj A.obj) j
    have eCoeff :
        (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback (π.fiberι s)).obj A.obj) ≅
          ((InvertibleSheaf.pullback p).obj A).obj :=
      (Scheme.Modules.pullbackComp q (π.fiberι s)).app A.obj ≪≫
        (Scheme.Modules.pullbackCongr hq_fst).app A.obj ≪≫
        eqToIso (InvertibleSheaf.pullback_obj_obj p _).symm
    have hSubK : Subsingleton (Scheme.Modules.Cohomology
        ((InvertibleSheaf.pullback p).obj A).obj j) :=
      (hGeom K g).1 j hj
    have hSubT : Subsingleton (TensorProduct (S.residueField s) K
        (Scheme.Modules.Cohomology ((Scheme.Modules.pullback (π.fiberι s)).obj A.obj) j)) := by
      have eIso := Scheme.Modules.cohomologyBaseLinearEquivOfIso K eCoeff j
      exact (eBC.trans eIso).toEquiv.subsingleton_congr.mpr hSubK
    exact (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right _ _).mp hSubT
  obtain ⟨hF, hAcyclic, _⟩ := acyclicPushforwardBaseChange π A.obj hA hFibre
  haveI : A.obj.IsQuasicoherent :=
    InvertibleSheaf.isQuasicoherent_obj A
  have hDiag : IsAffineHom (pullback.diagonal π) := by
    have hSeparated : IsSeparated π := inferInstance
    letI : IsClosedImmersion (pullback.diagonal π) :=
      hSeparated.isClosedImmersion_diagonal
    infer_instance
  have hRelativeFlat : ∀ (U : S.Opens) (hU : IsAffineOpen U)
      (V : P.total.Opens) (hV : IsAffineOpen V) (hVU : V ≤ π ⁻¹ᵁ U),
      letI : Module Γ(S, U) Γ(A.obj, V) :=
        Module.compHom _ (π.appLE U V hVU).hom
      Module.Flat Γ(S, U) Γ(A.obj, V) := by
    intro U hU V hV hVU
    letI : Algebra Γ(S, U) Γ(P.total, V) :=
      (π.appLE U V hVU).hom.toAlgebra
    letI : Module Γ(S, U) Γ(A.obj, V) :=
      Module.compHom _ (π.appLE U V hVU).hom
    have hScalar : IsScalarTower Γ(S, U) Γ(P.total, V) Γ(A.obj, V) :=
      IsScalarTower.of_compHom _ _ _
    have hBase : Module.Flat Γ(S, U) Γ(P.total, V) :=
      π.flat_appLE hU hV hVU
    have hSections : Module.Finite Γ(P.total, V) Γ(A.obj, V) ∧
        Module.Projective Γ(P.total, V) Γ(A.obj, V) :=
      (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen A.obj).mp hA V hV
    letI : Module.Projective Γ(P.total, V) Γ(A.obj, V) := hSections.2
    have hCoefficients : Module.Flat Γ(P.total, V) Γ(A.obj, V) := inferInstance
    exact Module.Flat.trans Γ(S, U) Γ(P.total, V) Γ(A.obj, V)
  refine ⟨hF, fun T g ↦ ?_⟩
  exact (acyclicFlatPushforwardComparison (IsPullback.of_hasPullback π g) hDiag A.obj
    hRelativeFlat hAcyclic).1

/-- For such a sheaf, evaluation from the pushforward is surjective and the induced morphism to
the projective bundle of the pushforward is a closed immersion. -/
private theorem fibrewiseVeryAmple_evaluationClosedImmersion
    {S : Scheme.{0}} {n : ℕ} (P : PointedPrestableFamily S n)
    (A : InvertibleSheaf P.total) (r : ℕ)
    (hfib : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      let Cₛ := Limits.pullback P.toBase s
      letI : Cₛ.Over (Spec (.of K)) := ⟨Limits.pullback.snd P.toBase s⟩
      ∃ L : InvertibleSheaf Cₛ, IsVeryAmple K Cₛ L ∧
        Nonempty (L ≅ (InvertibleSheaf.pullback (Limits.pullback.fst P.toBase s)).obj A) ∧
        Subsingleton (Scheme.Modules.Cohomology L.obj 1) ∧
        Module.finrank K (Scheme.Modules.Cohomology L.obj 0) = r) :
    let π := P.toBase
    let E := (Scheme.Modules.pushforward π).obj A.obj
    let ev := (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app A.obj
    letI : A.obj.IsQuasicoherent := inferInstance
    letI : E.IsQuasicoherent := inferInstance
    ∃ (hEv : Epi ev) (hA : IsIso A.obj.projectiveBundleπ),
      letI := hEv
      letI := hA
      ∃ _hj : (inv A.obj.projectiveBundleπ ≫
          Scheme.Modules.projectiveBundleMap π E A.obj ev) ≫ E.projectiveBundleπ = π,
        IsClosedImmersion (inv A.obj.projectiveBundleπ ≫
          Scheme.Modules.projectiveBundleMap π E A.obj ev) := by
  dsimp only
  set π := P.toBase with hπ
  set E := (Scheme.Modules.pushforward π).obj A.obj
  set ev := (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app A.obj
  obtain ⟨hE_flf, hBC⟩ := fibrewiseVeryAmple_pushforwardBaseChange P A r hfib
  have hProjMap_π :
      ∀ {X Y : Scheme} (g : Y ⟶ X) (M : X.Modules) (N : Y.Modules)
        [M.IsQuasicoherent] [N.IsQuasicoherent]
        (φ : (Scheme.Modules.pullback g).obj M ⟶ N) [Epi φ],
        Scheme.Modules.projectiveBundleMap g M N φ ≫ M.projectiveBundleπ =
          N.projectiveBundleπ ≫ g := by
    intro X Y g M N _ _ φ _
    have hChoose : ∀ {Q : (N.projectiveBundle ⟶ M.projectiveBundle) → Prop}
        (h : ∃ x, (x ≫ M.projectiveBundleπ = N.projectiveBundleπ ≫ g) ∧ Q x),
        Classical.choose h ≫ M.projectiveBundleπ = N.projectiveBundleπ ≫ g :=
      fun h => (Classical.choose_spec h).1
    unfold Scheme.Modules.projectiveBundleMap
    dsimp
    exact hChoose _
  have hCounitBC :
      ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
        let p := pullback.fst π s
        let πₛ := pullback.snd π s
        let w : CommSq p πₛ π s := CommSq.mk pullback.condition
        let bc := (Scheme.Modules.pushforwardBaseChange w).app A.obj
        let evₛ := (Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.app
          ((Scheme.Modules.pullback p).obj A.obj)
        (Scheme.Modules.pullbackComp p π).inv.app E ≫ (Scheme.Modules.pullback p).map ev =
          (Scheme.Modules.pullbackCongr w.w).hom.app E ≫
          (Scheme.Modules.pullbackComp πₛ s).inv.app E ≫
          (Scheme.Modules.pullback πₛ).map bc ≫ evₛ := by
    intro K _ _ s
    dsimp only
    let p := pullback.fst π s
    let πₛ := pullback.snd π s
    let w : CommSq p πₛ π s := CommSq.mk pullback.condition
    let bc := (Scheme.Modules.pushforwardBaseChange w).app A.obj
    let evₛ := (Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.app
      ((Scheme.Modules.pullback p).obj A.obj)
    refine Scheme.Modules.pullback_hom_ext fun U x => ?_
    have hL := Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections p π ev (𝟙 _) U x
    have hev_x : ev.app (π ⁻¹ᵁ U) (π.pullbackSections E U x) = x := by
      have h1 := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply π ev U x
      rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components] at h1
      exact h1.symm
    have hLHS : ((Scheme.Modules.pullbackComp p π).inv.app E ≫
        (Scheme.Modules.pullback p).map ev).app ((p ≫ π) ⁻¹ᵁ U)
          ((p ≫ π).pullbackSections E U x) =
        p.pullbackSections A.obj (π ⁻¹ᵁ U) x := by
      rw [Category.comp_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hL
      exact hL.trans (congrArg (p.pullbackSections A.obj (π ⁻¹ᵁ U)) hev_x)
    have hevₛ_y : ∀ y : Γ((Scheme.Modules.pushforward πₛ).obj ((Scheme.Modules.pullback p).obj A.obj),
        s ⁻¹ᵁ U),
        evₛ.app (πₛ ⁻¹ᵁ (s ⁻¹ᵁ U)) (πₛ.pullbackSections _ (s ⁻¹ᵁ U) y) = y := by
      intro y
      have h1 := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply πₛ evₛ (s ⁻¹ᵁ U) y
      rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components] at h1
      exact h1.symm
    have hR2 := Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections πₛ s bc evₛ U x
    have hBCx := Scheme.Modules.pushforwardBaseChange_app_app_pullbackSections w A.obj U x
    have hOpenEq : (p ≫ π) ⁻¹ᵁ U = (πₛ ≫ s) ⁻¹ᵁ U := by rw [w.w]
    have hR : ((Scheme.Modules.pullbackCongr w.w).hom.app E ≫
        (Scheme.Modules.pullbackComp πₛ s).inv.app E ≫
        (Scheme.Modules.pullback πₛ).map bc ≫ evₛ).app ((p ≫ π) ⁻¹ᵁ U)
          ((p ≫ π).pullbackSections E U x) =
        p.pullbackSections A.obj (π ⁻¹ᵁ U) x := by
      have hR1 := Scheme.Hom.pullbackSectionsLE_congr (p ≫ π) E U ((p ≫ π) ⁻¹ᵁ U) le_rfl w.w x
      rw [Scheme.Hom.pullbackSectionsLE_self] at hR1
      have hhomEq : (homOfLE (by simp [← w.w] : (p ≫ π) ⁻¹ᵁ U ≤ (πₛ ≫ s) ⁻¹ᵁ U) :
          (p ≫ π) ⁻¹ᵁ U ⟶ (πₛ ≫ s) ⁻¹ᵁ U) = eqToHom hOpenEq := Subsingleton.elim _ _
      have hR1' : ((Scheme.Modules.pullbackCongr w.w).hom.app E).app ((p ≫ π) ⁻¹ᵁ U)
          ((p ≫ π).pullbackSections E U x) =
          ((Scheme.Modules.pullback (πₛ ≫ s)).obj E).presheaf.map
            (eqToHom hOpenEq).op ((πₛ ≫ s).pullbackSections E U x) := by
        simpa only [Scheme.Hom.pullbackSectionsLE_apply, hhomEq] using hR1
      let ψ := (Scheme.Modules.pullbackComp πₛ s).inv.app E ≫
        (Scheme.Modules.pullback πₛ).map bc ≫ evₛ
      have hnat := PresheafOfModules.naturality_apply ψ.val
        (eqToHom hOpenEq).op ((πₛ ≫ s).pullbackSections E U x)
      have hstep1 : ((Scheme.Modules.pullbackCongr w.w).hom.app E ≫ ψ).app ((p ≫ π) ⁻¹ᵁ U)
            ((p ≫ π).pullbackSections E U x) =
          ((Scheme.Modules.pullback p).obj A.obj).presheaf.map
            (eqToHom hOpenEq).op
            (ψ.app ((πₛ ≫ s) ⁻¹ᵁ U) ((πₛ ≫ s).pullbackSections E U x)) := by
        rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hR1']
        exact hnat
      have hstep2 : ψ.app ((πₛ ≫ s) ⁻¹ᵁ U) ((πₛ ≫ s).pullbackSections E U x) =
          ((Scheme.Modules.pullback p).obj A.obj).presheaf.map
            (eqToHom (by rw [← Scheme.Hom.comp_preimage, ← w.w, Scheme.Hom.comp_preimage])).op
            (p.pullbackSections A.obj (π ⁻¹ᵁ U) x) :=
        hR2.trans ((hevₛ_y _).trans hBCx)
      refine hstep1.trans ((congrArg _ hstep2).trans ?_)
      rw [← ((Scheme.Modules.pullback p).obj A.obj).presheaf.map_comp_apply]
      generalize (eqToHom (by rw [← Scheme.Hom.comp_preimage, ← w.w,
        Scheme.Hom.comp_preimage]) : πₛ ⁻¹ᵁ (s ⁻¹ᵁ U) ⟶ p ⁻¹ᵁ (π ⁻¹ᵁ U)).op ≫
        (eqToHom hOpenEq).op = fOpen
      rw [Subsingleton.elim fOpen (𝟙 _)]
      exact ConcreteCategory.congr_hom
        (((Scheme.Modules.pullback p).obj A.obj).presheaf.map_id _) _
    exact hLHS.trans hR.symm
  have hEv : Epi ev := by
    have hA_ft : A.obj.IsFiniteType := by
      obtain ⟨q, -, hq⟩ :=
        (_root_.SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
          A.obj).mp ((InvertibleSheaf.toFiniteLocallyFree _).obj A).property
      exact q.isFiniteType
    refine epi_of_geometricFiber_epi π ((Scheme.Modules.pullback π).obj E) A.obj ev ?_
    intro K _ _ s
    let p := pullback.fst π s
    let πₛ := pullback.snd π s
    let : (pullback π s).Over (Spec (.of K)) := ⟨πₛ⟩
    let w : CommSq p πₛ π s := CommSq.mk pullback.condition
    have : PrestableFamily π := P.prestableFamily
    have : IsProper π := inferInstance
    have : IsProper πₛ := inferInstance
    have hFD := hfib K s
    dsimp only at hFD
    obtain ⟨Lₛ, hLₛVA, ⟨ePol⟩, -, -⟩ := hFD
    obtain ⟨hEvL, -, -⟩ := isVeryAmple_evaluation_closedImmersion Lₛ hLₛVA
    have : Epi ((Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.app Lₛ.obj) := hEvL
    have hEvₛ : Epi ((Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.app
        ((Scheme.Modules.pullback p).obj A.obj)) := by
      let eObj : Lₛ.obj ≅ (Scheme.Modules.pullback p).obj A.obj := (ObjectProperty.ι _).mapIso ePol
      have hnat := (Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.naturality eObj.hom
      dsimp only [Functor.comp_map, Functor.id_map] at hnat
      have : Epi ((Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.app Lₛ.obj ≫
          eObj.hom) := epi_comp _ _
      rw [← hnat] at this
      exact epi_of_epi ((Scheme.Modules.pullback πₛ).map ((Scheme.Modules.pushforward πₛ).map
        eObj.hom)) _
    have : IsIso ((Scheme.Modules.pushforwardBaseChange w).app A.obj) := hBC (Spec (.of K)) s
    have hEq := hCounitBC K s
    have hEpiComp : Epi ((Scheme.Modules.pullbackComp p π).inv.app E ≫
        (Scheme.Modules.pullback p).map ev) := by
      rw [hEq]
      have : Epi ((Scheme.Modules.pullback πₛ).map
          ((Scheme.Modules.pushforwardBaseChange w).app A.obj) ≫
          (Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.app
            ((Scheme.Modules.pullback p).obj A.obj)) := epi_comp _ _
      have : Epi ((Scheme.Modules.pullbackComp πₛ s).inv.app E ≫
          (Scheme.Modules.pullback πₛ).map
            ((Scheme.Modules.pushforwardBaseChange w).app A.obj) ≫
          (Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.app
            ((Scheme.Modules.pullback p).obj A.obj)) := epi_comp _ _
      exact epi_comp _ _
    have hFact : (Scheme.Modules.pullback p).map ev =
        (Scheme.Modules.pullbackComp p π).hom.app E ≫
          ((Scheme.Modules.pullbackComp p π).inv.app E ≫ (Scheme.Modules.pullback p).map ev) := by
      rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
    rw [hFact]
    exact epi_comp _ _
  have hAiso : IsIso A.obj.projectiveBundleπ := invertibleSheaf_projectiveBundleπ_isIso A
  refine ⟨hEv, hAiso, ?_⟩
  have : Epi ev := hEv
  have : IsIso A.obj.projectiveBundleπ := hAiso
  set j := inv A.obj.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap π E A.obj ev
  have hj : j ≫ E.projectiveBundleπ = π := by
    rw [show j = inv A.obj.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap π E A.obj ev from rfl,
      Category.assoc, hProjMap_π, IsIso.inv_hom_id_assoc]
  refine ⟨hj, ?_⟩
  have hjClosed : IsClosedImmersion j := by
    have : PrestableFamily π := P.prestableFamily
    have : IsProper π := inferInstance
    have : SheafOfModules.IsFiniteType E := by
      obtain ⟨q, -, hq⟩ :=
        (_root_.SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType E).mp
          hE_flf
      exact q.isFiniteType
    have : IsProper E.projectiveBundleπ := Scheme.Modules.isProper_projectiveBundleπ E
    have : IsProper (j ≫ E.projectiveBundleπ) := by rw [hj]; infer_instance
    have : IsProper j := IsProper.of_comp j E.projectiveBundleπ
    refine isClosedImmersion_of_isProper_of_geometricFiber π E.projectiveBundleπ j hj ?_
    intro K _ _ s
    let p := pullback.fst π s
    let πₛ := pullback.snd π s
    let : (pullback π s).Over (Spec (.of K)) := ⟨πₛ⟩
    let w : CommSq p πₛ π s := CommSq.mk pullback.condition
    have : IsProper πₛ := inferInstance
    have hFD := hfib K s
    dsimp only at hFD
    obtain ⟨Lₛ, hLₛVA, ⟨ePol⟩, -, -⟩ := hFD
    let Eₛ := (Scheme.Modules.pushforward πₛ).obj Lₛ.obj
    have : Eₛ.IsQuasicoherent := inferInstance
    obtain ⟨hEvₛ, hLₛIso, hjₛClosed⟩ := isVeryAmple_evaluation_closedImmersion Lₛ hLₛVA
    have : Epi ((Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.app Lₛ.obj) := hEvₛ
    have : IsIso Lₛ.obj.projectiveBundleπ := hLₛIso
    let evₛ := (Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.app Lₛ.obj
    let jₛ := inv Lₛ.obj.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap πₛ Eₛ Lₛ.obj evₛ
    let eObj : Lₛ.obj ≅ (Scheme.Modules.pullback p).obj A.obj := (ObjectProperty.ι _).mapIso ePol
    have hBCIso : IsIso ((Scheme.Modules.pushforwardBaseChange w).app A.obj) := hBC (Spec (.of K)) s
    let bcIso : (Scheme.Modules.pullback s).obj E ≅ Eₛ :=
      (@asIso _ _ _ _ ((Scheme.Modules.pushforwardBaseChange w).app A.obj) hBCIso) ≪≫
        (Scheme.Modules.pushforward πₛ).mapIso eObj.symm
    have hPbE := Stack.projectiveBundleMap_ofIso_isPullback s E Eₛ bcIso
    let mE : Eₛ.projectiveBundle ⟶ E.projectiveBundle :=
      Scheme.Modules.projectiveBundleMap s E Eₛ bcIso.hom
    let mA : Lₛ.obj.projectiveBundle ⟶ A.obj.projectiveBundle :=
      Scheme.Modules.projectiveBundleMap p A.obj Lₛ.obj eObj.inv
    have hBCeq : (Scheme.Modules.pullbackComp p π).inv.app E ≫
          (Scheme.Modules.pullback p).map ev ≫ eObj.inv =
        (Scheme.Modules.pullbackCongr w.w).hom.app E ≫
          (Scheme.Modules.pullbackComp πₛ s).inv.app E ≫
          (Scheme.Modules.pullback πₛ).map bcIso.hom ≫ evₛ := by
      have h0 := hCounitBC K s
      dsimp only at h0
      have hnat := (Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.naturality eObj.inv
      dsimp only [Functor.comp_map, Functor.id_map] at hnat
      calc (Scheme.Modules.pullbackComp p π).inv.app E ≫
              (Scheme.Modules.pullback p).map ev ≫ eObj.inv
          = ((Scheme.Modules.pullbackComp p π).inv.app E ≫
              (Scheme.Modules.pullback p).map ev) ≫ eObj.inv := (Category.assoc _ _ _).symm
        _ = ((Scheme.Modules.pullbackCongr w.w).hom.app E ≫
              (Scheme.Modules.pullbackComp πₛ s).inv.app E ≫
              (Scheme.Modules.pullback πₛ).map ((Scheme.Modules.pushforwardBaseChange w).app A.obj) ≫
              (Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.app
                ((Scheme.Modules.pullback p).obj A.obj)) ≫ eObj.inv := by rw [h0]
        _ = (Scheme.Modules.pullbackCongr w.w).hom.app E ≫
              (Scheme.Modules.pullbackComp πₛ s).inv.app E ≫
              (Scheme.Modules.pullback πₛ).map ((Scheme.Modules.pushforwardBaseChange w).app A.obj) ≫
              ((Scheme.Modules.pullbackPushforwardAdjunction πₛ).counit.app
                ((Scheme.Modules.pullback p).obj A.obj) ≫ eObj.inv) := by
              simp only [Category.assoc]
        _ = (Scheme.Modules.pullbackCongr w.w).hom.app E ≫
              (Scheme.Modules.pullbackComp πₛ s).inv.app E ≫
              (Scheme.Modules.pullback πₛ).map ((Scheme.Modules.pushforwardBaseChange w).app A.obj) ≫
              ((Scheme.Modules.pullback πₛ).map ((Scheme.Modules.pushforward πₛ).map eObj.inv) ≫
                evₛ) := by rw [← hnat]
        _ = (Scheme.Modules.pullbackCongr w.w).hom.app E ≫
              (Scheme.Modules.pullbackComp πₛ s).inv.app E ≫
              (Scheme.Modules.pullback πₛ).map bcIso.hom ≫ evₛ := by
              simp only [bcIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom,
                Functor.map_comp, Category.assoc]
    have hEpiLeft : Epi ((Scheme.Modules.pullbackComp p π).inv.app E ≫
        (Scheme.Modules.pullback p).map ev ≫ eObj.inv) := by
      rw [hBCeq]
      have : Epi ((Scheme.Modules.pullback πₛ).map bcIso.hom ≫ evₛ) := epi_comp _ _
      have : Epi ((Scheme.Modules.pullbackComp πₛ s).inv.app E ≫
          (Scheme.Modules.pullback πₛ).map bcIso.hom ≫ evₛ) := epi_comp _ _
      exact epi_comp _ _
    have hEpiRight : Epi ((Scheme.Modules.pullbackComp πₛ s).inv.app E ≫
        (Scheme.Modules.pullback πₛ).map bcIso.hom ≫ evₛ) := by
      have : Epi ((Scheme.Modules.pullback πₛ).map bcIso.hom ≫ evₛ) := epi_comp _ _
      exact epi_comp _ _
    have hCompLeft : mA ≫ Scheme.Modules.projectiveBundleMap π E A.obj ev =
        Scheme.Modules.projectiveBundleMap (p ≫ π) E Lₛ.obj
          ((Scheme.Modules.pullbackComp p π).inv.app E ≫ (Scheme.Modules.pullback p).map ev ≫ eObj.inv) :=
      projectiveBundleMap_comp_pullback p π E A.obj Lₛ.obj ev eObj.inv
    have hCompRight : Scheme.Modules.projectiveBundleMap πₛ Eₛ Lₛ.obj evₛ ≫ mE =
        Scheme.Modules.projectiveBundleMap (πₛ ≫ s) E Lₛ.obj
          ((Scheme.Modules.pullbackComp πₛ s).inv.app E ≫
            (Scheme.Modules.pullback πₛ).map bcIso.hom ≫ evₛ) :=
      projectiveBundleMap_comp_pullback πₛ s E Eₛ Lₛ.obj bcIso.hom evₛ
    have hCongr : Scheme.Modules.projectiveBundleMap (p ≫ π) E Lₛ.obj
          ((Scheme.Modules.pullbackComp p π).inv.app E ≫ (Scheme.Modules.pullback p).map ev ≫ eObj.inv) =
        Scheme.Modules.projectiveBundleMap (πₛ ≫ s) E Lₛ.obj
          ((Scheme.Modules.pullbackComp πₛ s).inv.app E ≫
            (Scheme.Modules.pullback πₛ).map bcIso.hom ≫ evₛ) := by
      refine projectiveBundleMap_congr_pullback w.w.symm _ _ ?_
      rw [hBCeq, ← Category.assoc]
      have : (Scheme.Modules.pullbackCongr w.w.symm).hom.app E ≫
          (Scheme.Modules.pullbackCongr w.w).hom.app E = 𝟙 _ := by
        simp [Scheme.Modules.pullbackCongr]
      rw [this, Category.id_comp]
    have hComm : jₛ ≫ mE = p ≫ j := by
      have hmA_π : mA ≫ A.obj.projectiveBundleπ = Lₛ.obj.projectiveBundleπ ≫ p :=
        hProjMap_π p A.obj Lₛ.obj eObj.inv
      have hinvA : inv Lₛ.obj.projectiveBundleπ ≫ mA = p ≫ inv A.obj.projectiveBundleπ := by
        rw [IsIso.inv_comp_eq, ← Category.assoc, ← hmA_π, Category.assoc, IsIso.hom_inv_id,
          Category.comp_id]
      calc jₛ ≫ mE
          = inv Lₛ.obj.projectiveBundleπ ≫
              (Scheme.Modules.projectiveBundleMap πₛ Eₛ Lₛ.obj evₛ ≫ mE) := Category.assoc _ _ _
        _ = inv Lₛ.obj.projectiveBundleπ ≫
              (mA ≫ Scheme.Modules.projectiveBundleMap π E A.obj ev) := by
              rw [hCompRight, ← hCongr, ← hCompLeft]
        _ = (inv Lₛ.obj.projectiveBundleπ ≫ mA) ≫
              Scheme.Modules.projectiveBundleMap π E A.obj ev := (Category.assoc _ _ _).symm
        _ = p ≫ j := by rw [hinvA, Category.assoc]
    have hjₛ_π : jₛ ≫ Eₛ.projectiveBundleπ = πₛ := by
      dsimp only [jₛ]
      rw [Category.assoc, hProjMap_π, IsIso.inv_hom_id_assoc]
    have hPullEq : jₛ ≫ hPbE.isoPullback.hom =
        pullback.map π s E.projectiveBundleπ s j (𝟙 (Spec (.of K))) (𝟙 S)
          (by rw [Category.comp_id, hj]) (Category.comp_id s) := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hPbE.isoPullback_hom_fst, hComm, pullback.lift_fst]
      · rw [Category.assoc, hPbE.isoPullback_hom_snd, hjₛ_π, pullback.lift_snd, Category.comp_id]
    rw [← hPullEq]
    have : IsClosedImmersion jₛ := hjₛClosed
    infer_instance
  exact hjClosed

/-- If the automorphism of the pushforward induced by `α` is the identity, then the
projective-bundle map of `α` followed by the evaluation projective-bundle map is that
evaluation map itself. -/
private theorem fibrewiseVeryAmple_action_projectiveBundleMap_comp {X S : Scheme.{0}} {π : X ⟶ S} {c : X ⟶ X}
    (h : c ≫ π = π) (A : X.Modules) [A.IsQuasicoherent]
    [((Scheme.Modules.pushforward π).obj A).IsQuasicoherent]
    (α : (Scheme.Modules.pullback c).obj A ⟶ A) [IsIso α]
    [Epi ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app A)]
    (hact : (Scheme.Modules.pushforward π).map
        ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app A ≫
          (Scheme.Modules.pushforward c).map α) ≫
        (Scheme.Modules.pushforwardComp c π).hom.app A ≫
        (Scheme.Modules.pushforwardCongr h).hom.app A =
      𝟙 ((Scheme.Modules.pushforward π).obj A)) :
    Scheme.Modules.projectiveBundleMap c A A α ≫
        Scheme.Modules.projectiveBundleMap π ((Scheme.Modules.pushforward π).obj A) A
          ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app A) =
      Scheme.Modules.projectiveBundleMap π ((Scheme.Modules.pushforward π).obj A) A
        ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app A) := by
  set E := (Scheme.Modules.pushforward π).obj A
  set ev := (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app A
  have hθ : (Scheme.Modules.pullbackCongr h).hom.app E ≫ ev =
      (Scheme.Modules.pullbackComp c π).inv.app E ≫ (Scheme.Modules.pullback c).map ev ≫
        α := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction (c ≫ π)).homEquiv E A).injective
    have hL : (Scheme.Modules.pullbackPushforwardAdjunction (c ≫ π)).homEquiv E A
        ((Scheme.Modules.pullbackCongr h).hom.app E ≫ ev) =
        (Scheme.Modules.pushforwardCongr h).inv.app A := by
      have hsymm : ((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv E A).symm
          (𝟙 E) = ev := by
        rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
      have h1 := Stacks.EtaleCohomology.conjugateEquiv_homEquiv_symm
        (Scheme.Modules.pullbackPushforwardAdjunction π)
        (Scheme.Modules.pullbackPushforwardAdjunction (c ≫ π))
        (Scheme.Modules.pullbackCongr h).hom
        (𝟙 E)
      rw [Stacks.Descent.conjugateEquiv_pullbackCongr_hom h, Category.id_comp, hsymm] at h1
      rw [h1]
      exact Equiv.apply_symm_apply _ _
    have hR : (Scheme.Modules.pullbackPushforwardAdjunction (c ≫ π)).homEquiv E A
        ((Scheme.Modules.pullbackComp c π).inv.app E ≫ (Scheme.Modules.pullback c).map ev ≫
          α) =
        (Scheme.Modules.pushforwardCongr h).inv.app A := by
      have h2 := Stacks.EtaleCohomology.conjugateEquiv_homEquiv_symm
        ((Scheme.Modules.pullbackPushforwardAdjunction π).comp
          (Scheme.Modules.pullbackPushforwardAdjunction c))
        (Scheme.Modules.pullbackPushforwardAdjunction (c ≫ π))
        (Scheme.Modules.pullbackComp c π).inv
        (((Scheme.Modules.pullbackPushforwardAdjunction π).comp
          (Scheme.Modules.pullbackPushforwardAdjunction c)).homEquiv E A
            ((Scheme.Modules.pullback c).map ev ≫ α))
      simp only [Equiv.symm_apply_apply] at h2
      rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h2
      have hevAdj : (Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv E A ev = 𝟙 E := by
        rw [Adjunction.homEquiv_unit]
        exact Adjunction.right_triangle_components _ _
      have hχ : ((Scheme.Modules.pullbackPushforwardAdjunction π).comp
            (Scheme.Modules.pullbackPushforwardAdjunction c)).homEquiv E A
            ((Scheme.Modules.pullback c).map ev ≫ α) =
          (Scheme.Modules.pushforward π).map
            ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app A ≫
              (Scheme.Modules.pushforward c).map α) := by
        calc ((Scheme.Modules.pullbackPushforwardAdjunction π).comp
              (Scheme.Modules.pullbackPushforwardAdjunction c)).homEquiv E A
              ((Scheme.Modules.pullback c).map ev ≫ α)
            = (Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv E
                ((Scheme.Modules.pushforward c).obj A)
                (ev ≫ (Scheme.Modules.pullbackPushforwardAdjunction c).homEquiv
                  A A α) := by
              rw [Adjunction.comp_homEquiv]
              simp only [Equiv.trans_apply]
              rw [Adjunction.homEquiv_naturality_left] <;> rfl
          _ = (Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv E A ev ≫
                (Scheme.Modules.pushforward π).map
                  ((Scheme.Modules.pullbackPushforwardAdjunction c).homEquiv
                    A A α) := by
            rw [Adjunction.homEquiv_naturality_right] <;> rfl
          _ = (Scheme.Modules.pushforward π).map
                ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app A ≫
                  (Scheme.Modules.pushforward c).map α) := by
              rw [hevAdj, Adjunction.homEquiv_unit, Category.id_comp]
      rw [hχ] at h2
      have hadj : (Scheme.Modules.pullbackPushforwardAdjunction (c ≫ π)).homEquiv E A
          ((Scheme.Modules.pullbackComp c π).inv.app E ≫ (Scheme.Modules.pullback c).map ev ≫
            α) =
          (Scheme.Modules.pushforward π).map
            ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app A ≫
              (Scheme.Modules.pushforward c).map α) ≫
            (Scheme.Modules.pushforwardComp c π).hom.app A := by
        rw [h2]
        exact Equiv.apply_symm_apply _ _
      rw [hadj]
      refine (cancel_mono ((Scheme.Modules.pushforwardCongr h).hom.app A)).mp ?_
      rw [Iso.inv_hom_id_app, Category.assoc]
      exact hact
    rw [hL, hR]
  haveI : Epi ((Scheme.Modules.pullbackComp c π).inv.app E ≫
      (Scheme.Modules.pullback c).map ev ≫ α) := by
    rw [← hθ]
    exact epi_comp _ _
  haveI : ((𝟭 X.Modules).obj A).IsQuasicoherent :=
    inferInstanceAs (SheafOfModules.IsQuasicoherent A)
  calc Scheme.Modules.projectiveBundleMap c A A α ≫
        Scheme.Modules.projectiveBundleMap π E A ev
      = Scheme.Modules.projectiveBundleMap (c ≫ π) E A
          ((Scheme.Modules.pullbackComp c π).inv.app E ≫ (Scheme.Modules.pullback c).map ev ≫
            α) :=
      projectiveBundleMap_comp_pullback c π E A A ev α
    _ = Scheme.Modules.projectiveBundleMap π E A ev :=
      (projectiveBundleMap_congr_pullback h ev _ hθ).symm

/-- Let `A` be an invertible sheaf on a pointed prestable family which is very ample on every
geometric fibre, with vanishing first cohomology and constant section rank there. A morphism `c`
of the total space over the base, together with an isomorphism `c^* A ≅ A` inducing the identity of
`π_* A`, is the identity. -/
@[blueprint "fibrewise_very_ample_pushforward_rigid"]
theorem eq_id_of_fibrewiseVeryAmple_pushforward_action
    {S : Scheme.{0}} {n : ℕ} (P : PointedPrestableFamily S n)
    (A : InvertibleSheaf P.total) (r : ℕ)
    (hfib : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      let Cₛ := Limits.pullback P.toBase s
      letI : Cₛ.Over (Spec (.of K)) := ⟨Limits.pullback.snd P.toBase s⟩
      ∃ L : InvertibleSheaf Cₛ, IsVeryAmple K Cₛ L ∧
        Nonempty (L ≅ (InvertibleSheaf.pullback (Limits.pullback.fst P.toBase s)).obj A) ∧
        Subsingleton (Scheme.Modules.Cohomology L.obj 1) ∧
        Module.finrank K (Scheme.Modules.Cohomology L.obj 0) = r)
    (c : P.total ⟶ P.total) (h : c ≫ P.toBase = P.toBase)
    (α : (Scheme.Modules.pullback c).obj A.obj ⟶ A.obj) [IsIso α]
    (hact : (Scheme.Modules.pushforward P.toBase).map
        ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app A.obj ≫
          (Scheme.Modules.pushforward c).map α) ≫
        (Scheme.Modules.pushforwardComp c P.toBase).hom.app A.obj ≫
        (Scheme.Modules.pushforwardCongr h).hom.app A.obj =
      𝟙 ((Scheme.Modules.pushforward P.toBase).obj A.obj)) :
    c = 𝟙 P.total := by
  have hC := fibrewiseVeryAmple_evaluationClosedImmersion P A r hfib
  dsimp only at hC
  obtain ⟨hEv, hAiso, _hj, hjClosed⟩ := hC
  set π := P.toBase
  haveI : Epi ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app A.obj) := hEv
  haveI : IsIso A.obj.projectiveBundleπ := hAiso
  set ev := (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app A.obj
  set j := inv A.obj.projectiveBundleπ ≫
    Scheme.Modules.projectiveBundleMap π ((Scheme.Modules.pushforward π).obj A.obj) A.obj ev with hjdef
  haveI : Epi α := IsIso.epi_of_iso α
  have hMcπ : Scheme.Modules.projectiveBundleMap c A.obj A.obj α ≫
        A.obj.projectiveBundleπ =
      A.obj.projectiveBundleπ ≫ c := by
    have hChoose : ∀ {Q : (A.obj.projectiveBundle ⟶ A.obj.projectiveBundle) → Prop}
        (h : ∃ x, (x ≫ A.obj.projectiveBundleπ = A.obj.projectiveBundleπ ≫ c) ∧ Q x),
        Classical.choose h ≫ A.obj.projectiveBundleπ = A.obj.projectiveBundleπ ≫ c :=
      fun h => (Classical.choose_spec h).1
    unfold Scheme.Modules.projectiveBundleMap
    dsimp
    exact hChoose _
  have hinv : c ≫ inv A.obj.projectiveBundleπ =
      inv A.obj.projectiveBundleπ ≫
        Scheme.Modules.projectiveBundleMap c A.obj A.obj α := by
    refine (cancel_mono A.obj.projectiveBundleπ).mp ?_
    calc (c ≫ inv A.obj.projectiveBundleπ) ≫ A.obj.projectiveBundleπ = c := by
          rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      _ = (inv A.obj.projectiveBundleπ ≫
            Scheme.Modules.projectiveBundleMap c A.obj A.obj α) ≫
            A.obj.projectiveBundleπ := by
          rw [Category.assoc, hMcπ, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  haveI : ((Scheme.Modules.pushforward π).obj A.obj).IsQuasicoherent := inferInstance
  have hjc : c ≫ j = j := by
    calc c ≫ j = inv A.obj.projectiveBundleπ ≫
          (Scheme.Modules.projectiveBundleMap c A.obj A.obj α ≫
            Scheme.Modules.projectiveBundleMap π ((Scheme.Modules.pushforward π).obj A.obj)
              A.obj ev) := by
          rw [hjdef, ← Category.assoc, hinv, Category.assoc]
      _ = inv A.obj.projectiveBundleπ ≫
            Scheme.Modules.projectiveBundleMap π ((Scheme.Modules.pushforward π).obj A.obj)
              A.obj ev :=
        congrArg _ (fibrewiseVeryAmple_action_projectiveBundleMap_comp h A.obj α hact)
      _ = j := hjdef.symm
  haveI : IsClosedImmersion j := hjClosed
  haveI : Mono j := inferInstance
  refine (cancel_mono j).mp ?_
  rw [Category.id_comp]
  exact hjc

end HodgeAtoms
