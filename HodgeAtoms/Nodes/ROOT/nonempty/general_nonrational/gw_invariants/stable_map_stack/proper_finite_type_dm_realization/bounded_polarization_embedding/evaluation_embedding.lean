module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_groupoids
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.pushforward_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology
import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.invertible_sheaf_projective_bundle_pi_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.closed_immersion_proj_base_change_very_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.epi_of_geometric_fiber_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.is_closed_immersion_of_is_proper_of_geometric_fiber
import Hironaka.Scheme.ProjectiveBundle.Proper
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.stableMapPolarizationPullbackIso
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Homology.Monoidal
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- For a stable genus-zero marked map to the embedded target, with constant geometric fibre
degree and `3 * d + n ≥ 3`, evaluation of the polarization is surjective. The induced map `j` to the
projective bundle of rank-one quotients, paired with the target map `f`, is a closed immersion
over the base. The construction of `j` uses the canonical identification of the projective
bundle of an invertible sheaf with its base. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding"]
theorem stableMapPolarization_evaluationEmbedding
    (Y : SmoothProjectiveComplexVariety) (S : Over (Spec (.of ℂ)))
    (N : ℕ) (i : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left]
    (n d : ℕ) (he : 3 ≤ 3 * d + n)
    (ξ : ObjectProperty.FullSubcategory fun η : Stack.MarkedMapObject Y.structureMap S.hom n =>
      PrestableMap.IsStableMap η.of.obj) :
    let H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
    let π := ξ.obj.of.obj.curve.toBase
    let f := ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom
    (∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let Cₛ := pullback π s
      letI : Cₛ.Over (Spec (.of K)) := ⟨pullback.snd π s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (pullback.fst π s ≫ f)).obj H) = (d : ℤ)) →
    let A := stableMapPolarization ξ.obj.of.obj.curve f H
    let E := (Scheme.Modules.pushforward π).obj A.obj
    let ev := (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app A.obj
    let hf : f ≫ Y.structureMap = π ≫ S.hom := by
      change (ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom) ≫ Y.structureMap =
        π ≫ S.hom
      rw [Category.assoc, pullback.condition, ← Category.assoc, ξ.obj.of.obj.w]
    letI : A.obj.IsQuasicoherent := inferInstance
    letI : E.IsQuasicoherent := inferInstance
    ∃ (hEv : Epi ev) (hA : IsIso A.obj.projectiveBundleπ),
      letI := hEv
      letI := hA
      let j := inv A.obj.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap π E A.obj ev
      ∃ hj : j ≫ E.projectiveBundleπ = π,
        IsClosedImmersion (pullback.lift (f := E.projectiveBundleπ ≫ S.hom)
          (g := Y.structureMap) j f (by rw [← Category.assoc, hj, hf])) := by
  dsimp only
  intro hDeg
  set H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
  set π := ξ.obj.of.obj.curve.toBase
  set f := ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom
  set A := stableMapPolarization ξ.obj.of.obj.curve f H
  set E := (Scheme.Modules.pushforward π).obj A.obj
  set ev := (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app A.obj
  have hf : f ≫ Y.structureMap = π ≫ S.hom := by
    change (ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom) ≫ Y.structureMap = π ≫ S.hom
    rw [Category.assoc, pullback.condition, ← Category.assoc, ξ.obj.of.obj.w]
  -- Step 0: pushforward bundle and base change from `pushforward_bundle`.
  set e : ℕ := 3 * d + n - 2
  have hFormula : e + 2 = 3 * d + n := by omega
  have he1 : 1 ≤ e := by omega
  have hPush := stableMapPolarization_pushforward n d e Y N i S ξ.obj
    ξ.property ξ.obj.of.property hDeg hFormula he1
  obtain ⟨⟨hE_flf, _hE_rank⟩, hBC⟩ := hPush
  -- Helper: projectiveBundleMap commutes with projectiveBundleπ.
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
  -- Step 1: On every geometric fiber, A_s is isomorphic to a very ample invertible sheaf.
  have hFiberVeryAmple :
      ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
        let Cₛ := pullback π s
        letI : Cₛ.Over (Spec (.of K)) := ⟨pullback.snd π s⟩
        ∃ L : InvertibleSheaf Cₛ,
          IsVeryAmple K Cₛ L ∧
          Nonempty (L ≅ (InvertibleSheaf.pullback (pullback.fst π s)).obj A) := by
    intro K _ _ s
    dsimp only
    let Cₛ := pullback π s
    let : Cₛ.Over (Spec (.of K)) := ⟨pullback.snd π s⟩
    let Yₛ := pullback (pullback.snd Y.structureMap S.hom) s
    let : Yₛ.Over (Spec (.of K)) := ⟨pullback.snd (pullback.snd Y.structureMap S.hom) s⟩
    let p_Y : Yₛ ⟶ Y.over.left :=
      pullback.fst (pullback.snd Y.structureMap S.hom) s ≫ pullback.fst Y.structureMap S.hom
    have hp_Y : IsPullback p_Y (Yₛ ↘ Spec (.of K)) Y.structureMap (s ≫ S.hom) :=
      (IsPullback.of_hasPullback (pullback.snd Y.structureMap S.hom) s).paste_horiz
        (IsPullback.of_hasPullback Y.structureMap S.hom)
    have hNonemptyYₛ : Nonempty Yₛ := by
      have : Nonempty Y.scheme := inferInstance
      have : Nonempty (Spec (.of K)) := inferInstance
      obtain ⟨y⟩ := ‹Nonempty Y.scheme›
      obtain ⟨k⟩ := ‹Nonempty (Spec (.of K))›
      obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := Y.structureMap) (g := s ≫ S.hom) y k (Subsingleton.elim _ _)
      exact ⟨hp_Y.isoPullback.inv z⟩
    let : GradedRing (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) :=
      MvPolynomial.gradedAlgebra
    have hi_hom : i.left ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ 0))) =
        Y.structureMap := by
      have hw : i.left ≫ (standardProjectiveO1 N).1.hom = Y.structureMap := i.w
      rw [← hw,
        show (standardProjectiveO1 N).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
      rfl
    let Hₛ : InvertibleSheaf Yₛ := (InvertibleSheaf.pullback p_Y).obj H
    have hHₛ : IsVeryAmple K Yₛ Hₛ := by
      let : Y.over.left.Over (Spec (.of ℂ)) := ⟨Y.structureMap⟩
      exact @closedImmersion_proj_baseChange_isVeryAmple ℂ K _ _ (s ≫ S.hom) N
        Y.over.left Yₛ _ _ hNonemptyYₛ i.left ‹IsClosedImmersion i.left› hi_hom p_Y hp_Y Hₛ
        ⟨(Scheme.Modules.pullbackComp p_Y i.left).app (standardProjectiveO1 N).2.obj⟩
    let ξₛ := ξ.obj.of.obj.pullback s
    have hStableₛ : PrestableMap.IsStableMap ξₛ := ξ.property.pullback s
    have hGenusₛ : Stack.GenusZero ξₛ.curve.toBase :=
      ξ.obj.of.property.of_isPullback (IsPullback.of_hasPullback π s)
    have hfₛ_eq : ξₛ.map ≫ p_Y = pullback.fst π s ≫ f :=
      (PrestableMap.pullback_map_fst_assoc ξ.obj.of.obj s _).trans (Category.assoc _ _ _)
    have hDegₛ : PrestableMap.degree K ξₛ (LineBundleClass.mk Hₛ) = (d : ℤ) := by
      have h1 := hDeg K s
      rw [PrestableMap.degree_def, LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
      have hiso : ((InvertibleSheaf.pullback ξₛ.map).obj Hₛ).obj ≅
          ((InvertibleSheaf.pullback (pullback.fst π s ≫ f)).obj H).obj :=
        (Scheme.Modules.pullbackComp ξₛ.map p_Y).app H.obj ≪≫
          (Scheme.Modules.pullbackCongr hfₛ_eq).app H.obj
      rw [InvertibleSheaf.eulerDegree_congr K hiso]
      exact h1
    have hCoh := fiberCohomology (K := K) (Y := Yₛ) n d e ξₛ.curve ξₛ.map ξₛ.w Hₛ hHₛ
      hDegₛ hFormula he1 hGenusₛ hStableₛ
    have hPolIso : stableMapPolarization ξₛ.curve ξₛ.map Hₛ ≅
        (InvertibleSheaf.pullback (pullback.fst π s)).obj A := by
      have h1 : (InvertibleSheaf.pullback (pullback.fst π s)).obj A ≅
          stableMapPolarization ξₛ.curve (pullback.fst π s ≫ f) H :=
        Stack.stableMapPolarizationPullbackIso ξ.obj.of.obj.curve ξₛ.curve
          (IsPullback.of_hasPullback π s)
          (fun idx => PointedPrestableFamily.pullback_marking_fst ξ.obj.of.obj.curve s idx)
          rfl H
      have h2 : stableMapPolarization ξₛ.curve ξₛ.map Hₛ ≅
          stableMapPolarization ξₛ.curve (pullback.fst π s ≫ f) H := by
        dsimp only [stableMapPolarization]
        refine InvertibleSheaf.tensorProductCongrRight ?_
        let H₃ := InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct H H) H
        have hHₛ3 : InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct Hₛ Hₛ) Hₛ ≅
            (InvertibleSheaf.pullback p_Y).obj H₃ :=
          (InvertibleSheaf.tensorProductCongrLeft
            (InvertibleSheaf.pullbackTensorProductIso p_Y H H).symm) ≪≫
            (InvertibleSheaf.pullbackTensorProductIso p_Y
              (InvertibleSheaf.tensorProduct H H) H).symm
        let ePull3 : ((InvertibleSheaf.pullback ξₛ.map).obj
            ((InvertibleSheaf.pullback p_Y).obj H₃)).obj ≅
            ((InvertibleSheaf.pullback (pullback.fst π s ≫ f)).obj H₃).obj :=
          (Scheme.Modules.pullbackComp ξₛ.map p_Y).app H₃.obj ≪≫
            (Scheme.Modules.pullbackCongr hfₛ_eq).app H₃.obj
        let ePull3Inv : (InvertibleSheaf.pullback ξₛ.map).obj
            ((InvertibleSheaf.pullback p_Y).obj H₃) ≅
            (InvertibleSheaf.pullback (pullback.fst π s ≫ f)).obj H₃ :=
          { hom := ObjectProperty.homMk ePull3.hom
            inv := ObjectProperty.homMk ePull3.inv
            hom_inv_id := by apply ObjectProperty.hom_ext; exact ePull3.hom_inv_id
            inv_hom_id := by apply ObjectProperty.hom_ext; exact ePull3.inv_hom_id }
        exact ((InvertibleSheaf.pullback ξₛ.map).mapIso hHₛ3) ≪≫ ePull3Inv
      exact h2 ≪≫ h1.symm
    exact ⟨stableMapPolarization ξₛ.curve ξₛ.map Hₛ, hCoh.2.2, ⟨hPolIso⟩⟩
  -- Helper: counit-base-change compatibility on any geometric fiber.
  have hCounitBC :
      ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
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
          ((Scheme.Modules.pullback p).obj A.obj).presheaf.map (eqToHom hOpenEq).op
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
  -- Step 2: Evaluation is surjective on every geometric fiber, hence globally.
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
    let Aₛ := (InvertibleSheaf.pullback p).obj A
    have : PrestableFamily π := ξ.obj.of.obj.curve.prestableFamily
    have : IsProper π := inferInstance
    have : IsProper πₛ := inferInstance
    obtain ⟨Lₛ, hLₛVA, ⟨ePol⟩⟩ := hFiberVeryAmple K s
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
  -- Step 3: Projective bundle projection of an invertible sheaf is an isomorphism.
  have hA : IsIso A.obj.projectiveBundleπ := invertibleSheaf_projectiveBundleπ_isIso A
  refine ⟨hEv, hA, ?_⟩
  have : Epi ev := hEv
  have : IsIso A.obj.projectiveBundleπ := hA
  set j := inv A.obj.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap π E A.obj ev
  -- Step 4: j commutes with the structure projections to S.
  have hj : j ≫ E.projectiveBundleπ = π := by
    rw [show j = inv A.obj.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap π E A.obj ev from rfl,
      Category.assoc, hProjMap_π, IsIso.inv_hom_id_assoc]
  refine ⟨hj, ?_⟩
  -- Step 5: j is a closed immersion (proper + closed immersion on geometric fibers).
  have hjClosed : IsClosedImmersion j := by
    have : PrestableFamily π := ξ.obj.of.obj.curve.prestableFamily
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
    obtain ⟨Lₛ, hLₛVA, ⟨ePol⟩⟩ := hFiberVeryAmple K s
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
        pullback.map π s E.projectiveBundleπ s j (𝟙 (Spec (.of K))) (𝟙 S.left)
          (by rw [Category.comp_id, hj]) (Category.comp_id s) := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hPbE.isoPullback_hom_fst, hComm, pullback.lift_fst]
      · rw [Category.assoc, hPbE.isoPullback_hom_snd, hjₛ_π, pullback.lift_snd, Category.comp_id]
    rw [← hPullEq]
    have : IsClosedImmersion jₛ := hjₛClosed
    infer_instance
  -- Step 6: Since Y -> Spec C is separated, (j, f) is a closed immersion once j is.
  have : IsClosedImmersion j := hjClosed
  have : IsSeparated Y.structureMap := inferInstance
  have : IsSeparated (pullback.fst (E.projectiveBundleπ ≫ S.hom) Y.structureMap) := inferInstance
  have : IsClosedImmersion
      (pullback.lift (f := E.projectiveBundleπ ≫ S.hom) (g := Y.structureMap) j f
        (by rw [← Category.assoc, hj, hf]) ≫
        pullback.fst (E.projectiveBundleπ ≫ S.hom) Y.structureMap) := by
    rw [pullback.lift_fst]
    exact hjClosed
  exact IsClosedImmersion.of_comp
    (pullback.lift (f := E.projectiveBundleπ ≫ S.hom) (g := Y.structureMap) j f _)
    (pullback.fst (E.projectiveBundleπ ≫ S.hom) Y.structureMap)

end HodgeAtoms
