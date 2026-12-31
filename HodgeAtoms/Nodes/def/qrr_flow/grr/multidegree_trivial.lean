module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.marking_divisor_pullback_component_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_euler_degree_sum_normalizations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_nonneg_globally_generated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pol_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.euler_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberTrivialOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.torsor_and_induced_frame.fibre_trivial_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.normalization_component_basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.AlgebraicGeometry.Modules.Tilde
import TauCeti.AlgebraicGeometry.Cohomology.AffinePushforward
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped MonoidalCategory
namespace HodgeAtoms
open Stack

/-- Two invertible sheaves on a genus-zero prestable curve over the complex numbers whose
Euler degrees agree on the normalization of every irreducible component are isomorphic:
their difference has degree zero on every component, hence total degree zero, one-dimensional
global sections and an epimorphic evaluation counit, and is therefore trivial. -/
theorem qrrFlowGRRMultidegreeTrivial {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ))
    [PrestableFamily π] (h : GenusZero π) (L M : InvertibleSheaf X)
    (he : ∀ (v : Set X) (hv : v ∈ irreducibleComponents X),
      let g := X.fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of ℂ)) := ⟨ν ≫ π⟩
      InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback ν).obj L) =
        InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback ν).obj M)) :
    Nonempty (L ≅ M) := by
  classical
  -- The difference bundle `W = L ⊗ M⁻¹` has Euler degree zero on every normalization.
  have hWdeg : ∀ (v : Set X) (hv : v ∈ irreducibleComponents X),
      let g := X.fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of ℂ)) := ⟨ν ≫ π⟩
      InvertibleSheaf.eulerDegree ℂ
        ((InvertibleSheaf.pullback ν).obj
          (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M))) = 0 := by
    intro v hv g ν
    letI : g.normalization.Over (Spec (.of ℂ)) := ⟨ν ≫ π⟩
    haveI : IsFinite ν :=
      HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField ℂ π hv.1.genericPoint
    haveI : IsLocallyNoetherian g.normalization :=
      LocallyOfFiniteType.isLocallyNoetherian (ν ≫ π)
    haveI : IsProper (g.normalization ↘ Spec (.of ℂ)) :=
      inferInstanceAs (IsProper (ν ≫ π))
    have hdim : topologicalKrullDim g.normalization ≤ 1 :=
      normalization_component_dim_le_one π v hv
    have e1 : (InvertibleSheaf.pullback ν).obj
          (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)) ≅
        InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback ν).obj L)
          (InvertibleSheaf.dual ((InvertibleSheaf.pullback ν).obj M)) :=
      InvertibleSheaf.pullbackTensorProductIso ν L (InvertibleSheaf.dual M) ≪≫
        InvertibleSheaf.tensorProductCongrRight (InvertibleSheaf.pullbackDualIso ν M)
    calc InvertibleSheaf.eulerDegree ℂ
          ((InvertibleSheaf.pullback ν).obj
            (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)))
        = InvertibleSheaf.eulerDegree ℂ
            (InvertibleSheaf.tensorProduct ((InvertibleSheaf.pullback ν).obj L)
              (InvertibleSheaf.dual ((InvertibleSheaf.pullback ν).obj M))) :=
          InvertibleSheaf.eulerDegree_congr ℂ
            ((ObjectProperty.ι _).mapIso e1)
      _ = InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback ν).obj L) +
            InvertibleSheaf.eulerDegree ℂ
              (InvertibleSheaf.dual ((InvertibleSheaf.pullback ν).obj M)) :=
          HilbertGraph.eulerDegree_tensorProduct_of_dim_le_one hdim _ _
      _ = InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback ν).obj L) -
            InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback ν).obj M) := by
          rw [HilbertGraph.eulerDegree_dual_of_dim_le_one hdim, sub_eq_add_neg]
      _ = 0 := sub_eq_zero.mpr (he v hv)
  letI : X.Over (Spec (.of ℂ)) := ⟨π⟩
  haveI : PrestableFamily (X ↘ Spec (.of ℂ)) := inferInstanceAs (PrestableFamily π)
  -- Hence its total Euler degree is zero.
  have htot : InvertibleSheaf.eulerDegree ℂ
      (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)) = 0 := by
    have hsum := nodal_euler_degree_sum_normalizations ℂ X π
      (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M))
    dsimp only at hsum
    rw [hsum]
    exact Finset.sum_eq_zero fun v _ => hWdeg v.1 v.2
  have hnonneg : ∀ (v : Set X) (hv : v ∈ irreducibleComponents X),
      let g := X.fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of ℂ)) := ⟨ν ≫ π⟩
      0 ≤ InvertibleSheaf.eulerDegree ℂ
        ((InvertibleSheaf.pullback ν).obj
          (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M))) :=
    fun v hv => le_of_eq (hWdeg v hv).symm
  have hepi := genusZero_nonneg_globallyGenerated (X := X) h
    (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)) hnonneg
  have hcoh := genusZeroCurve_cohomology_of_componentDegree_nonneg (X := X) h
    (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)) hnonneg
  have hfin : Module.finrank ℂ
      (Scheme.Modules.Cohomology
        (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj 0) = 1 := by
    have h2 := hcoh.2
    rw [htot] at h2
    have h3 : (Module.finrank ℂ
        (Scheme.Modules.Cohomology
          (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj 0) : ℤ) = 1 := by
      simpa using h2
    exact_mod_cast h3
  -- The direct image to `Spec ℂ` is the unit, by one-dimensional global sections.
  obtain ⟨eF⟩ : Nonempty ((Scheme.Modules.pushforward π).obj
      (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj ≅
        𝟙_ (Spec (.of ℂ)).Modules) := by
    haveI : π.IsOver (Spec (.of ℂ)) :=
      inferInstanceAs ((X ↘ Spec (.of ℂ)).IsOver (Spec (.of ℂ)))
    haveI : ((Scheme.Modules.pushforward π).obj
        (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj).IsQuasicoherent :=
      inferInstance
    haveI : IsIso (Scheme.Modules.fromTildeΓ ((Scheme.Modules.pushforward π).obj
        (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj)) := inferInstance
    have hfinΓ : Module.finrank ℂ (AlgebraicGeometry.moduleSpecΓFunctor.obj
        ((Scheme.Modules.pushforward π).obj
          (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj)) = 1 := by
      have e1 := Scheme.Hom.cohomologyZeroPushforwardBaseLinearEquiv (R := ℂ) π
        (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj
      have e2 := Scheme.Modules.cohomologyZeroBaseLinearEquiv ℂ (Spec (.of ℂ))
        ((Scheme.Modules.pushforward π).obj
          (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj)
      have h3 : Module.finrank ℂ Γ((Scheme.Modules.pushforward π).obj
          (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj, ⊤) = 1 := by
        rw [← e2.finrank_eq, e1.finrank_eq]
        exact hfin
      have eId : Γ((Scheme.Modules.pushforward π).obj
            (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj, ⊤) ≃ₗ[ℂ]
          ↥(AlgebraicGeometry.moduleSpecΓFunctor.obj
            ((Scheme.Modules.pushforward π).obj
              (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj)) :=
        { toFun := id
          invFun := id
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun r x => by
            dsimp only
            rw [Scheme.Modules.base_smul_globalSections,
              Scheme.Modules.baseRingToGlobalSections_apply]
            show ((Spec (.of ℂ) ↘ Spec (.of ℂ)).appTop
                ((Scheme.ΓSpecIso (.of ℂ)).inv r)) •
                x =
              ((Scheme.ΓSpecIso (.of ℂ)).inv r) • x
            congr 1
            rw [AlgebraicGeometry.specOverSpec_over]
            simp only [Algebra.algebraMap_self, CommRingCat.ofHom_id, Scheme.Hom.appTop]
            erw [Spec.map_id]
            simp }
      rw [← eId.finrank_eq]
      exact h3
    obtain ⟨v, hv0, hspan⟩ := finrank_eq_one_iff'.mp hfinΓ
    let φ : ℂ →ₗ[ℂ] (AlgebraicGeometry.moduleSpecΓFunctor.obj
        ((Scheme.Modules.pushforward π).obj
          (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj)) :=
      LinearMap.toSpanSingleton ℂ _ v
    have hbij : Function.Bijective φ := by
      constructor
      · intro a b hab
        simp only [φ, LinearMap.toSpanSingleton_apply] at hab
        by_contra hne
        have hsub : (a - b) • v = 0 := by rw [sub_smul, hab, sub_self]
        rcases smul_eq_zero.mp hsub with h | h
        · exact hne (sub_eq_zero.mp h)
        · exact hv0 h
      · intro w
        obtain ⟨c, hc⟩ := hspan w
        exact ⟨c, by simp [φ, hc]⟩
    let eΓ : (AlgebraicGeometry.moduleSpecΓFunctor.obj
        ((Scheme.Modules.pushforward π).obj
          (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj)) ≃ₗ[ℂ] ℂ :=
      (LinearEquiv.ofBijective φ hbij).symm
    have eCat : AlgebraicGeometry.moduleSpecΓFunctor.obj
          ((Scheme.Modules.pushforward π).obj
            (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj) ≅
        ModuleCat.of ℂ ℂ :=
      eΓ.toModuleIso
    exact ⟨(asIso (Scheme.Modules.fromTildeΓ ((Scheme.Modules.pushforward π).obj
        (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj))).symm ≪≫
      (AlgebraicGeometry.tilde.functor _).mapIso eCat ≪≫ AlgebraicGeometry.tildeSelf⟩
  -- The evaluation map from the unit is then an epimorphism between invertible sheaves.
  let ψ : (𝟙_ X.Modules) ⟶
      (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj :=
    (Scheme.Modules.pullbackObjUnitIso π).inv ≫
      (Scheme.Modules.pullback π).map eF.inv ≫
        (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app
          (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj
  haveI : Epi ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app
      (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj) := hepi
  haveI : Epi ψ := by
    unfold ψ
    infer_instance
  haveI : SheafOfModules.isInvertible X (𝟙_ X.Modules) := inferInstance
  haveI : SheafOfModules.isInvertible X
      (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj :=
    (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).property
  have hψ : IsIso ψ := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible ψ
  have eobj : (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)).obj ≅
      (InvertibleSheaf.trivial X).obj :=
    (asIso ψ).symm ≪≫ (InvertibleSheaf.trivialObjIsoUnit X).symm
  have eW : InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M) ≅
      InvertibleSheaf.trivial X :=
    ObjectProperty.isoMk _ eobj
  exact HilbertGraph.nonempty_iso_of_tensor_dual_trivial L M ⟨eW⟩

end HodgeAtoms
