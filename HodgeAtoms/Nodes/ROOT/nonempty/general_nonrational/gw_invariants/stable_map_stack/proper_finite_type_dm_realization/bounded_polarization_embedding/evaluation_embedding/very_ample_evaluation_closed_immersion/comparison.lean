module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
import TauCeti.RingTheory.Ideal.AssociatedGraded
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.invertible_sheaf_projective_bundle_pi_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.basis_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.chart_eq_projectiveMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.fibre_iso_eq_projectiveMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.sections_map_pulls_O1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso.section_transport
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The coordinate charts of the given closed immersion lie in the nonvanishing loci of
the corresponding sections, so these loci cover. -/
private theorem comparison_iSup_nonvanishingLocus
    {K : Type u} [Field K] {X : Scheme.{u}} (L : InvertibleSheaf X) {r : ℕ}
    {s : Fin (r + 1) → Γ(L.obj, ⊤)}
    {j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)}
    (hcover : (⨆ i, j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
      (MvPolynomial.X i)) = ⊤)
    (hgen : ∀ i : Fin (r + 1),
      ∃ t : SheafOfModules.free
          (R := X.ringCatSheaf.over
            (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
              (MvPolynomial.X i))) PUnit ≅
          L.obj.over
            (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
              (MvPolynomial.X i)),
        L.obj.presheaf.map
            (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
              (MvPolynomial.X i)).leTop.op (s i) =
          Scheme.Modules.trivializationGenerator L.obj t) :
    (⨆ i : ULift.{u} (Fin (r + 1)), L.obj.nonvanishingLocus (s i.down)) = ⊤ := by
  rw [iSup_ulift]
  refine eq_top_iff.mpr (hcover.ge.trans (iSup_mono fun i => ?_))
  obtain ⟨t, htgen⟩ := hgen i
  have h1 := Scheme.Modules.nonvanishingLocus_trivializationGenerator (M := L.obj) t
  have h2 := Scheme.Modules.nonvanishingLocus_map
    ((j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
      (MvPolynomial.X i)).leTop) (s i)
  rw [htgen, h1] at h2
  exact inf_eq_left.mp h2.symm

/-- A map `g` to the projective bundle which lies over the base and pulls the tautological
sections back to a basis agrees, after the basis identification of the bundle, with the
closed immersion given by that basis. -/
private theorem comparison_exists_iso
    {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X) (hL : IsVeryAmple K X L)
    {E : (Spec (.of K)).Modules} [E.IsQuasicoherent]
    (β : E ≅ (Scheme.Modules.pushforward (X ↘ Spec (.of K))).obj L.obj)
    {g : X ⟶ ProjectiveBundles.projectiveBundle (Spec (.of K)) E}
    (hg : g ≫ projection (Spec (.of K)) E = X ↘ Spec (.of K))
    (δ : (Scheme.Modules.pullback g).obj (twistingSheaf (Spec (.of K)) E 1).obj ≅ L.obj)
    (hδ : ∀ v : Γ(L.obj, ⊤), δ.hom.app ⊤
        (g.pullbackSectionsLE (twistingSheaf (Spec (.of K)) E 1).obj ⊤ ⊤ (by simp)
          ((universalQuotient (Spec (.of K)) E).app ⊤
            ((projection (Spec (.of K)) E).pullbackSectionsLE E ⊤ ⊤ (by simp)
              (β.inv.app ⊤ v)))) = v) :
    ∃ (r : ℕ) (Φ : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≅
          ProjectiveBundles.projectiveBundle (Spec (.of K)) E)
      (ΦU : Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K) ≅
          ProjectiveBundles.projectiveBundle (Spec (.of K)) E)
      (isoR : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≅
          Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (r + 1))) K))
      (sU : ULift.{u} (Fin (r + 1)) → Γ(L.obj, ⊤)) (c : K →+* Γ(X, ⊤))
      (hcov : (⨆ i, L.obj.nonvanishingLocus (sU i)) = ⊤)
      (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)),
      IsClosedImmersion j ∧ ΦU.inv = Φ.inv ≫ isoR.hom ∧
        g ≫ ΦU.inv = L.projectiveMap sU c hcov ∧
        j ≫ isoR.hom = L.projectiveMap sU c hcov := by
  obtain ⟨r, s, j, hjClosed, hjOver, hchart⟩ := hL
  have hcover : (⨆ i, j ⁻¹ᵁ Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) (MvPolynomial.X i)) = ⊤ :=
    j.iSup_preimage_eq_top (Proj.iSup_basicOpen_eq_top _ MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X (Fin (r + 1)) K).le)
  have hcov := comparison_iSup_nonvanishingLocus L (s := fun i => s i) hcover
    fun i => (hchart i).imp fun _ h => h.1
  obtain ⟨Φ, hΦover, τ, hτ⟩ := freeBundleFibreIsoU K (r + 1) E L.obj β s
  obtain ⟨Fdown, hFdown, isoR, hisoRhom, hcoverU, hFXdown, hconstR, hisoR⟩ :=
    renameIsoULiftExists r K
  have hp := toSpecGamma_eq_appTop_comp (X ↘ Spec (.of K))
  have hjbase := (congrArg (j ≫ ·) hisoR).trans
    ((congrArg (j ≫ ·) (Proj.toSpecCoeff_def _)).trans (hjOver.trans hp))
  have hjEq := veryAmple_chart_ulift_eq_projectiveMap (s := fun i => s i) (j := j) L
    hisoRhom hFXdown ((Category.assoc _ _ _).trans hjbase) hchart hcover hcov
  obtain ⟨ΦU, hΦU, hgEq⟩ := fibreIso_ulift_eq_projectiveMap L (s := fun i => s i) hτ
    (fun a => hδ (s a)) hg (fibreIso_inv_toSpecCoeff hΦover) hp
    hisoRhom hcoverU hFXdown hconstR hcov
  exact ⟨r, Φ, ΦU, isoR, _, _, hcov, j, hjClosed, hΦU, hgEq, hjEq⟩

/-- The closed immersion for a quotient `ψ` adjoint to an isomorphism `β`. -/
private theorem comparison_isClosedImmersion_of_iso
    {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X) (hL : IsVeryAmple K X L)
    {E : (Spec (.of K)).Modules} [E.IsQuasicoherent] [IsIso L.obj.projectiveBundleπ]
    (β : E ≅ (Scheme.Modules.pushforward (X ↘ Spec (.of K))).obj L.obj)
    {ψ : (Scheme.Modules.pullback (X ↘ Spec (.of K))).obj E ⟶ L.obj} [Epi ψ]
    (hψ : ψ = (Scheme.Modules.pullback (X ↘ Spec (.of K))).map β.hom ≫
      (Scheme.Modules.pullbackPushforwardAdjunction (X ↘ Spec (.of K))).counit.app L.obj) :
    IsClosedImmersion (inv L.obj.projectiveBundleπ ≫
      Scheme.Modules.projectiveBundleMap (X ↘ Spec (.of K)) E L.obj ψ) := by
  subst hψ
  obtain ⟨δ, hδ⟩ := sectionsMapPullsO1 (X ↘ Spec (.of K)) E L β
  have htoBase : (Stack.projectiveBundleIsoRelativeProj ⟨E, inferInstance⟩).hom ≫
      projection (Spec (.of K)) E = E.projectiveBundleπ := by
    rw [TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.projection_def]
    exact HodgeAtoms.Stack.projectiveBundleIsoRelativeProj_toBase ⟨E, inferInstance⟩
  obtain ⟨r, Φ, ΦU, isoR, sU, c, hcov, j, hj, hΦU, hgEq, hjEq⟩ :=
    comparison_exists_iso L hL β
      (projectiveBundleMap_comp_projection_aux L htoBase) δ hδ
  have : @IsIso _ _ E.projectiveBundle (ProjectiveBundles.projectiveBundle (Spec (.of K)) E)
      (Stack.projectiveBundleIsoRelativeProj ⟨E, inferInstance⟩).hom := Iso.isIso_hom _
  exact veryAmple_evaluation_isClosedImmersion_final L rfl hΦU hgEq hjEq hj

/-- For a very ample invertible sheaf in the complete-linear-system sense and evaluation
an epimorphism, the composite of the inverse projective-bundle projection with the
projective-bundle map of evaluation is a closed immersion: it agrees with the given
closed immersion into projective space after the basis identification of the projective
bundle of the pushforward. The index type for the projective map is `ULift (Fin (r+1))`,
transported along the rename equivalence of polynomial rings. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.very_ample_evaluation_closed_immersion.comparison"]
theorem veryAmple_evaluation_isClosedImmersion
    {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [QuasiCompact (X ↘ Spec (.of K))] [QuasiSeparated (X ↘ Spec (.of K))]
    (L : InvertibleSheaf X) (hL : IsVeryAmple K X L)
    (hEv : Epi ((Scheme.Modules.pullbackPushforwardAdjunction (X ↘ Spec (.of K))).counit.app L.obj)) :
    let p := X ↘ Spec (.of K)
    let E := (Scheme.Modules.pushforward p).obj L.obj
    let ev := (Scheme.Modules.pullbackPushforwardAdjunction p).counit.app L.obj
    letI : L.obj.IsQuasicoherent := inferInstance
    letI : E.IsQuasicoherent := inferInstance
    letI := hEv
    letI : IsIso L.obj.projectiveBundleπ := HodgeAtoms.invertibleSheaf_projectiveBundleπ_isIso L
    IsClosedImmersion
      (inv L.obj.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap p E L.obj ev) := by
  have : L.obj.IsQuasicoherent := inferInstance
  have : ((Scheme.Modules.pushforward (X ↘ Spec (.of K))).obj L.obj).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward L.obj _
  have := hEv
  have : IsIso L.obj.projectiveBundleπ := invertibleSheaf_projectiveBundleπ_isIso L
  exact comparison_isClosedImmersion_of_iso L hL (Iso.refl _) (by simp)

end HodgeAtoms
