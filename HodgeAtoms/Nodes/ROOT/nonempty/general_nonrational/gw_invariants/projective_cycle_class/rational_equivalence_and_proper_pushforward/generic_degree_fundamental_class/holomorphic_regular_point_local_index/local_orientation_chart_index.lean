module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- If the local orientations at a point and its image are the normalized complex chart classes,
then a local biholomorphism has local index one. -/
@[blueprint "holomorphic_regular_point_local_index.local_orientation_chart_index"]
theorem holomorphic_regular_point_local_index_local_orientation_chart_index
    (k : ℕ) (A B : Type)
    [TopologicalSpace A] [T2Space A]
    [TopologicalSpace B] [T2Space B]
    [ChartedSpace (Fin k → ℂ) A] [IsManifold 𝓘(ℂ, Fin k → ℂ) ω A]
    [ChartedSpace (Fin k → ℂ) B] [IsManifold 𝓘(ℂ, Fin k → ℂ) ω B]
    [ChartedSpace (Fin (2 * k) → ℝ) A]
    [ChartedSpace (Fin (2 * k) → ℝ) B]
    (oA : TauCeti.HomologicalOrientation A (Fin (2 * k) → ℝ) (2 * k))
    (oB : TauCeti.HomologicalOrientation B (Fin (2 * k) → ℝ) (2 * k))
    (f : C(A, B)) (x : A)
    (hlocal : IsLocalDiffeomorphAt 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin k → ℂ) ω f x)
    (φ : OpenPartialHomeomorph A (Fin k → ℂ))
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin k → ℂ) ω A)
    (hx : x ∈ φ.source)
    (ψ : OpenPartialHomeomorph B (Fin k → ℂ))
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin k → ℂ) ω B)
    (hy : f x ∈ ψ.source)
    (U : Set A) (hUo : IsOpen U) (hxU : x ∈ U)
    (hU : ∀ z ∈ U, f z = f x → z = x)
    (hA : (relativeHomologyULiftIntegralIso (pointComplementPair x) (2 * k)).hom
      (oA x).val = chartLocalClass k φ x hx)
    (hB : (relativeHomologyULiftIntegralIso (pointComplementPair (f x)) (2 * k)).hom
      (oB (f x)).val = chartLocalClass k ψ (f x) hy) :
    oA.localIndex oB f x = 1 := by
  classical
  -- Choose the two coordinate neighborhoods together. The diffeomorphism
  -- already separates the fibre on its source, so it can serve as the isolating set.
  let Φ := hlocal.localInverse.symm
  let e := Φ.toOpenPartialHomeomorph
  let W := e.source
  have hxW : x ∈ W := hlocal.localInverse_mem_target
  let w : W := ⟨x, hxW⟩
  have he : Set.EqOn f e W := by
    intro a ha
    exact (congrArg f (hlocal.localInverse.right_inv ha).symm).trans
      (hlocal.localInverse_right_inv (hlocal.localInverse.map_target ha))
  have hsep : ∀ a ∈ W, f a = f x → a = x :=
    fun a ha h => e.injOn ha hxW ((he ha).symm.trans (h.trans (he hxW)))
  let χ := e.trans ψ
  let ξ := ψ.restr e.target
  have hχx : x ∈ χ.source :=
    ⟨hxW, show e x ∈ ψ.source by rw [← he hxW]; exact hy⟩
  have hξy : f x ∈ ξ.source := by
    rw [OpenPartialHomeomorph.restr_source, e.open_target.interior_eq]
    exact ⟨hy, hlocal.localInverse_mem_source⟩
  obtain ⟨hψ₁, hψ₂⟩ := (IsManifold.mem_maximalAtlas_iff_contMDiffOn ψ).mp hψ
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin k → ℂ) ω A :=
    χ.mem_maximalAtlas_of_contMDiffOn (hψ₁.comp' Φ.contMDiffOn_toFun)
      (Φ.contMDiffOn_invFun.comp' hψ₂)
  have hξ : ξ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin k → ℂ) ω B :=
    ξ.mem_maximalAtlas_of_contMDiffOn (hψ₁.mono fun _ hu => hu.1)
      (hψ₂.mono fun _ hu => hu.1)
  let T := χ.target
  let p := χ x
  have hT : T = ξ.target := by
    simp only [T, χ, ξ, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.restr_target, e.open_target.interior_eq]
  have hp : p = ξ (f x) := congrArg ψ (he hxW).symm
  -- Lift the inverse chart to W. Only the target of the chart is used.
  have hw (u : T) : χ.symm u.1 ∈ W := (χ.map_target u.2).1
  let g : C(T, W) := ⟨fun u => ⟨χ.symm u.1, hw u⟩,
    χ.symm.continuousOn.domRestrict.subtype_mk hw⟩
  have hne : Set.MapsTo g {u : T | u.1 ≠ p} ({w}ᶜ : Set W) := by
    intro u hu h
    have hu' : χ.symm u.1 = x := congrArg Subtype.val (show g u = w from h)
    exact hu ((χ.right_inv u.2).symm.trans (congrArg χ hu'))
  let P : neighborhoodPointComplementPair T p ⟶ pointComplementPair w :=
    TopPair.ofSubsetMap (X := TopCat.of T) (Y := TopCat.of W)
      (B := {u : T | u.1 ≠ p}) (B' := {w}ᶜ) (TopCat.ofHom g) hne
  let m := Function.invFun
    (relativeHomologyMap ℤ (2 * k) (neighborhoodPointComplementPairMap T p))
    (relativeHomologyMap ℤ (2 * k) (translationPointComplementPairMap (Fin k → ℂ) p)
      (standardComplexLocalClass ℤ k))
  let v := (relativeHomologyULiftIntegralIso (pointComplementPair w) (2 * k)).inv
    (relativeHomologyMap ℤ (2 * k) P m)
  have hv : (relativeHomologyULiftIntegralIso (pointComplementPair w) (2 * k)).hom v =
      relativeHomologyMap ℤ (2 * k) P m :=
    (relativeHomologyULiftIntegralIso (pointComplementPair w) (2 * k)).inv_hom_id_apply _
  -- Push the same class through each of the two maps out of W.
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hpush {M : Type} [TopologicalSpace M] [T1Space M] (a : M) (j : C(W, M))
      (hj : j ⁻¹' {a} ⊆ {w}) (γ : OpenPartialHomeomorph M (Fin k → ℂ))
      (ha : a ∈ γ.source) (ht : T = γ.target) (hc : p = γ a)
      (hg : ∀ u : T, j (g u) = γ.symm u.1) :
      (relativeHomologyULiftIntegralIso (pointComplementPair a) (2 * k)).hom
        (TauCeti.localHomologyMap Z j hj (2 * k) v) = chartLocalClass k γ a ha := by
    let J : pointComplementPair w ⟶ pointComplementPair a :=
      TopPair.ofSubsetMap (X := TopCat.of W) (Y := TopCat.of M)
        (B := {w}ᶜ) (B' := {a}ᶜ) (TopCat.ofHom j)
        ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 hj))
    have hPJ : ∀ u : T, TopPair.Hom.fst (P ≫ J) u = γ.symm u.1 := by
      simp only [TopPair.Hom.fst_comp, P, J, TopPair.ofSubsetMap_fst]
      exact hg
    calc
      _ = relativeHomologyMap ℤ (2 * k) J
            ((relativeHomologyULiftIntegralIso (pointComplementPair w) (2 * k)).hom v) := by
          rw [TauCeti.localHomologyMap_def]
          exact relativeHomologyULiftIntegralIso_naturality J v
      _ = relativeHomologyMap ℤ (2 * k) (P ≫ J) m := by
          rw [hv, relativeHomologyMap_comp, LinearMap.comp_apply]
      _ = chartLocalClass k γ a ha :=
          (chartLocalClass_eq_map_of_inverse k γ a ha T p ht hc (P ≫ J) hPJ).symm
  -- Excision determines v from its image under the open inclusion.
  let i : C(W, A) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hi : i ⁻¹' {x} ⊆ {w} := fun _ h => Subtype.ext h
  have hio := e.open_source.isOpenEmbedding_subtypeVal
  have hvi : TauCeti.localHomologyMap Z i hi (2 * k) v = (oA x).val := by
    apply (ConcreteCategory.bijective_of_isIso
      (relativeHomologyULiftIntegralIso (pointComplementPair x) (2 * k)).hom).1
    exact (hpush x i hi χ hχx rfl rfl (fun _ => rfl)).trans
      ((chartLocalClass_eq k φ χ hφ hχ x hx hχx).symm.trans hA.symm)
  have hpre : ((hio.localOrientationEquiv w (2 * k)).symm (oA x)).val = v := by
    haveI := TauCeti.isIso_localHomologyMap_singleton_of_isOpenEmbedding
      Z i hio (a := w) (b := x) rfl hi (2 * k)
    apply (ConcreteCategory.bijective_of_isIso (TauCeti.localHomologyMap Z i hi (2 * k))).1
    exact (hio.localHomologyMap_localOrientationEquiv_symm w (oA x) hi).trans hvi.symm
  have hfib : (f.restrict W) ⁻¹' {f x} ⊆ {w} :=
    fun z hz => Subtype.ext (hsep z z.property hz)
  have hfg (u : T) : f.restrict W (g u) = ξ.symm u.1 :=
    (he (g u).2).trans (e.right_inv (show ψ.symm u.1 ∈ e.target from u.2.2))
  rw [oA.localIndex_eq_iff oB (Module.finrank_fin_fun ℝ) f rfl e.open_source hxW hsep,
    one_zsmul, hpre]
  apply (ConcreteCategory.bijective_of_isIso
    (relativeHomologyULiftIntegralIso (pointComplementPair (f x)) (2 * k)).hom).1
  exact (hpush (f x) (f.restrict W) hfib ξ hξy hT hp hfg).trans
    ((chartLocalClass_eq k ψ ξ hψ hξ (f x) hy hξy).symm.trans hB.symm)

end HodgeAtoms
