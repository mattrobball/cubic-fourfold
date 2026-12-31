module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.Multiple
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.Orientation.NormalOrientation
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
import TauCeti.Topology.VectorBundle.Orientation.ThomClass

public section

open CategoryTheory CategoryTheory.Limits Bundle
open scoped Manifold ContDiff
open scoped TauCeti.ComplexManifold

namespace HodgeAtoms

/-- Cohomology of a closed complex submanifold of complex codimension at least two does not
obstruct extending degree-two classes from its complement. -/
theorem holomorphicEmbedding_restrict_compl_surjective
    {Z N : Type} [TopologicalSpace Z] [TopologicalSpace N] {dZ dN : ℕ}
    [ChartedSpace (Fin dZ → ℂ) Z] [ChartedSpace (Fin dN → ℂ) N]
    [IsManifold 𝓘(ℂ, Fin dZ → ℂ) ω Z] [IsManifold 𝓘(ℂ, Fin dN → ℂ) ω N]
    [T2Space N] [SecondCountableTopology N] (f : Z → N)
    (hf : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin dZ → ℂ) 𝓘(ℂ, Fin dN → ℂ) ω f)
    (hc : IsClosed (Set.range f)) (hd : dZ + 2 ≤ dN)
    (u : (TopCat.of ↥(Set.range f)ᶜ).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2) :
    ∃ y : (TopCat.of N).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2,
      TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥(Set.range f)ᶜ, N))) 2 y =
          u := by
  obtain ⟨g, hg⟩ : ∃ g : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin dZ → ℂ) 𝓘(ℝ, Fin dN → ℂ) ∞ Z N,
      ⇑g = f :=
    ⟨(TauCeti.SmoothEmbedding.ofIsSmoothEmbedding f hf).restrictScalars ℝ (n := ∞)
      (by exact le_top) (by decide), by
      rw [TauCeti.SmoothEmbedding.coe_restrictScalars,
        TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding]⟩
  subst hg
  have hn : (∞ : ℕ∞ω) ≠ 0 := by decide
  have hdim : Module.finrank ℝ (Fin (dN - dZ) → ℂ) =
      Module.finrank ℝ (Fin dN → ℂ) - Module.finrank ℝ (Fin dZ → ℂ) := by
    simp only [finrank_real_of_complex, Module.finrank_fin_fun]
    omega
  have hgc : IsClosed (Set.range g) := hc
  let := g.normalSpaceFiberBundle (P := Fin (dN - dZ) → ℂ) hn hdim
  let := g.normalSpaceVectorBundle (P := Fin (dN - dZ) → ℂ) hn hdim
  let S : TopPair := TopPair.ofSubset (X := TopCat.of N) (Set.range g)ᶜ
  have hz : IsZero ((TauCeti.thomPair (Fin (dN - dZ) → ℂ)
      (fun x => g.isImmersion.NormalSpace x hn)).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 3) :=
    TauCeti.isZero_singularCohomology_thomPair _ _ (by
      simp only [finrank_real_of_complex, Module.finrank_fin_fun]
      omega)
  have hrel : ∀ c : S.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 3,
      c = 0 := by
    intro c
    obtain ⟨v, rfl⟩ := (g.bijective_relDualClassOf (R := ModuleCat.of ℤ ℤ) (k := ℤ)
      (M := ModuleCat.of ℤ ℤ) (P := Fin (dN - dZ) → ℂ) hn hdim hgc 3).surjective c
    have : Subsingleton ((TauCeti.thomPair (Fin (dN - dZ) → ℂ)
        (fun x => g.isImmersion.NormalSpace x hn)).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 3) :=
      ModuleCat.subsingleton_of_isZero hz
    rw [Subsingleton.elim v 0]
    exact g.relDualClassOf_zero hn hdim hgc 3
  have hsurj : ∀ v : (TopCat.of ↥(Set.range g)ᶜ).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2,
      ∃ y : (TopCat.of N).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2,
        TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
          (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥(Set.range g)ᶜ, N))) 2 y =
            v := by
    intro v
    exact (ShortComplex.moduleCat_exact_iff _).1
      (S.singularCohomology_exact_subspace (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 3) v
      (hrel _)
  exact hsurj u

/-- A connected complex hypersurface has a single dual class in degree two: any two integral
classes vanishing off it, one of them primitive, are proportional. -/
theorem holomorphicEmbedding_exists_eq_zsmul_of_restrict_compl
    {Z N : Type} [TopologicalSpace Z] [TopologicalSpace N] {d : ℕ}
    [ChartedSpace (Fin d → ℂ) Z] [ChartedSpace (Fin (d + 1) → ℂ) N]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Z] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω N]
    [ConnectedSpace Z] [T2Space N] [SecondCountableTopology N] (f : Z → N)
    (hf : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) ω f)
    (hc : IsClosed (Set.range f))
    (a c : (TopCat.of N).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2)
    (ha : TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
      (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥(Set.range f)ᶜ, N))) 2 a = 0)
    (hcv : TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
      (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥(Set.range f)ᶜ, N))) 2 c = 0)
    (φ : (TopCat.of N).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 →+ ℤ)
    (hφ : IsUnit (φ c)) :
    ∃ m : ℤ, a = m • c := by
  obtain ⟨g, hg⟩ : ∃ g : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Z N,
      ⇑g = f :=
    ⟨(TauCeti.SmoothEmbedding.ofIsSmoothEmbedding f hf).restrictScalars ℝ (n := ∞)
      (by exact le_top) (by decide), by
      rw [TauCeti.SmoothEmbedding.coe_restrictScalars,
        TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding]⟩
  subst hg
  have hn : (∞ : ℕ∞ω) ≠ 0 := by decide
  have hdim : Module.finrank ℝ ℂ =
      Module.finrank ℝ (Fin (d + 1) → ℂ) - Module.finrank ℝ (Fin d → ℂ) := by
    simp only [finrank_real_of_complex, Module.finrank_fin_fun, Module.finrank_self]
    omega
  have hgc : IsClosed (Set.range g) := hc
  let := g.normalSpaceFiberBundle (P := ℂ) hn hdim
  let := g.normalSpaceVectorBundle (P := ℂ) hn hdim
  have hidx : 2 * Module.finrank ℂ (Fin (d + 1) → ℂ) =
      2 * Module.finrank ℂ (Fin d → ℂ) + Module.finrank ℝ ℂ := by
    simp only [Module.finrank_fin_fun, Complex.finrank_real_complex]
    omega
  let o := g.normalOrientation (P := ℂ) hn hdim
    ((TauCeti.complexManifoldOrientation (Fin (d + 1) → ℂ) N).reindex
      (finCongr hidx))
    (TauCeti.complexManifoldOrientation (Fin d → ℂ) Z)
  obtain ⟨u, hu⟩ := o.exists_isThomClass (by simp) ℤ
  let S : TopPair := TopPair.ofSubset (X := TopCat.of N) (Set.range g)ᶜ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : S.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
        (Module.finrank ℝ ℂ),
      ∀ c' : S.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
        (Module.finrank ℝ ℂ), ∃ m : ℤ, c' = m • ρ :=
    ⟨_, fun c' => (g.exists_eq_smul_relDualClassOf (K := ℤ) (P := ℂ) hn hdim hgc hu c').imp
      fun _ h => h.trans (int_smul_eq_zsmul _ _ _)⟩
  let δ : (TopCat.of N).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      (Module.finrank ℝ ℂ) :=
    S.singularCohomologyπ (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (Module.finrank ℝ ℂ) ρ
  have hmul : ∀ b : (TopCat.of N).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
        (Module.finrank ℝ ℂ),
      TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥(Set.range g)ᶜ, N)))
        (Module.finrank ℝ ℂ) b = 0 → ∃ m : ℤ, b = m • δ := by
    intro b hb
    obtain ⟨c', hc'⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (S.singularCohomology_exact_space (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
        (Module.finrank ℝ ℂ)) b hb
    obtain ⟨m, hm⟩ := hρ c'
    refine ⟨m, ?_⟩
    rw [← hc', hm]
    exact map_zsmul (S.singularCohomologyπ (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      (Module.finrank ℝ ℂ)).hom m ρ
  have main : ∀ (a c : (TopCat.of N).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
        (Module.finrank ℝ ℂ))
      (φ : (TopCat.of N).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
        (Module.finrank ℝ ℂ) →+ ℤ),
      TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥(Set.range g)ᶜ, N)))
        (Module.finrank ℝ ℂ) a = 0 →
      TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥(Set.range g)ᶜ, N)))
        (Module.finrank ℝ ℂ) c = 0 → IsUnit (φ c) → ∃ m : ℤ, a = m • c := by
    intro a c φ ha hcv hφ
    obtain ⟨m, hm⟩ := hmul a ha
    obtain ⟨k, hk⟩ := hmul c hcv
    have alg : ∀ {A : Type} [AddCommGroup A] (a c e : A) (φ : A →+ ℤ) (m k : ℤ),
        a = m • e → c = k • e → IsUnit (φ c) → a = (m * k) • c := by
      intro A _ a c e φ m k ha hcc hu
      have hku : IsUnit k := by
        rw [hcc, map_zsmul, smul_eq_mul] at hu
        exact isUnit_of_mul_isUnit_left hu
      rw [ha, hcc, smul_smul, mul_assoc, Int.isUnit_mul_self hku, mul_one]
    exact ⟨m * k, alg a c δ φ m k hm hk hφ⟩
  rw [Complex.finrank_real_complex] at main
  exact main a c φ ha hcv hφ

end HodgeAtoms
