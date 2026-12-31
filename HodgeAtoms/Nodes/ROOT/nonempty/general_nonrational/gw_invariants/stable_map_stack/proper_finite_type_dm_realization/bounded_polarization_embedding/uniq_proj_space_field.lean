module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The pullbacks of the coordinate sections determine a map to projective space. -/
@[blueprint "uniq_proj_space_field"]
theorem uniqueProjSpaceMapOfCoordinates (K : Type) [Field K] (r : ℕ)
    {X : Scheme} (c : X ⟶ Spec (.of K)) (L : InvertibleSheaf X)
    (v : Fin r → Γ(L.obj, ⊤)) :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin r) K
    let q := Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap K (𝒜 0)))
    let realizes := fun g : X ⟶ Proj 𝒜 =>
      ∃ α : (Scheme.Modules.pullback g).obj (Proj.twistingSheaf 𝒜 1) ≅ L.obj,
        ∀ a : Fin r, α.hom.app ⊤
          (g.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf 𝒜 (n := 1) (j := 1) rfl ⊤
              ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) = v a
    ∀ g₁ g₂ : X ⟶ Proj 𝒜, g₁ ≫ q = c → g₂ ≫ q = c →
      realizes g₁ → realizes g₂ → g₁ = g₂ := by
  extract_lets 𝒜 q realizes
  intro g₁ g₂ hg₁ hg₂ hr₁ hr₂
  obtain ⟨α₁, hα₁⟩ := hr₁
  obtain ⟨α₂, hα₂⟩ := hr₂
  have htoSpecΓ_app {Y : Scheme} {R : CommRingCat} (φ : R ⟶ Γ(Y, ⊤)) :
      (Scheme.ΓSpecIso R).inv ≫ (Y.toSpecΓ ≫ Spec.map φ).appTop = φ := by
    rw [Scheme.Hom.comp_appTop]
    have hnat := Scheme.ΓSpecIso_inv_naturality φ
    change (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ Y.toSpecΓ.appTop = φ
    rw [← Category.assoc, ← hnat, Category.assoc]
    have htop : (Scheme.ΓSpecIso Γ(Y, ⊤)).inv ≫ Y.toSpecΓ.appTop = 𝟙 Γ(Y, ⊤) := by
      rw [Scheme.toSpecΓ_appTop]
      exact (Scheme.ΓSpecIso Γ(Y, ⊤)).inv_hom_id
    rw [htop, Category.comp_id]
  let cTau : K →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ c.appTop).hom
  have hc : c = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom cTau) := by
    apply ext_to_Spec
    change (Scheme.ΓSpecIso (.of K)).inv ≫ c.appTop =
      (Scheme.ΓSpecIso (.of K)).inv ≫
        (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom cTau)).appTop
    rw [htoSpecΓ_app]
    rfl
  have hg_of {g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin r) K)}
      (hg : g ≫ (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin r) K) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap K ((MvPolynomial.homogeneousSubmodule (Fin r) K) 0)))) = c) :
      g ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin r) K) =
        X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom cTau) := by
    rw [Proj.toSpecCoeff_def, ← hc]
    exact hg
  have key {g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin r) K)}
      (hg : g ≫ (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin r) K) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap K ((MvPolynomial.homogeneousSubmodule (Fin r) K) 0)))) = c)
      (α : (Scheme.Modules.pullback g).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1) ≅ L.obj)
      (hα : ∀ a : Fin r, α.hom.app ⊤
        (g.pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) 1) ⊤ ⊤
            g.preimage_top.ge
          (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) K) (n := 1) (j := 1)
            rfl ⊤ ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) = v a) :
      g = L.projectiveMap v cTau
        (L.iSup_nonvanishingLocus_eq_top_of_pullback v g α (fun i ↦ by
          rw [Proj.polynomialCoordinateSection_def]; exact hα i)) :=
    L.eq_projectiveMap_of_pullback v cTau g (hg_of hg) α (fun i ↦ by
      rw [Proj.polynomialCoordinateSection_def]; exact hα i)
  exact (key hg₁ α₁ hα₁).trans (key hg₂ α₂ hα₂).symm

end HodgeAtoms
