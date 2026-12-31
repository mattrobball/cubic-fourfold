module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

public section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.RelativeSegre

variable {A : Type u} [CommRing A] {X : Scheme.{u}}

local notation "𝒫" I => MvPolynomial.homogeneousSubmodule I A
local notation "𝒪₁" I => Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I A) 1

/-- The pulled-back coordinate section on an open. -/
private noncomputable def coordOn {I : Type u} (x : X ⟶ Proj (𝒫 I)) (V : X.Opens) (i : I) :
    Γ((Scheme.Modules.pullback x).obj (𝒪₁ I), V) :=
  x.pullbackSectionsLE (𝒪₁ I) ⊤ V (le_top.trans x.preimage_top.ge)
    (Proj.polynomialCoordinateSection ⊤ i)

private theorem map_coordOn {I : Type u} (x : X ⟶ Proj (𝒫 I)) (V : X.Opens) (i : I) :
    ((Scheme.Modules.pullback x).obj (𝒪₁ I)).presheaf.map V.leTop.op (coordOn x ⊤ i) =
      coordOn x V i :=
  x.presheaf_map_pullbackSectionsLE _ _ _ _ _ _

private theorem ratio_smul_coordOn {I : Type u} (x : X ⟶ Proj (𝒫 I)) (V : X.Opens) (i k : I)
    (hV : V ≤ x ⁻¹ᵁ Proj.basicOpen (𝒫 I) (MvPolynomial.X i)) :
    x.appLE _ V hV (Proj.awayToSection (𝒫 I) (MvPolynomial.X i)
      (TauCeti.MvPolynomial.awayXRatio i k)) • coordOn x V i = coordOn x V k := by
  have he (l : I) : coordOn x V l =
      x.pullbackSectionsLE (𝒪₁ I) (Proj.basicOpen (𝒫 I) (MvPolynomial.X i)) V hV
        (Proj.polynomialCoordinateSection _ l) := by
    rw [coordOn, ← Proj.res_polynomialCoordinateSection
      (Proj.basicOpen (𝒫 I) (MvPolynomial.X i)).leTop, x.pullbackSectionsLE_map]
  rw [he i, he k, ← Proj.awayXRatio_smul_polynomialCoordinateSection (R := A) i k, map_smulₛₗ]

private theorem ratio_smul_tmul {I J : Type u} (x : X ⟶ Proj (𝒫 I)) (y : X ⟶ Proj (𝒫 J))
    (V : X.Opens) (i k : I) (j l : J)
    (hx : V ≤ x ⁻¹ᵁ Proj.basicOpen (𝒫 I) (MvPolynomial.X i))
    (hy : V ≤ y ⁻¹ᵁ Proj.basicOpen (𝒫 J) (MvPolynomial.X j)) :
    (x.appLE _ V hx (Proj.awayToSection (𝒫 I) (MvPolynomial.X i)
        (TauCeti.MvPolynomial.awayXRatio i k)) *
      y.appLE _ V hy (Proj.awayToSection (𝒫 J) (MvPolynomial.X j)
        (TauCeti.MvPolynomial.awayXRatio j l))) •
      ((Scheme.Modules.pullback x).obj (𝒪₁ I) ⊗ (Scheme.Modules.pullback y).obj (𝒪₁ J)).presheaf.map
        V.leTop.op (tmulRight _ (coordOn y ⊤ j) (coordOn x ⊤ i)) =
    ((Scheme.Modules.pullback x).obj (𝒪₁ I) ⊗ (Scheme.Modules.pullback y).obj (𝒪₁ J)).presheaf.map
        V.leTop.op (tmulRight _ (coordOn y ⊤ l) (coordOn x ⊤ k)) := by
  rw [map_tmulRight, map_tmulRight, map_coordOn, map_coordOn, map_coordOn, map_coordOn, mul_smul,
    ← tmulRight_smul, ratio_smul_coordOn, ← LinearMap.map_smul, ratio_smul_coordOn]

private theorem isInvertible_twist (I : Type u) :
    SheafOfModules.isInvertible (Proj (𝒫 I)) (𝒪₁ I) := by
  exact Proj.isInvertible_twistingSheaf_of_iSup_eq_top
    (fun i : I => (MvPolynomial.X i : MvPolynomial I A))
    (fun i => MvPolynomial.X_mem_homogeneousSubmodule i) (Proj.iSup_basicOpen_X_eq_top A I) 1

/-- **A map with the Segre coordinate ratios pulls `𝒪(1)` back to the tensor product.** Let `x`,
`y`, `h` be maps from `X` to the projective spaces with coordinates `ι`, `κ`, `ι × κ`. If `h` maps
the locus where `X_i ∘ x` and `X_j ∘ y` generate into the chart of `X_(i,j)`, and there
`X_(k,l) / X_(i,j)` pulls back to the product of the pullbacks of `X_k / X_i` and `X_l / X_j`, then
`h^* 𝒪(1) ≅ x^* 𝒪(1) ⊗ y^* 𝒪(1)`. -/
theorem nonempty_pullback_twist_iso_of_ratios {I J : Type u}
    (x : X ⟶ Proj (MvPolynomial.homogeneousSubmodule I A))
    (y : X ⟶ Proj (MvPolynomial.homogeneousSubmodule J A))
    (h : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (I × J) A))
    (hle : ∀ p : I × J,
      x ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule I A) (MvPolynomial.X p.1) ⊓
          y ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule J A) (MvPolynomial.X p.2) ≤
        h ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (I × J) A) (MvPolynomial.X p))
    (hratio : ∀ p q : I × J,
      h.appLE _ _ (hle p) (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (I × J) A)
          (MvPolynomial.X p) (TauCeti.MvPolynomial.awayXRatio p q)) =
        x.appLE _ _ inf_le_left (Proj.awayToSection (MvPolynomial.homogeneousSubmodule I A)
            (MvPolynomial.X p.1) (TauCeti.MvPolynomial.awayXRatio p.1 q.1)) *
          y.appLE _ _ inf_le_right (Proj.awayToSection (MvPolynomial.homogeneousSubmodule J A)
            (MvPolynomial.X p.2) (TauCeti.MvPolynomial.awayXRatio p.2 q.2))) :
    Nonempty ((Scheme.Modules.pullback h).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (I × J) A) 1) ≅
      (Scheme.Modules.pullback x).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I A) 1) ⊗
        (Scheme.Modules.pullback y).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule J A) 1)) := by
  have hM : SheafOfModules.isInvertible X ((Scheme.Modules.pullback x).obj (𝒪₁ I)) :=
    ((InvertibleSheaf.pullback x).obj ⟨_, isInvertible_twist I⟩).property
  have hN : SheafOfModules.isInvertible X ((Scheme.Modules.pullback y).obj (𝒪₁ J)) :=
    ((InvertibleSheaf.pullback y).obj ⟨_, isInvertible_twist J⟩).property
  have := isInvertible_twist (A := A) I
  have := isInvertible_twist (A := A) J
  let L : InvertibleSheaf X :=
    ⟨(Scheme.Modules.pullback x).obj (𝒪₁ I) ⊗ (Scheme.Modules.pullback y).obj (𝒪₁ J),
      inferInstance⟩
  let σ : I × J → Γ(L.obj, ⊤) := fun p => tmulRight _ (coordOn y ⊤ p.2) (coordOn x ⊤ p.1)
  have hσ (p : I × J) : L.obj.nonvanishingLocus (σ p) =
      x ⁻¹ᵁ Proj.basicOpen (𝒫 I) (MvPolynomial.X p.1) ⊓
        y ⁻¹ᵁ Proj.basicOpen (𝒫 J) (MvPolynomial.X p.2) := by
    refine (nonvanishingLocus_tmulRight (coordOn x ⊤ p.1) (coordOn y ⊤ p.2)).trans ?_
    rw [coordOn, coordOn, x.nonvanishingLocus_pullbackSectionsLE,
      y.nonvanishingLocus_pullbackSectionsLE, Proj.nonvanishingLocus_polynomialCoordinateSection,
      Proj.nonvanishingLocus_polynomialCoordinateSection, top_inf_eq, top_inf_eq, top_inf_eq,
      top_inf_eq]
  have hcover : ⨆ p, L.obj.nonvanishingLocus (σ p) = ⊤ := by
    simp only [hσ]
    refine (iSup_inf_iSup (f := fun i => x ⁻¹ᵁ Proj.basicOpen (𝒫 I) (MvPolynomial.X i))
      (g := fun j => y ⁻¹ᵁ Proj.basicOpen (𝒫 J) (MvPolynomial.X j))).symm.trans ?_
    rw [x.iSup_preimage_eq_top (Proj.iSup_basicOpen_X_eq_top A I),
      y.iSup_preimage_eq_top (Proj.iSup_basicOpen_X_eq_top A J), inf_top_eq]
  have key (V : X.Opens) (p q : I × J)
      (hV : V = x ⁻¹ᵁ Proj.basicOpen (𝒫 I) (MvPolynomial.X p.1) ⊓
        y ⁻¹ᵁ Proj.basicOpen (𝒫 J) (MvPolynomial.X p.2)) :
      h.appLE _ V (hV.le.trans (hle p)) (Proj.awayToSection (𝒫 (I × J)) (MvPolynomial.X p)
        (TauCeti.MvPolynomial.awayXRatio p q)) • L.obj.presheaf.map V.leTop.op (σ p) =
      L.obj.presheaf.map V.leTop.op (σ q) := by
    subst hV
    rw [hratio p q]
    exact ratio_smul_tmul x y _ p.1 q.1 p.2 q.2 inf_le_left inf_le_right
  let c := (Scheme.ΓSpecIso (.of A)).inv ≫ (h ≫ Proj.toSpecCoeff (𝒫 (I × J))).appTop
  have hh : h = L.projectiveMap σ c.hom hcover := by
    refine Scheme.Hom.ext_of_appLE_awayXRatio _ _
      (L.projectiveMap_appTop_toSpecCoeff σ hcover _).symm
      (fun p => L.obj.nonvanishingLocus (σ p)) hcover (fun p => (hσ p).le.trans (hle p))
      (fun p => (L.projectiveMap_preimage_basicOpen σ c.hom hcover p).ge) fun p q => ?_
    rw [L.projectiveMap_appLE_awayXRatio]
    refine (L.eq_sectionRatio_iff σ p q _).mpr ?_
    rw [L.sectionOnNonvanishing_def, L.sectionOnNonvanishing_def]
    exact key _ p q (hσ p)
  rw [hh]
  exact ⟨L.projectiveMapPullbackTwistingSheafIso σ c.hom hcover⟩

end HodgeAtoms.RelativeSegre
