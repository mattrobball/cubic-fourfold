module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartMap_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartMap_mul_right
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.sectionMap_congr
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.RelativeProj.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- Restricting a map to `Spec` defined by a ring homomorphism along an open inclusion
agrees with precomposing the restricted ring homomorphism's map with the localization
map of spectra. -/
theorem homOfLE_toSpecΓ_specMap_eq {X : Scheme} {U' U : X.Opens} (hle : U' ≤ U)
    {R R' : Type} [CommRing R] [CommRing R'] (χ : R →+* Γ(X, U)) (χ' : R' →+* Γ(X, U'))
    (ρ : R →+* R') (h : ∀ z, (X.presheaf.map (homOfLE hle).op).hom (χ z) = χ' (ρ z)) :
    X.homOfLE hle ≫ (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom χ)) =
      U'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom χ') ≫ Spec.map (CommRingCat.ofHom ρ) := by
  calc X.homOfLE hle ≫ (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom χ))
      = (X.homOfLE hle ≫ U.toSpecΓ) ≫ Spec.map (CommRingCat.ofHom χ) :=
        (Category.assoc _ _ _).symm
    _ = (U'.toSpecΓ ≫ Spec.map (X.presheaf.map (homOfLE hle).op)) ≫
          Spec.map (CommRingCat.ofHom χ) := by
        rw [Scheme.Opens.toSpecΓ_SpecMap_presheaf_map]
    _ = U'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom χ ≫ X.presheaf.map (homOfLE hle).op) := by
        rw [Category.assoc, ← Spec.map_comp]
    _ = U'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ ≫ CommRingCat.ofHom χ') := by
        congr 2
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro z
        simp only [CommRingCat.hom_comp, CommRingCat.ofHom_hom, RingHom.comp_apply]
        exact h z
    _ = U'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom χ') ≫ Spec.map (CommRingCat.ofHom ρ) := by
        rw [Spec.map_comp]

/-- The chart morphisms for `s` and for `s * t` over the same affine open `W` agree on
the nonvanishing locus of `sectionMap (s * t)` as maps to the relative Proj. -/
theorem chartMap_mul_proj
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p.left
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (pX.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (sectionMap_one : ∀ (W : Y.affineOpens),
      sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩ =
        (1 : Γ(X, (p.left : X ⟶ Y) ⁻¹ᵁ W.1)))
    (sectionMap_mul : ∀ (W : Y.affineOpens) (m n : ℕ)
      (s : A.obj.gradedSectionsGrading W.1 m)
      (t : A.obj.gradedSectionsGrading W.1 n),
      sectionMap W (n + m) ⟨t.1 * s.1, SetLike.mul_mem_graded t.2 s.2⟩ =
        (TauCeti.tensorPowAddIso lineBundle.obj m n).hom.app _
          (tmulRight (TauCeti.tensorPow lineBundle.obj m)
            (sectionMap W n t) (sectionMap W m s)))
    (W : Y.affineOpens) (d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (s : A.obj.gradedSectionsGrading W.1 d)
    (t : A.obj.gradedSectionsGrading W.1 e)
    (φring : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1 →+*
      Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)))
    (hφring : ∀ (n : ℕ) (a : A.obj.gradedSectionsGrading W.1 (n * d)),
      (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op (sectionMap W (n * d) a) =
        φring (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 n a.1
            a.2) •
          (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op
            (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩))
    (φring' : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1)
        ((⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ :
          A.obj.gradedSectionsGrading W.1 (d + e)).1) →+*
      Γ(X, (TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
        (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩)))
    (hφring' : ∀ (n : ℕ) (a : A.obj.gradedSectionsGrading W.1 (n * (d + e))),
      (TauCeti.tensorPow lineBundle.obj (n * (d + e))).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus_le
            (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩))).op
            (sectionMap W (n * (d + e)) a) =
        φring' (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1)
            (SetLike.mul_mem_graded s.2 t.2) n a.1 a.2) •
          (TauCeti.tensorPow lineBundle.obj (n * (d + e))).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus_le
              (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩))).op
            (sectionMap W (n * (d + e))
              ⟨(s.1 * t.1) ^ n, SetLike.pow_mem_graded n (SetLike.mul_mem_graded s.2 t.2)⟩))
    (φ : ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W d s)).toScheme ⟶
        Spec (CommRingCat.of (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1)
          s.1)))
    (hφ : φ = ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W d s)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom φring))
    (φ' : ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
          (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩)).toScheme ⟶
        Spec (CommRingCat.of (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1)
          ((⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ :
            A.obj.gradedSectionsGrading W.1 (d + e)).1))))
    (hφ' : φ' = ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
          (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩)).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom φring'))
    (hle : (TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
        (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩) ≤
      (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) :
    X.homOfLE hle ≫ φ ≫
        (Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
          A.obj.relativeProjCover.f ⟨W.1, W.2⟩) =
      φ' ≫ (Proj.awayι (A.obj.gradedSectionsGrading W.1)
          ((⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ :
            A.obj.gradedSectionsGrading W.1 (d + e)).1)
          (SetLike.mul_mem_graded s.2 t.2) (hd.trans_le (Nat.le_add_right d e)) ≫
        A.obj.relativeProjCover.f ⟨W.1, W.2⟩) := by
  classical
  have hring := chartRingHom_mul x y p lineBundle A sectionMap sectionMap_one sectionMap_mul
    W d e hd he s t φring hφring φring' hφring' hle
  have hL1 : X.homOfLE hle ≫ φ =
      φ' ≫ Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.awayMap (A.obj.gradedSectionsGrading W.1) t.2
          (show (⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ :
              A.obj.gradedSectionsGrading W.1 (d + e)).1 = s.1 * t.1 from rfl))) := by
    rw [hφ, hφ', Category.assoc]
    exact homOfLE_toSpecΓ_specMap_eq hle φring φring' _ hring
  calc X.homOfLE hle ≫ φ ≫
        (Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
          A.obj.relativeProjCover.f ⟨W.1, W.2⟩)
      = φ' ≫ (Spec.map (CommRingCat.ofHom
            (HomogeneousLocalization.awayMap (A.obj.gradedSectionsGrading W.1) t.2
              (show (⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ :
                  A.obj.gradedSectionsGrading W.1 (d + e)).1 = s.1 * t.1 from rfl))) ≫
          Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd) ≫
        A.obj.relativeProjCover.f ⟨W.1, W.2⟩ := by
        rw [← Category.assoc (X.homOfLE hle) φ _, hL1]
        exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
    _ = φ' ≫ (Proj.awayι (A.obj.gradedSectionsGrading W.1)
          ((⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ :
            A.obj.gradedSectionsGrading W.1 (d + e)).1)
          (SetLike.mul_mem_graded s.2 t.2) (hd.trans_le (Nat.le_add_right d e)) ≫
        A.obj.relativeProjCover.f ⟨W.1, W.2⟩) := by
        rw [Proj.SpecMap_awayMap_awayι]

/-- The chart morphisms for `s` over `W` and for its restriction to a smaller affine
open `W'` which is a basic open of `W` agree on the nonvanishing locus of the restricted
section as maps to the relative Proj. -/
theorem chartMap_res_proj
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p.left
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (pX.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (W' W : Y.affineOpens) (h : W' ≤ W) (f : Γ(Y, W.1)) (hf : W'.1 = Y.basicOpen f)
    (d : ℕ) (hd : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d)
    (φring : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1 →+*
      Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)))
    (φring' : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W'.1)
        ((A.obj.restrictGradedSectionsGradedHom (homOfLE h)) s.1) →+*
      Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
        (sectionMap W' d ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
          (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩)))
    (φ : ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W d s)).toScheme ⟶
        Spec (CommRingCat.of (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1)
          s.1)))
    (hφ : φ = ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W d s)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom φring))
    (φ' : ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W' d ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
            (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩)).toScheme ⟶
        Spec (CommRingCat.of (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W'.1)
          ((A.obj.restrictGradedSectionsGradedHom (homOfLE h)) s.1))))
    (hφ' : φ' = ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W' d ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
            (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩)).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom φring'))
    (hle : (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
        (sectionMap W' d ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
          (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩) ≤
      (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))
    (hres : ∀ z : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1,
      (X.presheaf.map (homOfLE hle).op).hom (φring z) =
        φring' (HomogeneousLocalization.Away.map
          (A.obj.restrictGradedSectionsGradedHom (homOfLE h)) s.1 z)) :
    X.homOfLE hle ≫ φ ≫
        (Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
          A.obj.relativeProjCover.f ⟨W.1, W.2⟩) =
      φ' ≫ (Proj.awayι (A.obj.gradedSectionsGrading W'.1)
          ((A.obj.restrictGradedSectionsGradedHom (homOfLE h)) s.1)
          ((A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2) hd ≫
        A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩) := by
  classical
  let g := A.obj.restrictGradedSectionsGradedHom (homOfLE h)
  let U' : Y.AffineZariskiSite := ⟨W'.1, W'.2⟩
  let U : Y.AffineZariskiSite := ⟨W.1, W.2⟩
  have hi : U' ⟶ U :=
    CategoryTheory.homOfLE (show U' ≤ U from ⟨f, hf.symm⟩)
  have hmap_eq : (Scheme.AffineZariskiSite.toOpensFunctor Y).map hi = homOfLE h :=
    Subsingleton.elim _ _
  have hf_irr : HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading W'.1) ≤
      (HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading W.1)).map g := by
    have h0 := CommMon.irrelevant_le_map_restrictGradedSections_toOpensFunctor
      (A := A.obj) hi
    rw [hmap_eq] at h0
    exact h0
  have hglue : Proj.map g hf_irr ≫ A.obj.relativeProjCover.f ⟨W.1, W.2⟩ =
      A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩ := by
    have h0 := CommMon.relativeProjGluingData_functor_map_comp_relativeProjCover_f
      (A := A.obj) (i := hi)
    rw [CommMon.relativeProjGluingData_functor_map, hmap_eq] at h0
    exact h0
  have hL1 : X.homOfLE hle ≫ φ =
      φ' ≫ Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map g s.1)) := by
    rw [hφ, hφ', Category.assoc]
    exact homOfLE_toSpecΓ_specMap_eq hle φring φring' _ hres
  calc X.homOfLE hle ≫ φ ≫
        (Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
          A.obj.relativeProjCover.f ⟨W.1, W.2⟩)
      = φ' ≫ (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map g s.1)) ≫
          Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd) ≫
        A.obj.relativeProjCover.f ⟨W.1, W.2⟩ := by
        rw [← Category.assoc (X.homOfLE hle) φ _, hL1]
        exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
    _ = φ' ≫ (Proj.awayι (A.obj.gradedSectionsGrading W'.1) (g s.1) (g.map_mem s.2) hd ≫
          Proj.map g hf_irr) ≫ A.obj.relativeProjCover.f ⟨W.1, W.2⟩ := by
        rw [← Proj.awayι_comp_map]
    _ = φ' ≫ (Proj.awayι (A.obj.gradedSectionsGrading W'.1) (g s.1) (g.map_mem s.2) hd ≫
          A.obj.relativeProjCover.f ⟨W'.1, W'.2⟩) := by
        exact congrArg _ ((Category.assoc _ _ _).trans (congrArg _ hglue))

/-- Right-handed form of `chartMap_mul_proj`: the chart morphisms for `t` and for
`s * t` over the same affine open `W` agree on the nonvanishing locus of
`sectionMap (s * t)` as maps to the relative Proj. -/
theorem chartMap_mul_proj_right
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p.left
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (pX.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (sectionMap_one : ∀ (W : Y.affineOpens),
      sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩ =
        (1 : Γ(X, (p.left : X ⟶ Y) ⁻¹ᵁ W.1)))
    (sectionMap_mul : ∀ (W : Y.affineOpens) (m n : ℕ)
      (s : A.obj.gradedSectionsGrading W.1 m)
      (t : A.obj.gradedSectionsGrading W.1 n),
      sectionMap W (n + m) ⟨t.1 * s.1, SetLike.mul_mem_graded t.2 s.2⟩ =
        (TauCeti.tensorPowAddIso lineBundle.obj m n).hom.app _
          (tmulRight (TauCeti.tensorPow lineBundle.obj m)
            (sectionMap W n t) (sectionMap W m s)))
    (W : Y.affineOpens) (d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (s : A.obj.gradedSectionsGrading W.1 d)
    (t : A.obj.gradedSectionsGrading W.1 e)
    (φring : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) t.1 →+*
      Γ(X, (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W e t)))
    (hφring : ∀ (n : ℕ) (a : A.obj.gradedSectionsGrading W.1 (n * e)),
      (TauCeti.tensorPow lineBundle.obj (n * e)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus_le
            (sectionMap W e t))).op (sectionMap W (n * e) a) =
        φring (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) t.2 n a.1
            a.2) •
          (TauCeti.tensorPow lineBundle.obj (n * e)).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus_le
              (sectionMap W e t))).op
            (sectionMap W (n * e) ⟨t.1 ^ n, SetLike.pow_mem_graded n t.2⟩))
    (φring' : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1)
        ((⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ :
          A.obj.gradedSectionsGrading W.1 (d + e)).1) →+*
      Γ(X, (TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
        (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩)))
    (hφring' : ∀ (n : ℕ) (a : A.obj.gradedSectionsGrading W.1 (n * (d + e))),
      (TauCeti.tensorPow lineBundle.obj (n * (d + e))).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus_le
            (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩))).op
            (sectionMap W (n * (d + e)) a) =
        φring' (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1)
            (SetLike.mul_mem_graded s.2 t.2) n a.1 a.2) •
          (TauCeti.tensorPow lineBundle.obj (n * (d + e))).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus_le
              (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩))).op
            (sectionMap W (n * (d + e))
              ⟨(s.1 * t.1) ^ n, SetLike.pow_mem_graded n (SetLike.mul_mem_graded s.2 t.2)⟩))
    (φ : ((TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus
          (sectionMap W e t)).toScheme ⟶
        Spec (CommRingCat.of (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1)
          t.1)))
    (hφ : φ = ((TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus
          (sectionMap W e t)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom φring))
    (φ' : ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
          (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩)).toScheme ⟶
        Spec (CommRingCat.of (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1)
          ((⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ :
            A.obj.gradedSectionsGrading W.1 (d + e)).1))))
    (hφ' : φ' = ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
          (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩)).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom φring'))
    (hle : (TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
        (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩) ≤
      (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W e t)) :
    X.homOfLE hle ≫ φ ≫
        (Proj.awayι (A.obj.gradedSectionsGrading W.1) t.1 t.2 he ≫
          A.obj.relativeProjCover.f ⟨W.1, W.2⟩) =
      φ' ≫ (Proj.awayι (A.obj.gradedSectionsGrading W.1)
          ((⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ :
            A.obj.gradedSectionsGrading W.1 (d + e)).1)
          (SetLike.mul_mem_graded s.2 t.2) (hd.trans_le (Nat.le_add_right d e)) ≫
        A.obj.relativeProjCover.f ⟨W.1, W.2⟩) := by
  classical
  have hring := chartRingHom_mul_right x y p lineBundle A sectionMap sectionMap_one
    sectionMap_mul W d e hd he s t φring hφring φring' hφring' hle
  have hL1 : X.homOfLE hle ≫ φ =
      φ' ≫ Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.awayMap (A.obj.gradedSectionsGrading W.1) s.2
          (show (⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ :
              A.obj.gradedSectionsGrading W.1 (d + e)).1 = t.1 * s.1 from mul_comm _ _))) := by
    rw [hφ, hφ', Category.assoc]
    exact homOfLE_toSpecΓ_specMap_eq hle φring φring' _ hring
  calc X.homOfLE hle ≫ φ ≫
        (Proj.awayι (A.obj.gradedSectionsGrading W.1) t.1 t.2 he ≫
          A.obj.relativeProjCover.f ⟨W.1, W.2⟩)
      = φ' ≫ (Spec.map (CommRingCat.ofHom
            (HomogeneousLocalization.awayMap (A.obj.gradedSectionsGrading W.1) s.2
              (show (⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ :
                  A.obj.gradedSectionsGrading W.1 (d + e)).1 = t.1 * s.1 from mul_comm _ _))) ≫
          Proj.awayι (A.obj.gradedSectionsGrading W.1) t.1 t.2 he) ≫
        A.obj.relativeProjCover.f ⟨W.1, W.2⟩ := by
        rw [← Category.assoc (X.homOfLE hle) φ _, hL1]
        exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
    _ = φ' ≫ (Proj.awayι (A.obj.gradedSectionsGrading W.1)
          ((⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ :
            A.obj.gradedSectionsGrading W.1 (d + e)).1)
          (SetLike.mul_mem_graded s.2 t.2) (hd.trans_le (Nat.le_add_right d e)) ≫
        A.obj.relativeProjCover.f ⟨W.1, W.2⟩) := by
        rw [Proj.SpecMap_awayMap_awayι]
        rfl

/-- The chart morphism composed with the inclusion of the chart into the relative Proj
and the structure morphism of the relative Proj is the inclusion of the nonvanishing
locus followed by `p`: the chart ring homomorphism extends the structure ring map. -/
theorem chartMap_comp_relativeProjToBase
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p.left
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (pX.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (sectionMap_one : ∀ (W : Y.affineOpens),
      sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩ =
        (1 : Γ(X, (p.left : X ⟶ Y) ⁻¹ᵁ W.1)))
    (sectionMap_mul : ∀ (W : Y.affineOpens) (m n : ℕ)
      (s : A.obj.gradedSectionsGrading W.1 m)
      (t : A.obj.gradedSectionsGrading W.1 n),
      sectionMap W (n + m) ⟨t.1 * s.1, SetLike.mul_mem_graded t.2 s.2⟩ =
        (TauCeti.tensorPowAddIso lineBundle.obj m n).hom.app _
          (tmulRight (TauCeti.tensorPow lineBundle.obj m)
            (sectionMap W n t) (sectionMap W m s)))
    (W : Y.affineOpens) (d : ℕ) (hd : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d)
    (φring : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1 →+*
      Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)))
    (hφring : ∀ (n : ℕ) (a : A.obj.gradedSectionsGrading W.1 (n * d)),
      (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op (sectionMap W (n * d) a) =
        φring (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 n a.1
            a.2) •
          (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op
            (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩))
    (φ : ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W d s)).toScheme ⟶
        Spec (CommRingCat.of (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1)
          s.1)))
    (hφ : φ = ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W d s)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom φring)) :
    φ ≫ (Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
          A.obj.relativeProjCover.f ⟨W.1, W.2⟩) ≫ A.obj.relativeProjToBase =
      ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
        (sectionMap W d s)).ι ≫ p.left := by
  classical
  have halgAway : ∀ r : Γ(Y, W.1), algebraMap Γ(Y, W.1)
        (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1) r =
      HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 0
        (algebraMap Γ(Y, W.1) (A.sections W) r)
        (by rw [Algebra.algebraMap_eq_smul_one]
            exact Submodule.smul_mem _ _ (by simpa using SetLike.one_mem_graded (A.obj.gradedSectionsGrading W.1))) := by
    intro r
    ext
    simp only [HomogeneousLocalization.Away.val_mk, pow_zero]
    have hcoe : (algebraMap Γ(Y, W.1)
        (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1) r).val =
      algebraMap Γ(Y, W.1) (Localization.Away s.1) r := rfl
    rw [hcoe]
    exact (IsScalarTower.algebraMap_apply Γ(Y, W.1) (A.sections W)
      (Localization.Away s.1) r).symm.trans (Localization.mk_one_eq_algebraMap _).symm
  letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj 0, p.left ⁻¹ᵁ W.1) :=
    Module.compHom _ (p.left.app W.1).hom
  have hsec0 : ∀ r : Γ(Y, W.1),
      sectionMap W 0 ⟨algebraMap Γ(Y, W.1) (A.sections W) r,
          by rw [Algebra.algebraMap_eq_smul_one]
             exact Submodule.smul_mem _ _ (SetLike.one_mem_graded _)⟩ =
        (p.left.app W.1).hom r •
          sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩ := by
    intro r
    have h1 : (⟨algebraMap Γ(Y, W.1) (A.sections W) r,
          by rw [Algebra.algebraMap_eq_smul_one]
             exact Submodule.smul_mem _ _ (SetLike.one_mem_graded _)⟩ :
        A.obj.gradedSectionsGrading W.1 0) =
        r • ⟨1, SetLike.one_mem_graded _⟩ := by
      apply Subtype.ext
      show algebraMap Γ(Y, W.1) (A.sections W) r =
        r • (1 : A.sections W)
      exact Algebra.algebraMap_eq_smul_one r
    rw [h1]
    exact (sectionMap W 0).map_smul r ⟨1, SetLike.one_mem_graded _⟩
  have hχalg : ∀ r : Γ(Y, W.1),
      φring (algebraMap Γ(Y, W.1)
          (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1) r) =
        (X.presheaf.map (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op).hom ((p.left.app W.1).hom r) := by
    intro r
    rw [halgAway]
    have h0 := hφring 0 ⟨algebraMap Γ(Y, W.1) (A.sections W) r,
      by rw [Nat.zero_mul, Algebra.algebraMap_eq_smul_one]
         exact Submodule.smul_mem _ _ (SetLike.one_mem_graded _)⟩
    have hnat : ∀ {M N : X.Modules} (φ : M ⟶ N) (t : Γ(M, p.left ⁻¹ᵁ W.1)),
        N.presheaf.map (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op (φ.app (p.left ⁻¹ᵁ W.1) t) =
          φ.app ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))
            (M.presheaf.map (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op t) := by
      intro M N φ t
      have h := congrArg (fun θ => θ.hom t)
        (φ.mapPresheaf.naturality (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
          (sectionMap W d s))).op)
      simpa [Hom.app_apply] using h.symm
    have e1 : (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj) (Nat.zero_mul d))).hom.app _
        (sectionMap W (0 * d) ⟨algebraMap Γ(Y, W.1) (A.sections W) r,
          by rw [Nat.zero_mul, Algebra.algebraMap_eq_smul_one]
             exact Submodule.smul_mem _ _ (SetLike.one_mem_graded _)⟩) =
        sectionMap W 0 ⟨algebraMap Γ(Y, W.1) (A.sections W) r,
          by rw [Algebra.algebraMap_eq_smul_one]
             exact Submodule.smul_mem _ _ (SetLike.one_mem_graded _)⟩ :=
      sectionMap_congr x y p lineBundle A sectionMap W (Nat.zero_mul d) _ _ rfl
    have e2 : (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj) (Nat.zero_mul d))).hom.app _
        (sectionMap W (0 * d) ⟨s.1 ^ 0, SetLike.pow_mem_graded 0 s.2⟩) =
        sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩ :=
      sectionMap_congr x y p lineBundle A sectionMap W (Nat.zero_mul d) _ _ (pow_zero _)
    have h0' := congrArg ((eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj)
      (Nat.zero_mul d))).hom.app ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
        (sectionMap W d s))) h0
    rw [← hnat, e1, hsec0 r, Scheme.Modules.Hom.app_smul, ← hnat, e2, sectionMap_one] at h0'
    convert h0'.symm using 2
    · congr
    · have h1 : ∀ t : Γ(TauCeti.tensorPow lineBundle.obj 0, p.left ⁻¹ᵁ W.1),
          (TauCeti.tensorPow lineBundle.obj 0).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op t =
            (X.presheaf.map (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op).hom t := fun t => rfl
      apply heq_of_eq
      change φring _ = φring _ • (X.presheaf.map _).hom 1
      rw [map_one]
      exact ((smul_eq_mul _ _).trans (mul_one _)).symm
    · have h1 : ∀ t : Γ(TauCeti.tensorPow lineBundle.obj 0, p.left ⁻¹ᵁ W.1),
          (TauCeti.tensorPow lineBundle.obj 0).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op t =
            (X.presheaf.map (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op).hom t := fun t => rfl
      apply heq_of_eq
      rw [h1]
      congr 1
      exact ((smul_eq_mul _ _).trans (mul_one _)).symm
  have hring : CommRingCat.ofHom (algebraMap Γ(Y, W.1)
        (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1)) ≫
        CommRingCat.ofHom φring =
      CommRingCat.ofHom ((X.presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op).hom.comp (p.left.app W.1).hom) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    simp only [CommRingCat.hom_comp, CommRingCat.ofHom_hom, RingHom.comp_apply]
    exact hχalg r
  calc φ ≫ (Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
          A.obj.relativeProjCover.f ⟨W.1, W.2⟩) ≫ A.obj.relativeProjToBase
      = ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
            (sectionMap W d s)).toSpecΓ ≫
          Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W.1)
            (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1)) ≫
            CommRingCat.ofHom φring) ≫ W.2.fromSpec := by
        calc φ ≫ (Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
              A.obj.relativeProjCover.f ⟨W.1, W.2⟩) ≫ A.obj.relativeProjToBase
            = φ ≫ Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
              (A.obj.relativeProjCover.f ⟨W.1, W.2⟩ ≫ A.obj.relativeProjToBase) :=
              congrArg _ (Category.assoc _ _ _)
          _ = φ ≫ Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
              (Proj.toSpecCoeff (A.obj.gradedSectionsGrading W.1) ≫ W.2.fromSpec) :=
              congrArg _ (congrArg _
                (CommMon.relativeProjCover_f_relativeProjToBase (A.obj) ⟨W.1, W.2⟩))
          _ = φ ≫ (Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
              Proj.toSpecCoeff (A.obj.gradedSectionsGrading W.1)) ≫ W.2.fromSpec :=
              congrArg _ (Category.assoc _ _ _).symm
          _ = φ ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W.1)
              (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1))) ≫
              W.2.fromSpec :=
              congrArg _ (congrArg (· ≫ W.2.fromSpec)
                (Proj.awayι_toSpecCoeff (A.obj.gradedSectionsGrading W.1) s.2 hd))
          _ = ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
                (sectionMap W d s)).toSpecΓ ≫
              Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, W.1)
                (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1)) ≫
                CommRingCat.ofHom φring) ≫ W.2.fromSpec := by
              rw [hφ, Category.assoc (((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
                  (sectionMap W d s)).toSpecΓ),
                ← Category.assoc (Spec.map (CommRingCat.ofHom φring)), ← Spec.map_comp]
    _ = ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
            (sectionMap W d s)).toSpecΓ ≫
          Spec.map (X.presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op) ≫
          Spec.map (p.left.app W.1) ≫ W.2.fromSpec := by
        rw [hring]
        simp only [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom]
        exact congrArg _ (Category.assoc _ _ _)
    _ = ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
            (sectionMap W d s)).ι ≫ p.left := by
        rw [← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map,
          Category.assoc (X.homOfLE _), ← Category.assoc ((p.left ⁻¹ᵁ W.1).toSpecΓ),
          Scheme.Opens.toSpecΓ_naturality, Category.assoc (p.left ∣_ W.1)]
        rw [show X.homOfLE _ ≫ (p.left ∣_ W.1 ≫ ((W.1).toSpecΓ ≫ W.2.fromSpec)) =
            X.homOfLE _ ≫ (p.left ∣_ W.1 ≫ W.1.ι) from
          congrArg _ (congrArg _
            (AlgebraicGeometry.IsAffineOpen.toSpecΓ_fromSpec (hU := W.2)))]
        rw [AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc]
        exact congrArg (· ≫ p.left) (Scheme.homOfLE_ι X _)

end HodgeAtoms
