module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartMap_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartMap_res
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- A chart morphism for a homogeneous section `s` over `W`: a morphism from the
nonvanishing locus of `sectionMap s` to the relative Proj of `A`, defined by a chart ring
homomorphism `φring` (satisfying the chart equations) through the standard chart
`D₊(s)` over `W`. The ring map is hidden in the existential. -/
def IsProjChart
    {X Y : Scheme.{0}} (p : X ⟶ Y)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (p.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (W : Y.affineOpens) (d : ℕ) (hd : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d)
    (F : ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
        (sectionMap W d s)).toScheme ⟶ A.obj.relativeProj) : Prop :=
  ∃ (φring : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1 →+*
      Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)))
    (φ : ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W d s)).toScheme ⟶
        Spec (CommRingCat.of (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1)
          s.1))),
    φ = ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W d s)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom φring) ∧
    (∀ (n : ℕ) (a : A.obj.gradedSectionsGrading W.1 (n * d)),
      (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op (sectionMap W (n * d) a) =
        φring (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 n a.1
            a.2) •
          (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op
            (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩)) ∧
    F = φ ≫ (Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
      A.obj.relativeProjCover.f ⟨W.1, W.2⟩)

/-- For every homogeneous `s` of positive degree over `W` there is a chart morphism in
the sense of `IsProjChart`, together with the full chart data of `exists_chartMap`:
the chart morphism to `Spec A(W)_(s)`, injectivity of the chart ring homomorphism and
both forms of the chart equations. -/
theorem IsProjChart.exists_data
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y)
    (isProper_p : AlgebraicGeometry.IsProper p.left)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p.left
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (pX.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (sectionMap_injective : ∀ (W : Y.affineOpens) (d : ℕ),
      Function.Injective (sectionMap W d))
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
    (W : Y.affineOpens) (d : ℕ) (hd : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d) :
    ∃ (F : ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
          (sectionMap W d s)).toScheme ⟶ A.obj.relativeProj),
      IsProjChart p.left lineBundle A sectionMap W d hd s F ∧
      ∃ (φring : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1 →+*
          Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
            (sectionMap W d s)))
        (φ : ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
              (sectionMap W d s)).toScheme ⟶
            Spec (CommRingCat.of
              (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1))),
        F = φ ≫ (Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
            A.obj.relativeProjCover.f ⟨W.1, W.2⟩) ∧
        φ = ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
              (sectionMap W d s)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom φring) ∧
        Function.Injective φring ∧
        (∀ (n : ℕ) (t : A.obj.gradedSectionsGrading W.1 (n • d)),
          (TauCeti.tensorPow lineBundle.obj (n • d)).presheaf.map
              (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                (sectionMap W d s))).op (sectionMap W (n • d) t) =
            (((Scheme.ΓSpecIso _).inv ≫ φ.appTop ≫
                (IsOpenImmersion.ΓIsoTop
                  ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
                    (sectionMap W d s)).ι).hom ≫
              X.presheaf.map
                (eqToHom (Scheme.Opens.opensRange_ι
                  ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
                    (sectionMap W d s))).symm).op)
              (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 n t.1
                t.2)) •
              (TauCeti.tensorPow lineBundle.obj (n • d)).presheaf.map
                (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                  (sectionMap W d s))).op
                (sectionMap W (n • d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩)) := by
  obtain ⟨φring, φ, hφ, hφring, hinj, heq⟩ := exists_chartMap x y p isProper_p
    lineBundle A sectionMap sectionMap_injective sectionMap_one sectionMap_mul W d hd s
  exact ⟨φ ≫ (Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
      A.obj.relativeProjCover.f ⟨W.1, W.2⟩),
    ⟨φring, φ, hφ, hφring, rfl⟩, φring, φ, rfl, hφ, hinj, heq⟩

/-- One ring map for the chart of a homogeneous section `s` of positive degree over `W`: it is
injective, satisfies the chart equations, and its chart morphism to the relative Proj is a chart in
the sense of `IsProjChart` and satisfies the chart equations of the chamber quotient. -/
theorem IsProjChart.exists_ring
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y)
    (isProper_p : AlgebraicGeometry.IsProper p.left)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p.left
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (pX.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (sectionMap_injective : ∀ (W : Y.affineOpens) (d : ℕ),
      Function.Injective (sectionMap W d))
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
    (W : Y.affineOpens) (d : ℕ) (hd : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d) :
    ∃ φring : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1 →+*
        Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)),
      Function.Injective φring ∧
      (∀ (n : ℕ) (a : A.obj.gradedSectionsGrading W.1 (n * d)),
        (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op (sectionMap W (n * d) a) =
          φring (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 n a.1
              a.2) •
            (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
              (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                (sectionMap W d s))).op
              (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩)) ∧
      IsProjChart p.left lineBundle A sectionMap W d hd s
        (((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)).toSpecΓ ≫
          Spec.map (CommRingCat.ofHom φring) ≫
          Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
            A.obj.relativeProjCover.f ⟨W.1, W.2⟩) ∧
        (∀ (n : ℕ) (t : A.obj.gradedSectionsGrading W.1 (n • d)),
          (TauCeti.tensorPow lineBundle.obj (n • d)).presheaf.map
              (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                (sectionMap W d s))).op (sectionMap W (n • d) t) =
            (((Scheme.ΓSpecIso _).inv ≫
                (((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
                  (sectionMap W d s)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom φring)).appTop ≫
                (IsOpenImmersion.ΓIsoTop
                  ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
                    (sectionMap W d s)).ι).hom ≫
              X.presheaf.map
                (eqToHom (Scheme.Opens.opensRange_ι
                  ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
                    (sectionMap W d s))).symm).op)
              (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 n t.1
                t.2)) •
              (TauCeti.tensorPow lineBundle.obj (n • d)).presheaf.map
                (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                  (sectionMap W d s))).op
                (sectionMap W (n • d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩)) := by
  obtain ⟨φring, φ, hφ, hφring, hinj, heq⟩ := exists_chartMap x y p isProper_p
    lineBundle A sectionMap sectionMap_injective sectionMap_one sectionMap_mul W d hd s
  subst hφ
  exact ⟨φring, hinj, hφring, ⟨φring, _, rfl, hφring, (Category.assoc _ _ _).symm⟩, heq⟩

/-- Left multiplication compatibility of chart morphisms: for charts `F` of `s` and `G`
of `s * t` over the same `W`, the restriction of `F` to the nonvanishing locus of `s * t`
is `G`. -/
theorem IsProjChart.mul_left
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
    (F : ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
        (sectionMap W d s)).toScheme ⟶ A.obj.relativeProj)
    (G : ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
        (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩)).toScheme ⟶
      A.obj.relativeProj)
    (hF : IsProjChart p.left lineBundle A sectionMap W d hd s F)
    (hG : IsProjChart p.left lineBundle A sectionMap W (d + e)
      (hd.trans_le (Nat.le_add_right d e))
      ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ G)
    (hle : (TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
        (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩) ≤
      (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) :
    X.homOfLE hle ≫ F = G := by
  obtain ⟨φring, φ, hφ, hφring, hFeq⟩ := hF
  obtain ⟨φring', φ', hφ', hφring', hGeq⟩ := hG
  rw [hFeq, hGeq]
  exact chartMap_mul_proj x y p lineBundle A sectionMap sectionMap_one sectionMap_mul
    W d e hd he s t φring hφring φring' hφring' φ hφ φ' hφ' hle

/-- Right multiplication compatibility of chart morphisms: for charts `F` of `t` and `G`
of `s * t` over the same `W`, the restriction of `F` to the nonvanishing locus of `s * t`
is `G`. -/
theorem IsProjChart.mul_right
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
    (F : ((TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus
        (sectionMap W e t)).toScheme ⟶ A.obj.relativeProj)
    (G : ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
        (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩)).toScheme ⟶
      A.obj.relativeProj)
    (hF : IsProjChart p.left lineBundle A sectionMap W e he t F)
    (hG : IsProjChart p.left lineBundle A sectionMap W (d + e)
      (hd.trans_le (Nat.le_add_right d e))
      ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ G)
    (hle : (TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
        (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩) ≤
      (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W e t)) :
    X.homOfLE hle ≫ F = G := by
  obtain ⟨φring, φ, hφ, hφring, hFeq⟩ := hF
  obtain ⟨φring', φ', hφ', hφring', hGeq⟩ := hG
  rw [hFeq, hGeq]
  exact chartMap_mul_proj_right x y p lineBundle A sectionMap sectionMap_one sectionMap_mul
    W d e hd he s t φring hφring φring' hφring' φ hφ φ' hφ' hle

/-- Restriction compatibility of chart morphisms: for a chart `F` of `s` over `W` and a
chart `G` of the restriction of `s` to a smaller affine open `W''` which is a basic open
of `W`, the restriction of `F` to the nonvanishing locus of the restricted section is
`G` — provided that nonvanishing locus, as an open of `X`, lies in that of `s`. -/
theorem IsProjChart.res
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y)
    (isProper_p : AlgebraicGeometry.IsProper p.left)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p.left
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (pX.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (sectionMap_injective : ∀ (W : Y.affineOpens) (d : ℕ),
      Function.Injective (sectionMap W d))
    (sectionMap_res : ∀ {W W' : Y.affineOpens} (h : W ≤ W') (d : ℕ)
      (s : A.obj.gradedSectionsGrading W'.1 d),
      let pX : X ⟶ Y := p.left
      sectionMap W d
        ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
          (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩ =
        (TauCeti.tensorPow lineBundle.obj d).presheaf.map
          (homOfLE (Set.preimage_mono h : pX ⁻¹ᵁ W.1 ≤ pX ⁻¹ᵁ W'.1)).op
          (sectionMap W' d s))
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
    (W'' W : Y.affineOpens) (h : W'' ≤ W) (f : Γ(Y, W.1)) (hf : W''.1 = Y.basicOpen f)
    (d : ℕ) (hd : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d)
    (F : ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
        (sectionMap W d s)).toScheme ⟶ A.obj.relativeProj)
    (G : ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
        (sectionMap W'' d ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
          (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩)).toScheme ⟶
      A.obj.relativeProj)
    (hF : IsProjChart p.left lineBundle A sectionMap W d hd s F)
    (hG : IsProjChart p.left lineBundle A sectionMap W'' d hd
      ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
        (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩ G)
    (hle : (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
        (sectionMap W'' d ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
          (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩) ≤
      (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) :
    X.homOfLE hle ≫ F = G := by
  obtain ⟨φring, φ, hφ, hφring, hFeq⟩ := hF
  obtain ⟨φring', φ', hφ', hφring', hGeq⟩ := hG
  have hres := chartRingHom_res x y p isProper_p lineBundle A sectionMap
    sectionMap_injective sectionMap_res sectionMap_one sectionMap_mul W'' W h d hd s
    φring hφring φring' hφring'
  rw [hFeq, hGeq]
  exact chartMap_res_proj x y p lineBundle A sectionMap W'' W h f hf d hd s
    φring φring' φ hφ φ' hφ' hle hres

/-- A chart morphism lies over `p`: its composite with the structure morphism of the
relative Proj is the inclusion of the nonvanishing locus followed by `p`. -/
theorem IsProjChart.comp_base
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
    (F : ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
        (sectionMap W d s)).toScheme ⟶ A.obj.relativeProj)
    (hF : IsProjChart p.left lineBundle A sectionMap W d hd s F) :
    F ≫ A.obj.relativeProjToBase =
      ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
        (sectionMap W d s)).ι ≫ p.left := by
  obtain ⟨φring, φ, hφ, hφring, hFeq⟩ := hF
  rw [hFeq, Category.assoc]
  exact chartMap_comp_relativeProjToBase x y p lineBundle A sectionMap sectionMap_one
    sectionMap_mul W d hd s φring hφring φ hφ


/-- Unpacking a chart morphism: the existential ring map and chart morphism to
`Spec A(W)_(s)` defining it, with the chart equations. -/
theorem IsProjChart.spec
    {X Y : Scheme.{0}} (p : X ⟶ Y)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (p.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (W : Y.affineOpens) (d : ℕ) (hd : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d)
    (F : ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
        (sectionMap W d s)).toScheme ⟶ A.obj.relativeProj)
    (hF : IsProjChart p lineBundle A sectionMap W d hd s F) :
    ∃ (φring : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1 →+*
        Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)))
      (φ : ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
            (sectionMap W d s)).toScheme ⟶
          Spec (CommRingCat.of (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1)
            s.1))),
      φ = ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
            (sectionMap W d s)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom φring) ∧
      (∀ (n : ℕ) (a : A.obj.gradedSectionsGrading W.1 (n * d)),
        (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op (sectionMap W (n * d) a) =
          φring (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 n a.1
              a.2) •
            (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
              (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                (sectionMap W d s))).op
              (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩)) ∧
      F = φ ≫ (Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
        A.obj.relativeProjCover.f ⟨W.1, W.2⟩) :=
  hF

end HodgeAtoms
