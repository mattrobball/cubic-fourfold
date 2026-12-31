module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartRingHom
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.OpenImmersion

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- The identification of sections over an open subscheme with sections over the open,
composed with the inverse top isomorphism, is the identity. -/
theorem topIso_inv_comp_ΓIsoTop_hom {X : Scheme} (U : X.Opens) :
    (U.topIso.inv ≫ (IsOpenImmersion.ΓIsoTop U.ι).hom ≫
      X.presheaf.map (eqToHom (Scheme.Opens.opensRange_ι U).symm).op) = 𝟙 _ := by
  simp only [IsOpenImmersion.ΓIsoTop, Scheme.Opens.topIso, Scheme.Opens.ι_appIso]
  show (X.presheaf.map (eqToHom (Scheme.Opens.ι_image_top U)).op ≫
      X.presheaf.map (eqToHom (U.ι.image_top_eq_opensRange).symm).op ≫
      X.presheaf.map (eqToHom (Scheme.Opens.opensRange_ι U).symm).op) = 𝟙 _
  simp only [← Functor.map_comp, eqToHom_op, eqToHom_trans, eqToHom_refl]
  first | exact Functor.map_id _ | rfl | simp

/-- The chart pullback map for a morphism defined by a ring homomorphism out of the
degree-zero localization is that ring homomorphism. -/
theorem chartMap_alpha_eq {X : Scheme} (U : X.Opens) {R : Type} [CommRing R]
    (φring : R →+* Γ(X, U)) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φring)).appTop ≫
      (IsOpenImmersion.ΓIsoTop U.ι).hom ≫
      X.presheaf.map (eqToHom (Scheme.Opens.opensRange_ι U).symm).op =
    CommRingCat.ofHom φring := by
  rw [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop,
    Scheme.ΓSpecIso_naturality_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [topIso_inv_comp_ΓIsoTop_hom]
  simp

/-- The chart morphism attached to the chart ring homomorphism: for a homogeneous `s` of
positive degree `d` over an affine open `W`, there is a morphism from the nonvanishing locus
of `sectionMap s` to the spectrum of `A(W)_(s)`, defined by the injective chart ring
homomorphism, satisfying the chart equations in both the ring-homomorphism and the
`IsChamberQuotientOnCharts` form. -/
theorem exists_chartMap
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
    ∃ (φring : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1 →+*
        Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)))
      (φ : ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
            (sectionMap W d s)).toScheme ⟶
          Spec (CommRingCat.of
            (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1))),
      φ = ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
            (sectionMap W d s)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom φring) ∧
      (∀ (n : ℕ) (t : A.obj.gradedSectionsGrading W.1 (n * d)),
        (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op (sectionMap W (n * d) t) =
          φring (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 n t.1
              t.2) •
            (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
              (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
                (sectionMap W d s))).op
              (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩)) ∧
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
  classical
  obtain ⟨φring, hφring, hinj⟩ := exists_chartRingHom x y p isProper_p lineBundle A
    sectionMap sectionMap_injective sectionMap_one sectionMap_mul W d hd s
  refine ⟨φring, ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
      (sectionMap W d s)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom φring), rfl, hφring, hinj,
    fun n t => ?_⟩
  have hα := chartMap_alpha_eq
    ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) φring
  show (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map _
        (sectionMap W (n * d) t) =
      _ • (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map _
        (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩)
  rw [hφring n t]
  congr 1
  exact (ConcreteCategory.congr_hom hα
    (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 n t.1 t.2)).symm

end HodgeAtoms
