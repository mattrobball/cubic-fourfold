module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.tensorCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.tensorPow_iterated
import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- A section from `A` whose image restricts to zero on the nonvanishing locus of
`sectionMap s` is killed by a power of `s` in `A`. -/
theorem exists_mul_pow_eq_zero_of_res_eq_zero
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
    (W : Y.affineOpens) (d : ℕ) (s : A.obj.gradedSectionsGrading W.1 d)
    (n : ℕ) (t : A.obj.gradedSectionsGrading W.1 (n * d))
    (h : (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
        (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
          (sectionMap W d s))).op (sectionMap W (n * d) t) = 0) :
    ∃ k : ℕ, t.1 * s.1 ^ k = 0 := by
  classical
  haveI : AlgebraicGeometry.IsProper p.left := isProper_p
  haveI := isInvertible_lineBundleTensorPow lineBundle d
  haveI := isInvertible_lineBundleTensorPow lineBundle (n * d)
  have hcompact := p.left.isCompact_preimage (U := W.1) W.2.isCompact
  obtain ⟨k, hk⟩ := exists_tmulRight_tensorPowSection_eq_zero
    (TauCeti.tensorPow lineBundle.obj (n * d)) hcompact (sectionMap W d s)
    (sectionMap W (n * d) t) h
  obtain ⟨e, he⟩ := exists_tensorPow_tensorPow_iso_sectionMap_pow x y p lineBundle A
    sectionMap sectionMap_one sectionMap_mul W d s k
  have htens : ((TauCeti.tensorPowAddIso lineBundle.obj (n * d) (k * d)).hom.app (p.left ⁻¹ᵁ W.1))
        (((Iso.refl _ ⊗ᵢ e).hom.app (p.left ⁻¹ᵁ W.1))
          (tmulRight (TauCeti.tensorPow lineBundle.obj (n * d))
            (tensorPowSection (sectionMap W d s) k) (sectionMap W (n * d) t))) =
      sectionMap W (k * d + n * d)
        ⟨s.1 ^ k * t.1, SetLike.mul_mem_graded (SetLike.pow_mem_graded k s.2) t.2⟩ := by
    have hmul := sectionMap_mul W (n * d) (k * d) t
      ⟨s.1 ^ k, SetLike.pow_mem_graded k s.2⟩
    rw [hmul]
    congr 1
    rw [show (Iso.refl _ ⊗ᵢ e).hom = (Iso.refl _).hom ⊗ₘ e.hom from rfl,
      tensorHom_app_tmulRight, he]
    simp
  have hzero : sectionMap W (k * d + n * d)
        ⟨s.1 ^ k * t.1, SetLike.mul_mem_graded (SetLike.pow_mem_graded k s.2) t.2⟩ = 0 := by
    rw [← htens, hk]
    simp
  have hsub : (⟨s.1 ^ k * t.1, SetLike.mul_mem_graded (SetLike.pow_mem_graded k s.2) t.2⟩ :
      A.obj.gradedSectionsGrading W.1 (k * d + n * d)) = 0 :=
    sectionMap_injective W _ (by rw [hzero]; simp)
  exact ⟨k, by
    have := congrArg Subtype.val hsub
    simpa [mul_comm] using this⟩

/-- Every function on the nonvanishing locus of `sectionMap s` extends, after
multiplication by a large tensor power of `sectionMap s`, to a section over `p⁻¹(W)`. -/
theorem eventually_exists_sectionMap_eq_smul_pow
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
    (W : Y.affineOpens) (d : ℕ) (s : A.obj.gradedSectionsGrading W.1 d)
    (f : Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ t : Γ(TauCeti.tensorPow lineBundle.obj (n * d),
        p.left ⁻¹ᵁ W.1),
      (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op t =
        f • (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op
          (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩) := by
  classical
  haveI : AlgebraicGeometry.IsProper p.left := isProper_p
  haveI := isInvertible_lineBundleTensorPow lineBundle d
  have hcompact := p.left.isCompact_preimage (U := W.1) W.2.isCompact
  have hqs : IsQuasiSeparated ((p.left ⁻¹ᵁ W.1) : Set (Over.mk x).left) :=
    p.left.isQuasiSeparated_preimage W.2.isQuasiSeparated
  filter_upwards [eventually_exists_map_eq_smul_tensorPowSection hcompact hqs
    (sectionMap W d s) f] with n hn
  obtain ⟨t', ht'⟩ := hn
  obtain ⟨e, he⟩ := exists_tensorPow_tensorPow_iso_sectionMap_pow x y p lineBundle A
    sectionMap sectionMap_one sectionMap_mul W d s n
  refine ⟨e.hom.app (p.left ⁻¹ᵁ W.1) t', ?_⟩
  have hnat : ∀ {M N : X.Modules} (φ : M ⟶ N) (u : Γ(M, p.left ⁻¹ᵁ W.1)),
      N.presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op (φ.app (p.left ⁻¹ᵁ W.1) u) =
        φ.app ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))
          (M.presheaf.map (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op u) := by
    intro M N φ u
    have h := congrArg (fun θ => θ.hom u)
      (φ.mapPresheaf.naturality (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
        (sectionMap W d s))).op)
    simpa [Hom.app_apply] using h.symm
  rw [hnat e.hom t', ht']
  simp [← map_tensorPowSection, ← hnat e.hom (tensorPowSection (sectionMap W d s) n), he]

end HodgeAtoms
