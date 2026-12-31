module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartRingHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.sectionMap_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.affine_section_basis_gives_immersion.section_trivialization
import StacksFrontier.AlgebraicGeometry.ProjGlobalSectionsAppTop.Basic
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- The nonvanishing locus of `sectionMap (s * t)` is the intersection of the
nonvanishing loci of `sectionMap s` and `sectionMap t`. -/
theorem nonvanishingLocus_sectionMap_mul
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
    (sectionMap_mul : ∀ (W : Y.affineOpens) (m n : ℕ)
      (s : A.obj.gradedSectionsGrading W.1 m)
      (t : A.obj.gradedSectionsGrading W.1 n),
      sectionMap W (n + m) ⟨t.1 * s.1, SetLike.mul_mem_graded t.2 s.2⟩ =
        (TauCeti.tensorPowAddIso lineBundle.obj m n).hom.app _
          (tmulRight (TauCeti.tensorPow lineBundle.obj m)
            (sectionMap W n t) (sectionMap W m s)))
    (W : Y.affineOpens) (d e : ℕ)
    (s : A.obj.gradedSectionsGrading W.1 d)
    (t : A.obj.gradedSectionsGrading W.1 e) :
    (letI := isInvertible_lineBundleTensorPow lineBundle (d + e)
     (TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
       (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩)) =
      (letI := isInvertible_lineBundleTensorPow lineBundle d
       (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) ⊓
        (letI := isInvertible_lineBundleTensorPow lineBundle e
         (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W e t)) := by
  classical
  haveI := isInvertible_lineBundleTensorPow lineBundle d
  haveI := isInvertible_lineBundleTensorPow lineBundle e
  haveI := isInvertible_lineBundleTensorPow lineBundle (d + e)
  haveI := isInvertible_lineBundleTensorPow lineBundle (e + d)
  have hsec : sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ =
      ((TauCeti.tensorPowAddIso lineBundle.obj d e) ≪≫
        (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj) (add_comm e d)))).hom.app _
        (tmulRight (TauCeti.tensorPow lineBundle.obj d)
          (sectionMap W e t) (sectionMap W d s)) := by
    have hc := sectionMap_congr x y p lineBundle A sectionMap W (add_comm e d)
      ⟨t.1 * s.1, SetLike.mul_mem_graded t.2 s.2⟩
      ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ (mul_comm t.1 s.1)
    rw [← hc, sectionMap_mul]
    simp only [Iso.trans_hom, Hom.comp_app, ConcreteCategory.comp_apply]
  rw [hsec]
  exact (nonvanishingLocus_hom_app _ _).trans (nonvanishingLocus_tmulRight _ _)

/-- Naturality of chart ring homomorphisms in the homogeneous element: restricting the
chart ring homomorphism for `s` to the nonvanishing locus of `sectionMap (s * t)` agrees
with the chart ring homomorphism for `s * t` precomposed with the map
`Away(A, s) → Away(A, s * t)`. -/
theorem chartRingHom_mul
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
    (hle : (TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
        (sectionMap W (d + e) ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩) ≤
      (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) :
    ∀ z : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1,
      (X.presheaf.map (homOfLE hle).op).hom (φring z) =
        φring' (HomogeneousLocalization.awayMap (A.obj.gradedSectionsGrading W.1) t.2
          (show (⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩ :
              A.obj.gradedSectionsGrading W.1 (d + e)).1 = s.1 * t.1 from rfl) z) := by
  classical
  haveI := isInvertible_lineBundleTensorPow lineBundle d
  haveI := isInvertible_lineBundleTensorPow lineBundle e
  haveI := isInvertible_lineBundleTensorPow lineBundle (d + e)
  haveI := isInvertible_lineBundleTensorPow lineBundle (e + d)
  let st : A.obj.gradedSectionsGrading W.1 (d + e) :=
    ⟨s.1 * t.1, SetLike.mul_mem_graded s.2 t.2⟩
  have hrestrict : ∀ {e' : ℕ} (u : Γ(TauCeti.tensorPow lineBundle.obj e', p.left ⁻¹ᵁ W.1)),
      (TauCeti.tensorPow lineBundle.obj e').presheaf.map (homOfLE hle).op
          ((TauCeti.tensorPow lineBundle.obj e').presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op u) =
        (TauCeti.tensorPow lineBundle.obj e').presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus_le
            (sectionMap W (d + e) st))).op u := by
    intro e' u
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    have hcomp : (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
          (sectionMap W d s))).op ≫ (homOfLE hle).op =
        (homOfLE ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus_le
          (sectionMap W (d + e) st))).op :=
      Subsingleton.elim _ _
    have hmap : (TauCeti.tensorPow lineBundle.obj e').presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus_le
            (sectionMap W (d + e) st))).op =
        (TauCeti.tensorPow lineBundle.obj e').presheaf.map
          ((homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op ≫ (homOfLE hle).op) :=
      congrArg _ hcomp.symm
    rw [hmap]
  have hnat : ∀ {M N : X.Modules} (φ : M ⟶ N) (u : Γ(M, p.left ⁻¹ᵁ W.1)),
      N.presheaf.map (homOfLE ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus_le
        (sectionMap W (d + e) st))).op (φ.app (p.left ⁻¹ᵁ W.1) u) =
      φ.app ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
          (sectionMap W (d + e) st))
        (M.presheaf.map (homOfLE ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus_le
          (sectionMap W (d + e) st))).op u) := by
    intro M N φ u
    have h := congrArg (fun θ => θ.hom u)
      (φ.mapPresheaf.naturality
        (homOfLE ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus_le
          (sectionMap W (d + e) st))).op)
    simpa [Hom.app_apply] using h.symm
  have hsmul : ∀ (k : ℕ) (r : Γ(X, (TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
        (sectionMap W (d + e) st)))
      (u : Γ(TauCeti.tensorPow lineBundle.obj (k * e),
        (TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
          (sectionMap W (d + e) st)))
      (v : Γ(TauCeti.tensorPow lineBundle.obj (k * d),
        (TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
          (sectionMap W (d + e) st))),
      tmulRight (TauCeti.tensorPow lineBundle.obj (k * d)) u (r • v) =
        r • tmulRight (TauCeti.tensorPow lineBundle.obj (k * d)) u v := by
    intro k r u v
    simp only [tmulRight_apply, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      _root_.map_smul]
  have hEq : ((X.presheaf.map (homOfLE hle).op).hom).comp φring =
      φring'.comp (HomogeneousLocalization.awayMap (A.obj.gradedSectionsGrading W.1) t.2
        (show st.1 = s.1 * t.1 from rfl)) := by
    apply Stacks.ProjGlobalSectionsAppTop.away_ringHom_ext
      (A.obj.gradedSectionsGrading W.1) s.2
    intro k a0 ha0
    let a : A.obj.gradedSectionsGrading W.1 (k * d) := ⟨a0, ha0⟩
    let a2 : A.obj.gradedSectionsGrading W.1 (k * (d + e)) :=
      ⟨a0 * t.1 ^ k, by
        rw [show k * (d + e) = k * d + k * e from by ring]
        exact SetLike.mul_mem_graded ha0 (SetLike.pow_mem_graded k t.2)⟩
    have hsec_a : sectionMap W (k * (d + e)) a2 =
        ((TauCeti.tensorPowAddIso lineBundle.obj (k * d) (k * e)) ≪≫
          (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj)
            (show k * e + k * d = k * (d + e) from by ring)))).hom.app _
          (tmulRight (TauCeti.tensorPow lineBundle.obj (k * d))
            (sectionMap W (k * e) ⟨t.1 ^ k, SetLike.pow_mem_graded k t.2⟩)
            (sectionMap W (k * d) a)) := by
      calc sectionMap W (k * (d + e)) a2 =
            (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj)
                (show k * e + k * d = k * (d + e) from by ring))).hom.app _
              (sectionMap W (k * e + k * d)
                ⟨t.1 ^ k * a0, SetLike.mul_mem_graded (SetLike.pow_mem_graded k t.2) ha0⟩) :=
          (sectionMap_congr x y p lineBundle A sectionMap W
            (show k * e + k * d = k * (d + e) from by ring)
            ⟨t.1 ^ k * a0, SetLike.mul_mem_graded (SetLike.pow_mem_graded k t.2) ha0⟩ a2
            (mul_comm _ _)).symm
        _ = (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj)
                (show k * e + k * d = k * (d + e) from by ring))).hom.app _
              ((TauCeti.tensorPowAddIso lineBundle.obj (k * d) (k * e)).hom.app _
                (tmulRight (TauCeti.tensorPow lineBundle.obj (k * d))
                  (sectionMap W (k * e) ⟨t.1 ^ k, SetLike.pow_mem_graded k t.2⟩)
                  (sectionMap W (k * d) a))) :=
          congrArg _ (sectionMap_mul W (k * d) (k * e) a
            ⟨t.1 ^ k, SetLike.pow_mem_graded k t.2⟩)
        _ = ((TauCeti.tensorPowAddIso lineBundle.obj (k * d) (k * e)) ≪≫
              (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj)
                (show k * e + k * d = k * (d + e) from by ring)))).hom.app _
              (tmulRight (TauCeti.tensorPow lineBundle.obj (k * d))
                (sectionMap W (k * e) ⟨t.1 ^ k, SetLike.pow_mem_graded k t.2⟩)
                (sectionMap W (k * d) a)) := by
          simp only [Iso.trans_hom, Hom.comp_app, ConcreteCategory.comp_apply]
    have hsec_st : sectionMap W (k * (d + e))
          ⟨st.1 ^ k, SetLike.pow_mem_graded k st.2⟩ =
        ((TauCeti.tensorPowAddIso lineBundle.obj (k * d) (k * e)) ≪≫
          (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj)
            (show k * e + k * d = k * (d + e) from by ring)))).hom.app _
          (tmulRight (TauCeti.tensorPow lineBundle.obj (k * d))
            (sectionMap W (k * e) ⟨t.1 ^ k, SetLike.pow_mem_graded k t.2⟩)
            (sectionMap W (k * d) ⟨s.1 ^ k, SetLike.pow_mem_graded k s.2⟩)) := by
      calc sectionMap W (k * (d + e)) ⟨st.1 ^ k, SetLike.pow_mem_graded k st.2⟩ =
            (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj)
                (show k * e + k * d = k * (d + e) from by ring))).hom.app _
              (sectionMap W (k * e + k * d)
                ⟨t.1 ^ k * s.1 ^ k, SetLike.mul_mem_graded (SetLike.pow_mem_graded k t.2)
                  (SetLike.pow_mem_graded k s.2)⟩) :=
          (sectionMap_congr x y p lineBundle A sectionMap W
            (show k * e + k * d = k * (d + e) from by ring)
            ⟨t.1 ^ k * s.1 ^ k, SetLike.mul_mem_graded (SetLike.pow_mem_graded k t.2)
              (SetLike.pow_mem_graded k s.2)⟩
            ⟨st.1 ^ k, SetLike.pow_mem_graded k st.2⟩
            (by show t.1 ^ k * s.1 ^ k = (s.1 * t.1) ^ k; rw [mul_pow, mul_comm])).symm
        _ = (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj)
                (show k * e + k * d = k * (d + e) from by ring))).hom.app _
              ((TauCeti.tensorPowAddIso lineBundle.obj (k * d) (k * e)).hom.app _
                (tmulRight (TauCeti.tensorPow lineBundle.obj (k * d))
                  (sectionMap W (k * e) ⟨t.1 ^ k, SetLike.pow_mem_graded k t.2⟩)
                  (sectionMap W (k * d) ⟨s.1 ^ k, SetLike.pow_mem_graded k s.2⟩))) :=
          congrArg _ (sectionMap_mul W (k * d) (k * e)
            ⟨s.1 ^ k, SetLike.pow_mem_graded k s.2⟩
            ⟨t.1 ^ k, SetLike.pow_mem_graded k t.2⟩)
        _ = ((TauCeti.tensorPowAddIso lineBundle.obj (k * d) (k * e)) ≪≫
              (eqToIso (congrArg (TauCeti.tensorPow lineBundle.obj)
                (show k * e + k * d = k * (d + e) from by ring)))).hom.app _
              (tmulRight (TauCeti.tensorPow lineBundle.obj (k * d))
                (sectionMap W (k * e) ⟨t.1 ^ k, SetLike.pow_mem_graded k t.2⟩)
                (sectionMap W (k * d) ⟨s.1 ^ k, SetLike.pow_mem_graded k s.2⟩)) := by
          simp only [Iso.trans_hom, Hom.comp_app, ConcreteCategory.comp_apply]
    have E1 : (TauCeti.tensorPow lineBundle.obj (k * (d + e))).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus_le
            (sectionMap W (d + e) st))).op (sectionMap W (k * (d + e)) a2) =
        ((X.presheaf.map (homOfLE hle).op).hom
          (φring (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 k a0
            ha0))) •
          (TauCeti.tensorPow lineBundle.obj (k * (d + e))).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus_le
              (sectionMap W (d + e) st))).op
            (sectionMap W (k * (d + e)) ⟨st.1 ^ k, SetLike.pow_mem_graded k st.2⟩) := by
      have h1 := hφring k a
      rw [hsec_a, hsec_st, hnat, hnat]
      simp only [map_tmulRight, ← hrestrict]
      rw [h1, Scheme.Modules.map_smul, hsmul]
      simp only [Scheme.Modules.Hom.app_apply]
      exact _root_.map_smul _ _ _
    have E2 : (TauCeti.tensorPow lineBundle.obj (k * (d + e))).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus_le
            (sectionMap W (d + e) st))).op (sectionMap W (k * (d + e)) a2) =
        φring' (HomogeneousLocalization.awayMap (A.obj.gradedSectionsGrading W.1) t.2
            (show st.1 = s.1 * t.1 from rfl)
            (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 k a0 ha0)) •
          (TauCeti.tensorPow lineBundle.obj (k * (d + e))).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus_le
              (sectionMap W (d + e) st))).op
            (sectionMap W (k * (d + e)) ⟨st.1 ^ k, SetLike.pow_mem_graded k st.2⟩) := by
      have hmk : HomogeneousLocalization.awayMap (A.obj.gradedSectionsGrading W.1) t.2
            (show st.1 = s.1 * t.1 from rfl)
            (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 k a0 ha0) =
          HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1)
            (SetLike.mul_mem_graded s.2 t.2) k a2.1 a2.2 :=
        HomogeneousLocalization.awayMap_mk (𝒜 := A.obj.gradedSectionsGrading W.1)
          (hg := t.2) (hx := show st.1 = s.1 * t.1 from rfl) k s.2 a0 ha0
      rw [hmk]
      exact hφring' k a2
    exact (existsUnique_smul_res_sectionMap_pow x y p lineBundle A sectionMap sectionMap_one
      sectionMap_mul W (d + e) st k a2).unique E1 E2
  intro z
  exact DFunLike.congr_fun hEq z

end HodgeAtoms
