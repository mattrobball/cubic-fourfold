module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartRingHom
import StacksFrontier.AlgebraicGeometry.ProjGlobalSectionsAppTop.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- Naturality of the chart ring homomorphism in the affine open of the base: restricting
the chart ring homomorphism for `s` over `W` to the smaller affine open `W'` agrees with
the chart ring homomorphism for the restricted section `s'`, precomposed with the
localization map induced by restriction of graded sections. -/
theorem chartRingHom_res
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
    (W' W : Y.affineOpens) (h : W' ≤ W) (d : ℕ) (hd : 0 < d)
    (s : A.obj.gradedSectionsGrading W.1 d)
    (φring : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1 →+*
      Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)))
    (hφring : ∀ (n : ℕ) (t : A.obj.gradedSectionsGrading W.1 (n * d)),
      (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op (sectionMap W (n * d) t) =
        φring (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 n t.1
            t.2) •
          (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op
            (sectionMap W (n * d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩))
    (φring' : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W'.1)
        ((A.obj.restrictGradedSectionsGradedHom (homOfLE h)) s.1) →+*
      Γ(X, (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
        (sectionMap W' d ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
          (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩)))
    (hφring' : ∀ (n : ℕ)
      (t : A.obj.gradedSectionsGrading W'.1 (n * d)),
      (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W' d ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
              (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩))).op
          (sectionMap W' (n * d) t) =
        φring' (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W'.1)
            ((A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2) n t.1 t.2) •
          (TauCeti.tensorPow lineBundle.obj (n * d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W' d ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
                (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩))).op
            (sectionMap W' (n * d)
              ⟨(A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1) ^ n,
                SetLike.pow_mem_graded n
                  ((A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2)⟩)) :
    ∀ z : HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1,
      (X.presheaf.map (homOfLE (show (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
            (sectionMap W' d ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
              (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩) ≤
          (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) from by
        haveI := isInvertible_lineBundleTensorPow lineBundle d
        rw [sectionMap_res h d s]
        exact (nonvanishingLocus_map _ _).le.trans inf_le_right)).op).hom (φring z) =
        φring' (HomogeneousLocalization.Away.map
          (A.obj.restrictGradedSectionsGradedHom (homOfLE h)) s.1 z) := by
  classical
  haveI := isInvertible_lineBundleTensorPow lineBundle d
  let g := A.obj.restrictGradedSectionsGradedHom (homOfLE h)
  let s' : A.obj.gradedSectionsGrading W'.1 d := ⟨g s.1, g.map_mem s.2⟩
  have hsec : sectionMap W' d s' =
      (TauCeti.tensorPow lineBundle.obj d).presheaf.map
        (homOfLE (Set.preimage_mono h)).op (sectionMap W d s) :=
    sectionMap_res h d s
  have hle : (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W' d s') ≤
      (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) := by
    rw [hsec]
    exact (nonvanishingLocus_map _ _).le.trans inf_le_right
  have hrestrict : ∀ {e : ℕ} (u : Γ(TauCeti.tensorPow lineBundle.obj e, p.left ⁻¹ᵁ W.1))
      (u' : Γ(TauCeti.tensorPow lineBundle.obj e, p.left ⁻¹ᵁ W'.1)),
      u' = (TauCeti.tensorPow lineBundle.obj e).presheaf.map
          (homOfLE (Set.preimage_mono h)).op u →
      (TauCeti.tensorPow lineBundle.obj e).presheaf.map (homOfLE hle).op
          ((TauCeti.tensorPow lineBundle.obj e).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op u) =
        (TauCeti.tensorPow lineBundle.obj e).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W' d s'))).op u' := by
    intro e u u' hu'
    rw [hu']
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    have hcomp : (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
          (sectionMap W d s))).op ≫ (homOfLE hle).op =
        (homOfLE (Set.preimage_mono h)).op ≫
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W' d s'))).op :=
      Subsingleton.elim _ _
    have hmap : (TauCeti.tensorPow lineBundle.obj e).presheaf.map
          (homOfLE (Set.preimage_mono h)).op ≫
        (TauCeti.tensorPow lineBundle.obj e).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W' d s'))).op =
        (TauCeti.tensorPow lineBundle.obj e).presheaf.map
          ((homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op ≫ (homOfLE hle).op) :=
      (Functor.map_comp _ _ _).symm.trans (congrArg _ hcomp.symm)
    rw [hmap]
  have hEq : ((X.presheaf.map (homOfLE hle).op).hom).comp φring =
      φring'.comp (HomogeneousLocalization.Away.map g s.1) := by
    apply Stacks.ProjGlobalSectionsAppTop.away_ringHom_ext
      (A.obj.gradedSectionsGrading W.1) s.2
    intro k a0 ha0
    let t : A.obj.gradedSectionsGrading W.1 (k * d) := ⟨a0, ha0⟩
    let t' : A.obj.gradedSectionsGrading W'.1 (k * d) := ⟨g a0, g.map_mem ha0⟩
    have hpow : (⟨g (s.1 ^ k), g.map_mem (SetLike.pow_mem_graded k s.2)⟩ :
        A.obj.gradedSectionsGrading W'.1 (k * d)) =
        ⟨s'.1 ^ k, SetLike.pow_mem_graded k s'.2⟩ :=
      Subtype.ext (map_pow g s.1 k)
    have E1 : (TauCeti.tensorPow lineBundle.obj (k * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W' d s'))).op (sectionMap W' (k * d) t') =
        ((X.presheaf.map (homOfLE hle).op).hom
          (φring (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 k a0
            ha0))) •
          (TauCeti.tensorPow lineBundle.obj (k * d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W' d s'))).op
            (sectionMap W' (k * d) ⟨s'.1 ^ k, SetLike.pow_mem_graded k s'.2⟩) := by
      have h1 := hφring k t
      have h2 := congrArg (fun u => (TauCeti.tensorPow lineBundle.obj (k * d)).presheaf.map
        (homOfLE hle).op u) h1
      rw [Scheme.Modules.map_smul] at h2
      have h3 := hrestrict (sectionMap W (k * d) t) (sectionMap W' (k * d) t')
        (sectionMap_res h (k * d) t)
      have h4 := hrestrict (sectionMap W (k * d) ⟨s.1 ^ k, SetLike.pow_mem_graded k s.2⟩)
        (sectionMap W' (k * d) ⟨s'.1 ^ k, SetLike.pow_mem_graded k s'.2⟩)
        (by rw [← hpow]; exact sectionMap_res h (k * d) ⟨s.1 ^ k, SetLike.pow_mem_graded k s.2⟩)
      rw [h3, h4] at h2
      exact h2
    have E2 : (TauCeti.tensorPow lineBundle.obj (k * d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
            (sectionMap W' d s'))).op (sectionMap W' (k * d) t') =
        φring' (HomogeneousLocalization.Away.map g s.1
          (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 k a0 ha0)) •
          (TauCeti.tensorPow lineBundle.obj (k * d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le
              (sectionMap W' d s'))).op
            (sectionMap W' (k * d) ⟨s'.1 ^ k, SetLike.pow_mem_graded k s'.2⟩) := by
      have hmk : HomogeneousLocalization.Away.map g s.1
            (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 k a0 ha0) =
          HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W'.1)
            (g.map_mem s.2) k t'.1 t'.2 :=
        HomogeneousLocalization.Away.map_mk g s.1 s.2 k a0 ha0
      rw [hmk]
      exact hφring' k t'
    exact (existsUnique_smul_res_sectionMap_pow x y p lineBundle A sectionMap sectionMap_one
      sectionMap_mul W' d s' k t').unique E1 E2
  intro z
  exact DFunLike.congr_fun hEq z

end HodgeAtoms
