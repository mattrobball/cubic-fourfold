module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.isProjChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartMap_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_refinement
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

/-- Agreement of a family of chart morphisms on overlaps: given, for every index
`i = (W, d, hd, s)` with `s` homogeneous of positive degree `d` over `W`, a chart morphism
`F i` for `s`, any two agree on the intersection of their nonvanishing loci as maps to
the relative Proj. Proved by common refinement: near any point of the intersection,
restrict both sections to a common basic affine open `W''` of the base and multiply. -/
theorem chartFamily_agree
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
    (F : ∀ (i : Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d),
        A.obj.gradedSectionsGrading W.1 d),
      ((TauCeti.tensorPow lineBundle.obj i.2.1).nonvanishingLocus
        (sectionMap i.1 i.2.1 i.2.2.2)).toScheme ⟶ A.obj.relativeProj)
    (hF : ∀ (i : Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d),
        A.obj.gradedSectionsGrading W.1 d),
      IsProjChart p.left lineBundle A sectionMap i.1 i.2.1 i.2.2.1 i.2.2.2 (F i))
    (i k : Σ' (W : Y.affineOpens) (d : ℕ) (_ : 0 < d),
        A.obj.gradedSectionsGrading W.1 d) :
    X.homOfLE (inf_le_left :
        (TauCeti.tensorPow lineBundle.obj i.2.1).nonvanishingLocus
            (sectionMap i.1 i.2.1 i.2.2.2) ⊓
          (TauCeti.tensorPow lineBundle.obj k.2.1).nonvanishingLocus
            (sectionMap k.1 k.2.1 k.2.2.2) ≤
        (TauCeti.tensorPow lineBundle.obj i.2.1).nonvanishingLocus
          (sectionMap i.1 i.2.1 i.2.2.2)) ≫ F i =
      X.homOfLE (inf_le_right :
        (TauCeti.tensorPow lineBundle.obj i.2.1).nonvanishingLocus
            (sectionMap i.1 i.2.1 i.2.2.2) ⊓
          (TauCeti.tensorPow lineBundle.obj k.2.1).nonvanishingLocus
            (sectionMap k.1 k.2.1 k.2.2.2) ≤
        (TauCeti.tensorPow lineBundle.obj k.2.1).nonvanishingLocus
          (sectionMap k.1 k.2.1 k.2.2.2)) ≫ F k := by
  classical
  have homOfLE_comp_eq : ∀ {U' U Uu : X.Opens} (h1 : U' ≤ U) (h2 : U ≤ Uu)
      (h3 : U' ≤ Uu), X.homOfLE h1 ≫ X.homOfLE h2 = X.homOfLE h3 := by
    intro U' U Uu h1 h2 h3
    apply (cancel_mono Uu.ι).mp
    simp only [Category.assoc, Scheme.homOfLE_ι]
  apply homOfLE_comp_eq_of_refinement
    (fun i => (TauCeti.tensorPow lineBundle.obj i.2.1).nonvanishingLocus
      (sectionMap i.1 i.2.1 i.2.2.2)) F _ i k
  intro i k z hz
  obtain ⟨W, d, hd, s⟩ := i
  obtain ⟨W', e, he, t⟩ := k
  obtain ⟨hz_s, hz_t⟩ := hz
  have hzW : z ∈ p.left ⁻¹ᵁ W.1 :=
    (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus_le _ hz_s
  have hzW' : z ∈ p.left ⁻¹ᵁ W'.1 :=
    (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus_le _ hz_t
  obtain ⟨W'', gW, gW', hyW'', hW''W, hW''W', hfW, hfW'⟩ :=
    exists_common_basicOpen ⟨hzW, hzW'⟩
  -- The restricted sections over `W''` and their product.
  let s'' : A.obj.gradedSectionsGrading W''.1 d :=
    ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE hW''W) s.1,
      (A.obj.restrictGradedSectionsGradedHom (homOfLE hW''W)).map_mem s.2⟩
  let t'' : A.obj.gradedSectionsGrading W''.1 e :=
    ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE hW''W') t.1,
      (A.obj.restrictGradedSectionsGradedHom (homOfLE hW''W')).map_mem t.2⟩
  let st'' : A.obj.gradedSectionsGrading W''.1 (d + e) :=
    ⟨s''.1 * t''.1, SetLike.mul_mem_graded s''.2 t''.2⟩
  have hNLs'' : (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
        (sectionMap W'' d s'') =
      p.left ⁻¹ᵁ W''.1 ⊓
        (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) := by
    rw [sectionMap_res hW''W d s]
    exact nonvanishingLocus_map _ _
  have hNLt'' : (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus
        (sectionMap W'' e t'') =
      p.left ⁻¹ᵁ W''.1 ⊓
        (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) := by
    rw [sectionMap_res hW''W' e t]
    exact nonvanishingLocus_map _ _
  have hle_s'' : (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
        (sectionMap W'' d s'') ≤
      (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) :=
    hNLs''.le.trans inf_le_right
  have hle_t'' : (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus
        (sectionMap W'' e t'') ≤
      (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W' e t) :=
    hNLt''.le.trans inf_le_right
  have hNLst : (TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
        (sectionMap W'' (d + e) st'') =
      (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W'' d s'') ⊓
        (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W'' e t'') :=
    nonvanishingLocus_sectionMap_mul x y p lineBundle A sectionMap sectionMap_mul W'' d e
      s'' t''
  have hz_s'' : z ∈ (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus
      (sectionMap W'' d s'') := by
    rw [hNLs'']
    exact ⟨hyW'', hz_s⟩
  have hz_t'' : z ∈ (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus
      (sectionMap W'' e t'') := by
    rw [hNLt'']
    exact ⟨hyW'', hz_t⟩
  have hz_st'' : z ∈ (TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
      (sectionMap W'' (d + e) st'') := by
    rw [hNLst]
    exact ⟨hz_s'', hz_t''⟩
  have hle_st_s'' : (TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
        (sectionMap W'' (d + e) st'') ≤
      (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W'' d s'') := by
    rw [hNLst]; exact inf_le_left
  have hle_st_t'' : (TauCeti.tensorPow lineBundle.obj (d + e)).nonvanishingLocus
        (sectionMap W'' (d + e) st'') ≤
      (TauCeti.tensorPow lineBundle.obj e).nonvanishingLocus (sectionMap W'' e t'') := by
    rw [hNLst]; exact inf_le_right
  refine ⟨⟨W'', d + e, hd.trans_le (Nat.le_add_right d e), st''⟩, hz_st'',
    ⟨hle_st_s''.trans hle_s'', ?_⟩, ⟨hle_st_t''.trans hle_t'', ?_⟩⟩
  · calc X.homOfLE (hle_st_s''.trans hle_s'') ≫ F ⟨W, d, hd, s⟩
        = X.homOfLE hle_st_s'' ≫ (X.homOfLE hle_s'' ≫ F ⟨W, d, hd, s⟩) := by
          rw [← homOfLE_comp_eq hle_st_s'' hle_s'' (hle_st_s''.trans hle_s''),
            Category.assoc]
      _ = X.homOfLE hle_st_s'' ≫ F ⟨W'', d, hd, s''⟩ :=
          congrArg _ (IsProjChart.res x y p isProper_p lineBundle A sectionMap
            sectionMap_injective sectionMap_res sectionMap_one sectionMap_mul
            W'' W hW''W gW hfW d hd s _ _ (hF ⟨W, d, hd, s⟩) (hF ⟨W'', d, hd, s''⟩)
            hle_s'')
      _ = F ⟨W'', d + e, hd.trans_le (Nat.le_add_right d e), st''⟩ :=
          IsProjChart.mul_left x y p lineBundle A sectionMap sectionMap_one sectionMap_mul
            W'' d e hd he s'' t'' _ _ (hF ⟨W'', d, hd, s''⟩)
            (hF ⟨W'', d + e, hd.trans_le (Nat.le_add_right d e), st''⟩) hle_st_s''
  · calc X.homOfLE (hle_st_t''.trans hle_t'') ≫ F ⟨W', e, he, t⟩
        = X.homOfLE hle_st_t'' ≫ (X.homOfLE hle_t'' ≫ F ⟨W', e, he, t⟩) := by
          rw [← homOfLE_comp_eq hle_st_t'' hle_t'' (hle_st_t''.trans hle_t''),
            Category.assoc]
      _ = X.homOfLE hle_st_t'' ≫ F ⟨W'', e, he, t''⟩ :=
          congrArg _ (IsProjChart.res x y p isProper_p lineBundle A sectionMap
            sectionMap_injective sectionMap_res sectionMap_one sectionMap_mul
            W'' W' hW''W' gW' hfW' e he t _ _ (hF ⟨W', e, he, t⟩) (hF ⟨W'', e, he, t''⟩)
            hle_t'')
      _ = F ⟨W'', d + e, hd.trans_le (Nat.le_add_right d e), st''⟩ :=
          IsProjChart.mul_right x y p lineBundle A sectionMap sectionMap_one sectionMap_mul
            W'' d e hd he s'' t'' _ _ (hF ⟨W'', e, he, t''⟩)
            (hF ⟨W'', d + e, hd.trans_le (Nat.le_add_right d e), st''⟩) hle_st_t''

end HodgeAtoms
