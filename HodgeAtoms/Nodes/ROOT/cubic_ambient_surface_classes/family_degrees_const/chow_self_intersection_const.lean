module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_family_specialization
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.EquidimensionalCorrespondence
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineLineOpenRestriction
import StacksFrontier.AlgebraicGeometry.Chow.FibreCycles.IntegralFamilyCycle
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Chow
open Stacks.WeilCohomology

namespace HodgeAtoms

/-- Abstract base-change comparison: if a smooth projective fourfold `X` over `ℂ` sits as the
pullback of a smooth proper relative fourfold `pV : UV ⟶ V` along a section `tV : Spec ℂ ⟶ V`,
and a closed surface `j : Wt ↪ X` has `Wt ×_ℂ Wt` mapping compatibly into `ii : WW ⟶ UV ×_V UV`,
then the Chow self-intersection degree `deg([Wt] · [Wt])` in `X` equals the zero-cycle degree of
`Δ_{pV}^! [Wt ×_ℂ Wt]` via the test morphism `hWW_to_WW ≫ ii`. -/
theorem fiber_selfIntersection_eq_zeroDegree_diagonalCap
    (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [Smooth X.obj.hom] [IsProper X.obj.hom]
    (hX4 : Stacks.AlgebraicGeometry.RelativeDimension X.obj.hom 4)
    {Wt : Scheme.{0}} (j : Wt ⟶ X.obj.left) [IsClosedImmersion j]
    (sWt : Wt ⟶ (fieldChowSituation ℂ).S) (hj1 : j ≫ X.obj.hom = sWt)
    (hWt2' : Stacks.AlgebraicGeometry.RelativeDimension (j ≫ X.obj.hom) 2)
    {V : Scheme.{0}} (sV : V ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType sV]
    (tV : (fieldChowSituation ℂ).S ⟶ V) [LocallyOfFiniteType tV]
    (htVC : tV ≫ sV = 𝟙 (fieldChowSituation ℂ).S)
    {UV : Scheme.{0}} (pV : UV ⟶ V) [Smooth pV] [IsProper pV]
    (hpV4 : Stacks.AlgebraicGeometry.RelativeDimension pV 4)
    (gXV : X.obj.left ⟶ UV) (hsq_XV : IsPullback gXV X.obj.hom pV tV)
    {WW : Scheme.{0}} (ii : WW ⟶ Limits.pullback pV pV) [IsProper ii]
    (hWW_to_WW : Limits.pullback sWt sWt ⟶ WW) [LocallyOfFiniteType hWW_to_WW]
    [IsProper (pullback.fst (pullback.diagonal pV) (hWW_to_WW ≫ ii) ≫
      (pullback.diagonal pV ≫ (pullback.fst pV pV ≫ (pV ≫ sV))))]
    (hcomm :
      pullback.lift (pullback.fst sWt sWt ≫ j) (pullback.snd sWt sWt ≫ j)
        (by rw [Category.assoc, Category.assoc, hj1]; exact pullback.condition) ≫
      pullback.lift (pullback.fst X.obj.hom X.obj.hom ≫ gXV)
        (pullback.snd X.obj.hom X.obj.hom ≫ gXV)
        (by
          rw [Category.assoc, Category.assoc, hsq_XV.w, ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ tV) (pullback.condition (f := X.obj.hom))) =
      hWW_to_WW ≫ ii) :
    codimensionDegree X 4
      (codimensionChowGroupCongr X.obj.hom (by norm_num : (2 : ℤ) + 2 = 4)
        (codimensionIntersectionProduct ℂ X.obj.hom 2 2
          (closedSubschemeClass X.obj.hom j 2)
          (closedSubschemeClass X.obj.hom j 2))) =
    zeroDegree ℂ
      (pullback.fst (pullback.diagonal pV) (hWW_to_WW ≫ ii) ≫
        (pullback.diagonal pV ≫ (pullback.fst pV pV ≫ (pV ≫ sV)))) (sub_self ((4 : ℕ) : ℤ))
      ((diagonalGysinClass (fieldChowSituation ℂ) (pV ≫ sV) pV hpV4).cap (hWW_to_WW ≫ ii)
        ((4 : ℕ) : ℤ)
        (fundamentalChowClass (fieldChowSituation ℂ)
          ((hWW_to_WW ≫ ii) ≫ (pullback.fst pV pV ≫ (pV ≫ sV))) ((4 : ℕ) : ℤ))) := by
  let C := fieldChowSituation ℂ
  let sUV : UV ⟶ C.S := pV ≫ sV
  let Dp := diagonalGysinClass C sUV pV hpV4
  let fX : Limits.pullback X.obj.hom X.obj.hom ⟶ Limits.pullback pV pV :=
    pullback.lift (pullback.fst X.obj.hom X.obj.hom ≫ gXV)
      (pullback.snd X.obj.hom X.obj.hom ≫ gXV)
      (by
        rw [Category.assoc, Category.assoc, hsq_XV.w, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ tV) (pullback.condition (f := X.obj.hom)))
  let jj_b : Limits.pullback sWt sWt ⟶ Limits.pullback X.obj.hom X.obj.hom :=
    pullback.lift (pullback.fst sWt sWt ≫ j) (pullback.snd sWt sWt ≫ j)
      (by rw [Category.assoc, Category.assoc, hj1]; exact pullback.condition)
  have hjj_eq : jj_b =
      (pullback.congrHom hj1.symm hj1.symm).hom ≫ exteriorToSelfProduct C X.obj.hom j j := by
    apply pullback.hom_ext
    · simp only [jj_b, exteriorToSelfProduct, exteriorToSelfProductMap, pullback.lift_fst,
        Category.assoc]
      rw [← Category.assoc (pullback.congrHom hj1.symm hj1.symm).hom, pullback.congrHom_hom]
      dsimp only [pullback.map]
      rw [pullback.lift_fst, Category.comp_id]
    · simp only [jj_b, exteriorToSelfProduct, exteriorToSelfProductMap, pullback.lift_snd,
        Category.assoc]
      rw [← Category.assoc (pullback.congrHom hj1.symm hj1.symm).hom, pullback.congrHom_hom]
      dsimp only [pullback.map]
      rw [pullback.lift_snd, Category.comp_id]
  have : LocallyOfFiniteType gXV :=
    MorphismProperty.of_isPullback hsq_XV.flip (P := @LocallyOfFiniteType) inferInstance
  have : LocallyOfFiniteType fX := by
    have : LocallyOfFiniteType (fX ≫ pullback.fst pV pV) := by
      simp only [fX, pullback.lift_fst]; infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp fX (pullback.fst pV pV)
  have : IsClosedImmersion (exteriorToSelfProduct C X.obj.hom j j) :=
    isClosedImmersion_exteriorToSelfProduct X.obj.hom j
  have : LocallyOfFiniteType jj_b := by
    rw [hjj_eq]; infer_instance
  have hgXV_sUV : gXV ≫ sUV = X.obj.hom := by
    change gXV ≫ (pV ≫ sV) = X.obj.hom
    rw [← Category.assoc, hsq_XV.w, Category.assoc, htVC, Category.comp_id]
  have : IsProper (pullback.fst (pullback.diagonal X.obj.hom) jj_b ≫
      (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ (gXV ≫ sUV)))) := by
    rw [hjj_eq, hgXV_sUV]; infer_instance
  have : IsProper (pullback.fst (pullback.diagonal pV) (jj_b ≫ fX) ≫
      (pullback.diagonal pV ≫ (pullback.fst pV pV ≫ sUV))) := by
    rw [hcomm]; infer_instance
  have htr_jj : ∀ (g₁ g₂ : Limits.pullback sWt sWt ⟶ Limits.pullback pV pV)
      [LocallyOfFiniteType g₁] [LocallyOfFiniteType g₂]
      [IsProper (pullback.fst (pullback.diagonal pV) g₁ ≫
        (pullback.diagonal pV ≫ (pullback.fst pV pV ≫ sUV)))]
      [IsProper (pullback.fst (pullback.diagonal pV) g₂ ≫
        (pullback.diagonal pV ≫ (pullback.fst pV pV ≫ sUV)))]
      (hg : g₁ = g₂),
      zeroDegree ℂ
        (pullback.fst (pullback.diagonal pV) g₁ ≫
          (pullback.diagonal pV ≫ (pullback.fst pV pV ≫ sUV))) (sub_self ((4 : ℕ) : ℤ))
        (Dp.cap g₁ ((4 : ℕ) : ℤ)
          (fundamentalChowClass C (g₁ ≫ (pullback.fst pV pV ≫ sUV)) ((4 : ℕ) : ℤ))) =
      zeroDegree ℂ
        (pullback.fst (pullback.diagonal pV) g₂ ≫
          (pullback.diagonal pV ≫ (pullback.fst pV pV ≫ sUV))) (sub_self ((4 : ℕ) : ℤ))
        (Dp.cap g₂ ((4 : ℕ) : ℤ)
          (fundamentalChowClass C (g₂ ≫ (pullback.fst pV pV ≫ sUV)) ((4 : ℕ) : ℤ))) := by
    rintro _ _ _ _ _ _ rfl; rfl
  have hbase_change := zeroDegree_diagonalCap_of_isPullback sUV gXV X.obj.hom pV tV hsq_XV
    hpV4 hX4 jj_b ((4 : ℕ) : ℤ) (sub_self ((4 : ℕ) : ℤ)) fX rfl
  have hcodim := codimensionDegree_closedSubschemeClass_mul_self_eq_zeroDegree_diagonalCap
    X j (d := 4) (e := 2) rfl hX4 hWt2'
  change codimensionDegree X 4
      (codimensionChowGroupCongr X.obj.hom
        (by norm_num : ((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ) = ((4 : ℕ) : ℤ))
        (codimensionIntersectionProduct ℂ X.obj.hom ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ)
          (closedSubschemeClass X.obj.hom j ((2 : ℕ) : ℤ))
          (closedSubschemeClass X.obj.hom j ((2 : ℕ) : ℤ)))) = _
  rw [hcodim, ← htr_jj _ _ hcomm, ← hbase_change]
  have : IsProper (pullback.fst (pullback.diagonal X.obj.hom) jj_b ≫
      (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom))) := by
    rw [hjj_eq]; infer_instance
  have htr_s : ∀ (s₁ s₂ : X.obj.left ⟶ C.S)
      [LocallyOfFiniteType s₁] [LocallyOfFiniteType s₂]
      [IsProper (pullback.fst (pullback.diagonal X.obj.hom) jj_b ≫
        (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ s₁)))]
      [IsProper (pullback.fst (pullback.diagonal X.obj.hom) jj_b ≫
        (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ s₂)))]
      (hs : s₁ = s₂),
      zeroDegree ℂ
        (pullback.fst (pullback.diagonal X.obj.hom) jj_b ≫
          (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ s₁)))
        (sub_self ((4 : ℕ) : ℤ))
        ((diagonalGysinClass C s₁ X.obj.hom hX4).cap jj_b ((4 : ℕ) : ℤ)
          (fundamentalChowClass C
            (jj_b ≫ (pullback.fst X.obj.hom X.obj.hom ≫ s₁)) ((4 : ℕ) : ℤ))) =
      zeroDegree ℂ
        (pullback.fst (pullback.diagonal X.obj.hom) jj_b ≫
          (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ s₂)))
        (sub_self ((4 : ℕ) : ℤ))
        ((diagonalGysinClass C s₂ X.obj.hom hX4).cap jj_b ((4 : ℕ) : ℤ)
          (fundamentalChowClass C
            (jj_b ≫ (pullback.fst X.obj.hom X.obj.hom ≫ s₂)) ((4 : ℕ) : ℤ))) := by
    rintro _ _ _ _ _ _ rfl; rfl
  rw [htr_s _ _ hgXV_sUV]
  have : IsProper (pullback.fst (pullback.diagonal X.obj.hom)
      ((pullback.congrHom hj1.symm hj1.symm).hom ≫ exteriorToSelfProduct C X.obj.hom j j) ≫
      (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom))) := by
    rw [← hjj_eq]; infer_instance
  have htr_jjb : ∀ (g₁ g₂ : Limits.pullback sWt sWt ⟶ Limits.pullback X.obj.hom X.obj.hom)
      [LocallyOfFiniteType g₁] [LocallyOfFiniteType g₂]
      [IsProper (pullback.fst (pullback.diagonal X.obj.hom) g₁ ≫
        (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom)))]
      [IsProper (pullback.fst (pullback.diagonal X.obj.hom) g₂ ≫
        (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom)))]
      (hg : g₁ = g₂),
      zeroDegree ℂ
        (pullback.fst (pullback.diagonal X.obj.hom) g₁ ≫
          (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom)))
        (sub_self ((4 : ℕ) : ℤ))
        ((diagonalGysinClass C X.obj.hom X.obj.hom hX4).cap g₁ ((4 : ℕ) : ℤ)
          (fundamentalChowClass C
            (g₁ ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom)) ((4 : ℕ) : ℤ))) =
      zeroDegree ℂ
        (pullback.fst (pullback.diagonal X.obj.hom) g₂ ≫
          (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom)))
        (by norm_num : ((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ) - ((4 : ℕ) : ℤ) = 0)
        ((diagonalGysinClass C X.obj.hom X.obj.hom hX4).cap g₂ (((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ))
          (fundamentalChowClass C
            (g₂ ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom)) (((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ)))) := by
    rintro _ _ _ _ _ _ rfl
    refine zeroDegree_heq rfl _ _ ?_
    exact BivariantClass.cap_heq_of_heq_degree _ _ (by norm_num)
      (fundamentalChowClass_heq_base rfl (by norm_num))
  rw [htr_jjb _ _ hjj_eq]
  have hpush_congr :
      properChowPushforward C
        (((pullback.congrHom hj1.symm hj1.symm).hom ≫ exteriorToSelfProduct C X.obj.hom j j) ≫
          (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom))
        (exteriorToSelfProduct C X.obj.hom j j ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom))
        (pullback.congrHom hj1.symm hj1.symm).hom (by simp [Category.assoc])
        (((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ))
        (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
        (fundamentalChowClass C
          (((pullback.congrHom hj1.symm hj1.symm).hom ≫ exteriorToSelfProduct C X.obj.hom j j) ≫
            (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom)) (((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ))) =
      chowGroupCongr C
        (exteriorToSelfProduct_comp_selfProductStructure C X.obj.hom j j).symm
        (((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ))
        (fundamentalChowClass C
          (pullback.fst (j ≫ X.obj.hom) (j ≫ X.obj.hom) ≫ (j ≫ X.obj.hom))
          (((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ))) := by
    rw [properChowPushforward_fundamentalChowClass_of_isIso
      (((pullback.congrHom hj1.symm hj1.symm).hom ≫ exteriorToSelfProduct C X.obj.hom j j) ≫
        (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom))
      (exteriorToSelfProduct C X.obj.hom j j ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom))
      (pullback.congrHom hj1.symm hj1.symm) (by simp [Category.assoc])
      (((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ))]
    exact eq_of_heq ((fundamentalChowClass_heq_base
      (exteriorToSelfProduct_comp_selfProductStructure C X.obj.hom j j) rfl).trans
      (chowGroupCongr_heq C
        (exteriorToSelfProduct_comp_selfProductStructure C X.obj.hom j j).symm
        (((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ))
        (fundamentalChowClass C
          (pullback.fst (j ≫ X.obj.hom) (j ≫ X.obj.hom) ≫ (j ≫ X.obj.hom))
          (((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ)))).symm)
  rw [← hpush_congr]
  exact zeroDegree_cap_properPushforward
    (pullback.diagonal X.obj.hom ≫ (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom))
    (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom)
    (pullback.diagonal X.obj.hom) rfl 4
    (diagonalGysinClass C X.obj.hom X.obj.hom hX4)
    (exteriorToSelfProduct C X.obj.hom j j)
    (pullback.congrHom hj1.symm hj1.symm).hom (((2 : ℕ) : ℤ) + ((2 : ℕ) : ℤ)) (by norm_num) _

/-- For a `CubicSurfaceFamily` `F` and a nonempty affine open `V ⊆ F.T`, there exists an integer
`c` such that every fiber `(b, t, j)` over a complex point `t` factoring through `V` has Chow
self-intersection degree `deg([W_t] · [W_t]) = c`. -/
theorem cubicFamily_selfIntersection_eq_const_on_affineOpen (F : CubicSurfaceFamily)
    (b₀ : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (t₀ : Spec (CommRingCat.of ℂ) ⟶ F.T) (ht₀ : t₀ ≫ F.toB = b₀.left)
    (V : F.T.Opens) [IsAffine V.toScheme] (x₀ : V) :
    ∃ c : ℤ, ∀
      (b : ComplexPoint (Over.mk
        («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
      (t : Spec (CommRingCat.of ℂ) ⟶ F.T) (_ht : t ≫ F.toB = b.left)
      (tV : Spec (CommRingCat.of ℂ) ⟶ V.toScheme) (_htV : tV ≫ V.ι = t)
      (j : pullback (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ⟶
        (cubicFiberX b).left)
      [IsClosedImmersion j]
      (_hj1 : j ≫ (cubicFiberX b).hom =
        pullback.snd (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t)
      (_hj2 : j ≫ pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left =
        pullback.fst (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ≫ F.i ≫
          pullback.snd F.toB «def.parameter_space_of_cubics».2.2.2),
      have : AlgebraicGeometry.IsProjective (cubicFiberX b).hom := (cubicFiberGeometry b).2.2.2.2.1
      have : Smooth (cubicFiberX b).hom := (cubicFiberGeometry b).2.2.2.2.2.2.1
      codimensionDegree
        (⟨cubicFiberX b, ⟨(cubicFiberGeometry b).2.2.2.2.2.2.1,
          stacksIsProjective_of_isProjective (cubicFiberX b).hom⟩⟩ :
            (SmoothProjectiveScheme ℂ).FullSubcategory) 4
        (codimensionChowGroupCongr (cubicFiberX b).hom (by norm_num : (2 : ℤ) + 2 = 4)
          (codimensionIntersectionProduct ℂ (cubicFiberX b).hom 2 2
            (closedSubschemeClass (cubicFiberX b).hom j 2)
            (closedSubschemeClass (cubicFiberX b).hom j 2))) = c := by
  let C := fieldChowSituation ℂ
  let π := «def.parameter_space_of_cubics».2.2.2
  have : IsProper π :=
    MorphismProperty.of_isPullback cubicParameterFamily_isPullback
      «def.parameter_space_of_cubics.smooth_fiber_locus.proper».2.2.2.1
  have : LocallyOfFinitePresentation π :=
    MorphismProperty.of_isPullback cubicParameterFamily_isPullback
      «def.parameter_space_of_cubics.smooth_fiber_locus.proper».2.2.2.2
  have : Smooth π := cubicParameterFamily_smooth
  have : IsClosedImmersion F.i := F.isClosedImmersion_i
  have : AlgebraicGeometry.IsIntegral F.T := F.isIntegral_T
  have : AlgebraicGeometry.IsIntegral V.toScheme := Stacks.Chow.isIntegral_opens_of_mem V x₀
  let sT : F.T ⟶ C.S :=
    F.toB ≫ «def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom
  have : Smooth sT := F.smooth_T
  let sV : V.toScheme ⟶ C.S := V.ι ≫ sT
  have : Smooth sV := inferInstance
  have : IsAffineHom sV := AlgebraicGeometry.isAffineHom_of_isAffine sV
  have : IsSeparated sV := inferInstance
  let U : Scheme.{0} := Limits.pullback F.toB π
  let p : U ⟶ F.T := pullback.fst F.toB π
  have : Smooth p := inferInstance
  have : IsProper p := inferInstance
  let a : F.W ⟶ F.T := F.i ≫ p
  have : IsProper a := inferInstance
  have : Flat a := F.flat
  obtain ⟨m, hTm⟩ := cubicFamily_relativeDimension_T F
  have hVm : Stacks.AlgebraicGeometry.RelativeDimension sV m :=
    Stacks.AlgebraicGeometry.RelativeDimension.comp_isOpenImmersion V.ι sT hTm
  have hp4 : Stacks.AlgebraicGeometry.RelativeDimension p 4 :=
    cubicFamily_relativeDimension_p F b₀ t₀ ht₀
  have ha2 : Stacks.AlgebraicGeometry.RelativeDimension a 2 :=
    cubicFamily_relativeDimension_a F b₀ t₀ ht₀
  let UV : Scheme.{0} := Limits.pullback p V.ι
  let pV : UV ⟶ V.toScheme := pullback.snd p V.ι
  have : Smooth pV := inferInstance
  have : IsProper pV := inferInstance
  let sUV : UV ⟶ C.S := pV ≫ sV
  have hpV4 : Stacks.AlgebraicGeometry.RelativeDimension pV 4 :=
    Stacks.AlgebraicGeometry.RelativeDimension.of_isPullback (IsPullback.of_hasPullback p V.ι) hp4
  let WV : Scheme.{0} := Limits.pullback a V.ι
  let aV : WV ⟶ V.toScheme := pullback.snd a V.ι
  have : IsProper aV := inferInstance
  have : Flat aV := inferInstance
  have haV2 : Stacks.AlgebraicGeometry.RelativeDimension aV 2 :=
    Stacks.AlgebraicGeometry.RelativeDimension.of_isPullback (IsPullback.of_hasPullback a V.ι) ha2
  let iV : WV ⟶ UV :=
    pullback.lift (pullback.fst a V.ι ≫ F.i) aV (by rw [Category.assoc]; exact pullback.condition)
  have hiV_pV : iV ≫ pV = aV := pullback.lift_snd _ _ _
  let WW : Scheme.{0} := Limits.pullback aV aV
  let qWW : WW ⟶ V.toScheme := pullback.fst aV aV ≫ aV
  have : Flat qWW := inferInstance
  have : IsProper qWW := inferInstance
  have hqWW4 : Stacks.AlgebraicGeometry.RelativeDimension qWW 4 := by
    have h1 : Stacks.AlgebraicGeometry.RelativeDimension (pullback.fst aV aV) 2 :=
      Stacks.AlgebraicGeometry.RelativeDimension.of_isPullback
        (IsPullback.of_hasPullback aV aV).flip haV2
    exact Stacks.AlgebraicGeometry.RelativeDimension.comp_of_flat (pullback.fst aV aV) aV h1 haV2
  let UU : Scheme.{0} := Limits.pullback pV pV
  let qUU : UU ⟶ V.toScheme := pullback.fst pV pV ≫ pV
  have : IsProper qUU := inferInstance
  let ii : WW ⟶ UU :=
    pullback.lift (pullback.fst aV aV ≫ iV) (pullback.snd aV aV ≫ iV)
      (by rw [Category.assoc, Category.assoc, hiV_pV, pullback.condition])
  have hii_q : ii ≫ (pullback.fst pV pV ≫ pV) = qWW := by
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, hiV_pV]
  have hii_s : ii ≫ (pullback.fst pV pV ≫ sUV) = qWW ≫ sV := by
    simp only [sUV, ← Category.assoc, hii_q]
  have : IsProper ii := by
    have : IsProper (ii ≫ qUU) := hii_q ▸ inferInstance
    exact IsProper.of_comp ii qUU
  let Dp := diagonalGysinClass C sUV pV hpV4
  let αWW : chowGroup C (ii ≫ (pullback.fst pV pV ≫ sUV)) ((m : ℤ) + 4) :=
    chowGroupCongr C hii_s.symm ((m : ℤ) + 4)
      (flatPullbackChow C (qWW ≫ sV) sV qWW rfl 4 hqWW4 m
        (flatPullbackFactorsThroughRationalEquivalence_general _ _ _ _ _ _ _ _)
        (fundamentalChowClass C sV m))
  let hproj : Limits.pullback (pullback.diagonal pV) ii ⟶ V.toScheme :=
    pullback.fst (pullback.diagonal pV) ii ≫ pV
  have : IsProper hproj := inferInstance
  have hproj_s : hproj ≫ sV =
      pullback.fst (pullback.diagonal pV) ii ≫
        (pullback.diagonal pV ≫ (pullback.fst pV pV ≫ sUV)) := by
    simp only [hproj, sUV, ← Category.assoc, pullback.diagonal_fst, Category.id_comp]
  let θ : chowGroup C sV m :=
    chowGroupDegreeEquiv C sV (by ring : ((m : ℤ) + 4) - 4 = m)
      (properChowPushforward C
        (pullback.fst (pullback.diagonal pV) ii ≫
          (pullback.diagonal pV ≫ (pullback.fst pV pV ≫ sUV)))
        sV hproj hproj_s (((m : ℤ) + 4) - 4)
        (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
        (Dp.cap ii ((m : ℤ) + 4) αWW))
  have hdimV : schemeDeltaDimension C sV = (m : EInt) := by
    refine schemeDeltaDimension_of_relativeDimension_genericPoints C sV m fun ξ => ?_
    have hξ_univ : IsGenericPoint ξ.val Set.univ := by
      have h : closure ({ξ.val} : Set V.toScheme) ∈ irreducibleComponents V.toScheme := ξ.2
      rwa [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at h
    have hξ : ξ.val = genericPoint V.toScheme := hξ_univ.eq (genericPoint_spec V.toScheme)
    rw [hξ]
    exact Stacks.WeilCohomology.deltaDimension_irreducibleComponent_of_relativeDimension
      ℂ sV m hVm ⟨Set.univ,
        (irreducibleComponents_eq_singleton (X := V.toScheme)).symm ▸ Set.mem_singleton Set.univ⟩
  obtain ⟨c, hc⟩ := topChow_eq_zsmul_fundamentalChowClass C sV m hdimV θ
  refine ⟨c, fun b t ht tV htV j _ hj1 hj2 => ?_⟩
  have : LocallyOfFiniteType (cubicFiberX b).hom := (cubicFiberGeometry b).2.2.2.2.2.1
  have : Smooth (cubicFiberX b).hom := (cubicFiberGeometry b).2.2.2.2.2.2.1
  have : AlgebraicGeometry.IsProjective (cubicFiberX b).hom := (cubicFiberGeometry b).2.2.2.2.1
  have : IsProper (cubicFiberX b).hom := (cubicFiberGeometry b).2.2.2.2.1.isProper
  have htC : t ≫ sT = 𝟙 C.S := by
    simp only [sT, ← Category.assoc, ht]
    exact Over.w b
  have htVC : tV ≫ sV = 𝟙 C.S := by
    simp only [sV, ← Category.assoc, htV]
    exact htC
  have : LocallyOfFiniteType tV := by
    have : LocallyOfFiniteType (tV ≫ sV) := by rw [htVC]; infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp tV sV
  let Wt : Scheme.{0} := Limits.pullback a t
  let sWt : Wt ⟶ C.S := pullback.snd a t
  let WtWt : Scheme.{0} := Limits.pullback sWt sWt
  let sWtWt : WtWt ⟶ C.S := pullback.fst sWt sWt ≫ sWt
  let wtToWV : Wt ⟶ WV :=
    pullback.lift (pullback.fst a t) (sWt ≫ tV)
      (by rw [Category.assoc, htV]; exact pullback.condition)
  have hwt_aV : wtToWV ≫ aV = sWt ≫ tV := pullback.lift_snd _ _ _
  let hWW_to_WW : WtWt ⟶ WW :=
    pullback.lift (pullback.fst sWt sWt ≫ wtToWV) (pullback.snd sWt sWt ≫ wtToWV)
      (by
        rw [Category.assoc, Category.assoc, hwt_aV, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ tV) (pullback.condition (f := sWt) (g := sWt)))
  have hWW_q : hWW_to_WW ≫ qWW = sWtWt ≫ tV := by
    change hWW_to_WW ≫ pullback.fst aV aV ≫ aV = (pullback.fst sWt sWt ≫ sWt) ≫ tV
    rw [← Category.assoc, pullback.lift_fst, Category.assoc, hwt_aV, Category.assoc]
  have hsq_WW : IsPullback hWW_to_WW sWtWt qWW tV := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk hWW_to_WW sWtWt hWW_q)
      fun s => ?_)
    have h1 : s.fst ≫ pullback.fst aV aV ≫ aV = s.snd ≫ tV := by
      simpa [qWW, Category.assoc] using s.condition
    have h2 : s.fst ≫ pullback.snd aV aV ≫ aV = s.snd ≫ tV := by
      rw [← pullback.condition (f := aV) (g := aV)]; exact h1
    have hu1_cond : (s.fst ≫ pullback.fst aV aV ≫ pullback.fst a V.ι) ≫ a = s.snd ≫ t := by
      rw [Category.assoc, Category.assoc, pullback.condition (f := a) (g := V.ι),
        ← Category.assoc, ← Category.assoc]
      change (s.fst ≫ pullback.fst aV aV ≫ aV) ≫ V.ι = s.snd ≫ t
      rw [h1, Category.assoc, htV]
    have hu2_cond : (s.fst ≫ pullback.snd aV aV ≫ pullback.fst a V.ι) ≫ a = s.snd ≫ t := by
      rw [Category.assoc, Category.assoc, pullback.condition (f := a) (g := V.ι),
        ← Category.assoc, ← Category.assoc]
      change (s.fst ≫ pullback.snd aV aV ≫ aV) ≫ V.ι = s.snd ≫ t
      rw [h2, Category.assoc, htV]
    let u1 : s.pt ⟶ Wt :=
      pullback.lift (s.fst ≫ pullback.fst aV aV ≫ pullback.fst a V.ι) s.snd hu1_cond
    let u2 : s.pt ⟶ Wt :=
      pullback.lift (s.fst ≫ pullback.snd aV aV ≫ pullback.fst a V.ι) s.snd hu2_cond
    refine ⟨pullback.lift u1 u2 (by simp [u1, u2, sWt]), ?_, ?_, ?_⟩
    · dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst]
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · simp [hWW_to_WW, wtToWV, u1, Category.assoc]
        · simp only [hWW_to_WW, wtToWV, u1, sWt, Category.assoc, pullback.lift_fst_assoc,
            pullback.lift_snd, pullback.lift_snd_assoc]
          exact h1.symm
      · apply pullback.hom_ext
        · simp [hWW_to_WW, wtToWV, u2, Category.assoc]
        · simp only [hWW_to_WW, wtToWV, u2, sWt, Category.assoc, pullback.lift_snd_assoc,
            pullback.lift_snd]
          exact h2.symm
    · dsimp only [PullbackCone.mk_pt, PullbackCone.mk_snd]
      simp [sWtWt, u1, sWt]
    · intro k hk1 hk2
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at k hk1 hk2
      change k = pullback.lift u1 u2 _
      apply pullback.hom_ext <;> apply pullback.hom_ext
      · have := congrArg (· ≫ pullback.fst aV aV ≫ pullback.fst a V.ι) hk1
        simpa [hWW_to_WW, wtToWV, u1, Category.assoc] using this
      · simpa [sWtWt, u1, sWt, Category.assoc] using hk2
      · have := congrArg (· ≫ pullback.snd aV aV ≫ pullback.fst a V.ι) hk1
        simpa [hWW_to_WW, wtToWV, u2, Category.assoc] using this
      · have : k ≫ pullback.snd sWt sWt ≫ sWt = s.snd := by
          rw [← pullback.condition (f := sWt) (g := sWt)]; exact hk2
        simpa [u2, sWt, Category.assoc] using this
  let gX : (cubicFiberX b).left ⟶ U :=
    pullback.lift ((cubicFiberX b).hom ≫ t) (pullback.fst π b.left)
      (by
        rw [Category.assoc, ht]
        change pullback.snd π b.left ≫ b.left = pullback.fst π b.left ≫ π
        exact pullback.condition.symm)
  have hgX_p : gX ≫ p = (cubicFiberX b).hom ≫ t := pullback.lift_fst _ _ _
  let gXV : (cubicFiberX b).left ⟶ UV :=
    pullback.lift gX ((cubicFiberX b).hom ≫ tV)
      (by rw [Category.assoc, htV]; exact hgX_p)
  have hgXV_pV : gXV ≫ pV = (cubicFiberX b).hom ≫ tV := pullback.lift_snd _ _ _
  have hsq_XV : IsPullback gXV (cubicFiberX b).hom pV tV := by
    refine IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk gXV (cubicFiberX b).hom hgXV_pV) fun s => ?_)
    have hs_p : (s.fst ≫ pullback.fst p V.ι) ≫ p = s.snd ≫ t := by
      rw [Category.assoc, pullback.condition (f := p) (g := V.ι), ← Category.assoc]
      change (s.fst ≫ pV) ≫ V.ι = s.snd ≫ t
      rw [s.condition, Category.assoc, htV]
    have hcond : (s.fst ≫ pullback.fst p V.ι ≫ pullback.snd F.toB π) ≫ π = s.snd ≫ b.left := by
      rw [Category.assoc, Category.assoc, ← pullback.condition (f := F.toB) (g := π),
        ← Category.assoc, ← Category.assoc]
      have := congrArg (· ≫ F.toB) hs_p
      simpa [p, ht, Category.assoc] using this
    let uX : s.pt ⟶ (cubicFiberX b).left :=
      pullback.lift (s.fst ≫ pullback.fst p V.ι ≫ pullback.snd F.toB π) s.snd hcond
    refine ⟨uX, ?_, ?_, ?_⟩
    · dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
          change (uX ≫ pullback.snd π b.left) ≫ t = s.fst ≫ pullback.fst p V.ι ≫ p
          rw [pullback.lift_snd]; exact hs_p.symm
        · rw [Category.assoc, pullback.lift_snd]
          exact pullback.lift_fst _ _ _
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
        change (uX ≫ pullback.snd π b.left) ≫ tV = s.fst ≫ pV
        rw [pullback.lift_snd]; exact s.condition.symm
    · dsimp only [PullbackCone.mk_pt, PullbackCone.mk_snd]
      exact pullback.lift_snd _ _ _
    · intro k hk1 hk2
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at k hk1 hk2
      change (k : s.pt ⟶ pullback π b.left) = uX
      apply pullback.hom_ext
      · have := congrArg (· ≫ pullback.fst p V.ι ≫ pullback.snd F.toB π) hk1
        simpa [gXV, gX, uX, Category.assoc] using this
      · simpa [uX] using hk2
  have hX4 : Stacks.AlgebraicGeometry.RelativeDimension (cubicFiberX b).hom 4 :=
    Stacks.AlgebraicGeometry.RelativeDimension.of_isPullback hsq_XV hpV4
  have hWt2 : Stacks.AlgebraicGeometry.RelativeDimension sWt 2 :=
    Stacks.AlgebraicGeometry.RelativeDimension.of_isPullback (IsPullback.of_hasPullback a t) ha2
  have hWt2' : Stacks.AlgebraicGeometry.RelativeDimension (j ≫ (cubicFiberX b).hom) 2 := by
    have htr : ∀ {f₁ f₂ : Wt ⟶ C.S} [LocallyOfFiniteType f₁] [LocallyOfFiniteType f₂],
        f₁ = f₂ → Stacks.AlgebraicGeometry.RelativeDimension f₁ 2 →
        Stacks.AlgebraicGeometry.RelativeDimension f₂ 2 := by
      rintro _ _ _ _ rfl h; exact h
    exact htr hj1.symm hWt2
  have hj_gX : j ≫ gX = pullback.fst a t ≫ F.i := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hj1]
      exact (pullback.condition (f := a) (g := t)).symm
    · rw [Category.assoc, pullback.lift_snd]
      exact hj2
  have hj_gXV : j ≫ gXV = wtToWV ≫ iV := by
    apply pullback.hom_ext
    · simp only [gXV, wtToWV, iV, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hj_gX]
    · simp only [gXV, wtToWV, iV, Category.assoc, pullback.lift_snd, hwt_aV]
      rw [← Category.assoc, hj1]
  have : LocallyOfFiniteType hWW_to_WW :=
    MorphismProperty.of_isPullback hsq_WW.flip (P := @LocallyOfFiniteType) inferInstance
  have : IsProper sWtWt :=
    MorphismProperty.of_isPullback hsq_WW (P := @IsProper) inferInstance
  have : IsProper (pullback.fst (pullback.diagonal pV) (hWW_to_WW ≫ ii) ≫
      (pullback.diagonal pV ≫ (pullback.fst pV pV ≫ (pV ≫ sV)))) := by
    have hcomp : pullback.snd (pullback.diagonal pV) (hWW_to_WW ≫ ii) ≫ sWtWt =
        pullback.fst (pullback.diagonal pV) (hWW_to_WW ≫ ii) ≫
          (pullback.diagonal pV ≫ (pullback.fst pV pV ≫ (pV ≫ sV))) := by
      have h1 : (hWW_to_WW ≫ ii) ≫ (pullback.fst pV pV ≫ (pV ≫ sV)) = sWtWt := by
        rw [Category.assoc, hii_s, ← Category.assoc, hsq_WW.w, Category.assoc, htVC, Category.comp_id]
      rw [← h1, ← Category.assoc, ← pullback.condition, Category.assoc]
    rw [← hcomp]; infer_instance
  have hcomm_j :
      pullback.lift (pullback.fst sWt sWt ≫ j) (pullback.snd sWt sWt ≫ j)
        (by rw [Category.assoc, Category.assoc, hj1]; exact pullback.condition) ≫
      pullback.lift (pullback.fst (cubicFiberX b).hom (cubicFiberX b).hom ≫ gXV)
        (pullback.snd (cubicFiberX b).hom (cubicFiberX b).hom ≫ gXV)
        (by
          rw [Category.assoc, Category.assoc, hsq_XV.w, ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ tV) (pullback.condition (f := (cubicFiberX b).hom))) =
      hWW_to_WW ≫ ii := by
    apply pullback.hom_ext <;> simp [hWW_to_WW, ii, hj_gXV, Category.assoc]
  have hway1 := zeroDegree_sectionDiagonal_cap_zsmul sV hVm tV htVC c
  dsimp only at hway1
  have hcomm := zeroDegree_iteratedDiagonalCap_commute sV hVm tV htVC pV hpV4 qWW hqWW4 ii hii_q
    hWW_to_WW sWtWt hsq_WW
  dsimp only at hcomm
  have hstep_c :
      zeroDegree ℂ
        (pullback.fst (pullback.diagonal pV) (hWW_to_WW ≫ ii) ≫
          (pullback.diagonal pV ≫ (pullback.fst pV pV ≫ (pV ≫ sV)))) (sub_self ((4 : ℕ) : ℤ))
        ((diagonalGysinClass (fieldChowSituation ℂ) (pV ≫ sV) pV hpV4).cap (hWW_to_WW ≫ ii)
          ((4 : ℕ) : ℤ)
          (fundamentalChowClass (fieldChowSituation ℂ)
            ((hWW_to_WW ≫ ii) ≫ (pullback.fst pV pV ≫ (pV ≫ sV))) ((4 : ℕ) : ℤ))) = c := by
    rw [← hcomm]
    exact (congrArg _ (congrArg _ (congrArg _ hc))).trans hway1
  let Xb : (SmoothProjectiveScheme ℂ).FullSubcategory :=
    ⟨cubicFiberX b, ⟨(cubicFiberGeometry b).2.2.2.2.2.2.1,
      stacksIsProjective_of_isProjective (cubicFiberX b).hom⟩⟩
  exact (fiber_selfIntersection_eq_zeroDegree_diagonalCap Xb hX4 j sWt hj1 hWt2' sV tV htVC
    pV hpV4 gXV hsq_XV ii hWW_to_WW hcomm_j).trans hstep_c

/-- For any `CubicSurfaceFamily` `F` and any two fiber embeddings `(b, t, j)` and `(b', t', j')`,
the Chow self-intersection degrees `deg([W_t] · [W_t])` and `deg([W_{t'}] · [W_{t'}])` are equal. -/
theorem cubicFamily_chowSelfIntersection_eq (F : CubicSurfaceFamily)
    (b b' : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (t : Spec (CommRingCat.of ℂ) ⟶ F.T) (ht : t ≫ F.toB = b.left)
    (j : pullback (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ⟶
      (cubicFiberX b).left)
    [IsClosedImmersion j]
    (hj1 : j ≫ (cubicFiberX b).hom =
      pullback.snd (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t)
    (hj2 : j ≫ pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left =
      pullback.fst (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ≫ F.i ≫
        pullback.snd F.toB «def.parameter_space_of_cubics».2.2.2)
    (t' : Spec (CommRingCat.of ℂ) ⟶ F.T) (ht' : t' ≫ F.toB = b'.left)
    (j' : pullback (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t' ⟶
      (cubicFiberX b').left)
    [IsClosedImmersion j']
    (hj1' : j' ≫ (cubicFiberX b').hom =
      pullback.snd (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t')
    (hj2' : j' ≫ pullback.fst «def.parameter_space_of_cubics».2.2.2 b'.left =
      pullback.fst (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t' ≫ F.i ≫
        pullback.snd F.toB «def.parameter_space_of_cubics».2.2.2) :
    have : AlgebraicGeometry.IsProjective (cubicFiberX b).hom := (cubicFiberGeometry b).2.2.2.2.1
    have : Smooth (cubicFiberX b).hom := (cubicFiberGeometry b).2.2.2.2.2.2.1
    have : AlgebraicGeometry.IsProjective (cubicFiberX b').hom := (cubicFiberGeometry b').2.2.2.2.1
    have : Smooth (cubicFiberX b').hom := (cubicFiberGeometry b').2.2.2.2.2.2.1
    codimensionDegree
      (⟨cubicFiberX b, ⟨(cubicFiberGeometry b).2.2.2.2.2.2.1,
        stacksIsProjective_of_isProjective (cubicFiberX b).hom⟩⟩ :
          (SmoothProjectiveScheme ℂ).FullSubcategory) 4
      (codimensionChowGroupCongr (cubicFiberX b).hom (by norm_num : (2 : ℤ) + 2 = 4)
        (codimensionIntersectionProduct ℂ (cubicFiberX b).hom 2 2
          (closedSubschemeClass (cubicFiberX b).hom j 2)
          (closedSubschemeClass (cubicFiberX b).hom j 2))) =
    codimensionDegree
      (⟨cubicFiberX b', ⟨(cubicFiberGeometry b').2.2.2.2.2.2.1,
        stacksIsProjective_of_isProjective (cubicFiberX b').hom⟩⟩ :
          (SmoothProjectiveScheme ℂ).FullSubcategory) 4
      (codimensionChowGroupCongr (cubicFiberX b').hom (by norm_num : (2 : ℤ) + 2 = 4)
        (codimensionIntersectionProduct ℂ (cubicFiberX b').hom 2 2
          (closedSubschemeClass (cubicFiberX b').hom j' 2)
          (closedSubschemeClass (cubicFiberX b').hom j' 2))) := by
  have : AlgebraicGeometry.IsIntegral F.T := F.isIntegral_T
  let sT : F.T ⟶ Spec (CommRingCat.of ℂ) :=
    F.toB ≫ «def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom
  have : Smooth sT := F.smooth_T
  let p₀ : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
  have hSpec_eq : ∀ z : Spec (CommRingCat.of ℂ), z = p₀ := fun z => Subsingleton.elim z p₀
  let x : F.T := t.base p₀
  let x' : F.T := t'.base p₀
  let ix := F.T.affineCover.idx x
  let ix' := F.T.affineCover.idx x'
  have : IsOpenImmersion (F.T.affineCover.f ix) := F.T.affineCover.map_prop ix
  have : IsOpenImmersion (F.T.affineCover.f ix') := F.T.affineCover.map_prop ix'
  let V : F.T.Opens := (F.T.affineCover.f ix).opensRange
  let V' : F.T.Opens := (F.T.affineCover.f ix').opensRange
  have : IsAffine V.toScheme := IsAffine.of_isIso (F.T.affineCover.f ix).isoOpensRange.inv
  have : IsAffine V'.toScheme := IsAffine.of_isIso (F.T.affineCover.f ix').isoOpensRange.inv
  have hxV : x ∈ V := F.T.affineCover.covers x
  have hx'V' : x' ∈ V' := F.T.affineCover.covers x'
  have hrange_t : Set.range t ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    simpa [hSpec_eq z] using hxV
  have hrange_t' : Set.range t' ⊆ Set.range V'.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    simpa [hSpec_eq z] using hx'V'
  let tV : Spec (CommRingCat.of ℂ) ⟶ V.toScheme := IsOpenImmersion.lift V.ι t hrange_t
  let t'V' : Spec (CommRingCat.of ℂ) ⟶ V'.toScheme := IsOpenImmersion.lift V'.ι t' hrange_t'
  have htV : tV ≫ V.ι = t := IsOpenImmersion.lift_fac V.ι t hrange_t
  have ht'V' : t'V' ≫ V'.ι = t' := IsOpenImmersion.lift_fac V'.ι t' hrange_t'
  have hne : ((V : Set F.T) ∩ (V' : Set F.T)).Nonempty :=
    PreirreducibleSpace.isPreirreducible_univ V.1 V'.1 V.2 V'.2
      ⟨x, trivial, hxV⟩ ⟨x', trivial, hx'V'⟩ |>.imp fun _ h => h.2
  obtain ⟨x₂, hx₂V, hx₂V'⟩ := hne
  let W : F.T.Opens := V ⊓ V'
  have hIntW : AlgebraicGeometry.IsIntegral W.toScheme :=
    Stacks.Chow.isIntegral_opens_of_mem W ⟨x₂, hx₂V, hx₂V'⟩
  have hLftW : LocallyOfFiniteType (W.ι ≫ sT) := inferInstance
  obtain ⟨pt₂⟩ := @AlgebraicGeometry.ComplexPoint.instNonemptyComplexPoint
    (Over.mk (W.ι ≫ sT)) hIntW hLftW
  let t₂ : Spec (CommRingCat.of ℂ) ⟶ F.T := pt₂.left ≫ W.ι
  have ht₂C : t₂ ≫ sT = 𝟙 (Spec (CommRingCat.of ℂ)) := by
    simpa [t₂, Category.assoc] using Over.w pt₂
  let b₂ : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)) :=
    Over.homMk (t₂ ≫ F.toB) (by simpa [sT, Category.assoc] using ht₂C)
  have ht₂ : t₂ ≫ F.toB = b₂.left := rfl
  have hrange_t₂V : Set.range t₂ ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have : t₂.base z ∈ (W : Set F.T) := by
      have := Set.mem_range_self (f := W.ι) (pt₂.left.base z)
      rwa [Scheme.Opens.range_ι] at this
    exact this.1
  have hrange_t₂V' : Set.range t₂ ⊆ Set.range V'.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have : t₂.base z ∈ (W : Set F.T) := by
      have := Set.mem_range_self (f := W.ι) (pt₂.left.base z)
      rwa [Scheme.Opens.range_ι] at this
    exact this.2
  let t₂V : Spec (CommRingCat.of ℂ) ⟶ V.toScheme := IsOpenImmersion.lift V.ι t₂ hrange_t₂V
  let t₂V' : Spec (CommRingCat.of ℂ) ⟶ V'.toScheme := IsOpenImmersion.lift V'.ι t₂ hrange_t₂V'
  have ht₂V : t₂V ≫ V.ι = t₂ := IsOpenImmersion.lift_fac V.ι t₂ hrange_t₂V
  have ht₂V' : t₂V' ≫ V'.ι = t₂ := IsOpenImmersion.lift_fac V'.ι t₂ hrange_t₂V'
  let π := «def.parameter_space_of_cubics».2.2.2
  let a := F.i ≫ pullback.fst F.toB π
  have hj₂_cond : (pullback.fst a t₂ ≫ F.i ≫ pullback.snd F.toB π) ≫ π =
      pullback.snd a t₂ ≫ b₂.left := by
    rw [Category.assoc, Category.assoc, ← pullback.condition (f := F.toB) (g := π),
      ← Category.assoc, ← Category.assoc]
    change (pullback.fst a t₂ ≫ a) ≫ F.toB = pullback.snd a t₂ ≫ t₂ ≫ F.toB
    rw [pullback.condition, Category.assoc]
  let j₂ : pullback a t₂ ⟶ (cubicFiberX b₂).left :=
    pullback.lift (pullback.fst a t₂ ≫ F.i ≫ pullback.snd F.toB π) (pullback.snd a t₂) hj₂_cond
  have hj₂1 : j₂ ≫ (cubicFiberX b₂).hom = pullback.snd a t₂ := pullback.lift_snd _ _ _
  have hj₂2 : j₂ ≫ pullback.fst π b₂.left = pullback.fst a t₂ ≫ F.i ≫ pullback.snd F.toB π :=
    pullback.lift_fst _ _ _
  let gX₂ : (cubicFiberX b₂).left ⟶ Limits.pullback F.toB π :=
    pullback.lift ((cubicFiberX b₂).hom ≫ t₂) (pullback.fst π b₂.left)
      (by
        rw [Category.assoc, ht₂]
        change pullback.snd π b₂.left ≫ b₂.left = pullback.fst π b₂.left ≫ π
        exact pullback.condition.symm)
  have hsq_X₂ : IsPullback gX₂ (cubicFiberX b₂).hom (pullback.fst F.toB π) t₂ := by
    have hw : gX₂ ≫ pullback.fst F.toB π = (cubicFiberX b₂).hom ≫ t₂ := pullback.lift_fst _ _ _
    refine IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk gX₂ (cubicFiberX b₂).hom hw) fun s => ?_)
    have hcond : (s.fst ≫ pullback.snd F.toB π) ≫ π = s.snd ≫ b₂.left := by
      rw [Category.assoc, ← pullback.condition (f := F.toB) (g := π), ← Category.assoc]
      have := congrArg (· ≫ F.toB) s.condition
      simpa [ht₂, Category.assoc] using this
    let uX : s.pt ⟶ (cubicFiberX b₂).left := pullback.lift (s.fst ≫ pullback.snd F.toB π) s.snd hcond
    refine ⟨uX, ?_, ?_, ?_⟩
    · dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
        change (uX ≫ pullback.snd π b₂.left) ≫ t₂ = s.fst ≫ pullback.fst F.toB π
        rw [pullback.lift_snd]; exact s.condition.symm
      · rw [Category.assoc, pullback.lift_snd]
        exact pullback.lift_fst _ _ _
    · dsimp only [PullbackCone.mk_pt, PullbackCone.mk_snd]
      exact pullback.lift_snd _ _ _
    · intro k hk1 hk2
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at k hk1 hk2
      change (k : s.pt ⟶ pullback π b₂.left) = uX
      apply pullback.hom_ext
      · have := congrArg (· ≫ pullback.snd F.toB π) hk1
        simpa [gX₂, uX, Category.assoc] using this
      · simpa [uX] using hk2
  have hsq_j₂ : IsPullback j₂ (pullback.fst a t₂) gX₂ F.i := by
    have hpaste : IsPullback (j₂ ≫ (cubicFiberX b₂).hom) (pullback.fst a t₂)
        t₂ (F.i ≫ pullback.fst F.toB π) := by
      rw [hj₂1]; exact (IsPullback.of_hasPullback a t₂).flip
    have hcomm : j₂ ≫ gX₂ = pullback.fst a t₂ ≫ F.i := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hj₂1]
        exact (pullback.condition (f := a) (g := t₂)).symm
      · rw [Category.assoc, pullback.lift_snd]; exact hj₂2
    exact IsPullback.of_right hpaste hcomm hsq_X₂.flip
  have : IsClosedImmersion j₂ :=
    MorphismProperty.of_isPullback hsq_j₂.flip (P := @IsClosedImmersion) F.isClosedImmersion_i
  obtain ⟨cV, hcV⟩ := cubicFamily_selfIntersection_eq_const_on_affineOpen F b t ht V ⟨x, hxV⟩
  obtain ⟨cV', hcV'⟩ := cubicFamily_selfIntersection_eq_const_on_affineOpen F b t ht V' ⟨x', hx'V'⟩
  have h1 := hcV b t ht tV htV j hj1 hj2
  have h2 := hcV b₂ t₂ ht₂ t₂V ht₂V j₂ hj₂1 hj₂2
  have h3 := hcV' b₂ t₂ ht₂ t₂V' ht₂V' j₂ hj₂1 hj₂2
  have h4 := hcV' b' t' ht' t'V' ht'V' j' hj1' hj2'
  exact h1.trans (h2.symm.trans (h3.trans h4.symm))

/-- For a `CubicSurfaceFamily` `F`, there exists an integer `c` independent of the fiber point
`(b, t, j)` such that every fiber's Chow self-intersection degree `deg([W_t] · [W_t])` equals `c`. -/
theorem cubicFamily_selfIntersection_eq_const (F : CubicSurfaceFamily)
    (b₀ : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (t₀ : Spec (CommRingCat.of ℂ) ⟶ F.T) (ht₀ : t₀ ≫ F.toB = b₀.left)
    (j₀ : pullback (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t₀ ⟶
      (cubicFiberX b₀).left)
    [IsClosedImmersion j₀]
    (hj₀1 : j₀ ≫ (cubicFiberX b₀).hom =
      pullback.snd (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t₀)
    (hj₀2 : j₀ ≫ pullback.fst «def.parameter_space_of_cubics».2.2.2 b₀.left =
      pullback.fst (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t₀ ≫ F.i ≫
        pullback.snd F.toB «def.parameter_space_of_cubics».2.2.2) :
    ∃ c : ℤ, ∀
      (b : ComplexPoint (Over.mk
        («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
      (t : Spec (CommRingCat.of ℂ) ⟶ F.T) (_ht : t ≫ F.toB = b.left)
      (j : pullback (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ⟶
        (cubicFiberX b).left)
      [IsClosedImmersion j]
      (_hj1 : j ≫ (cubicFiberX b).hom =
        pullback.snd (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t)
      (_hj2 : j ≫ pullback.fst «def.parameter_space_of_cubics».2.2.2 b.left =
        pullback.fst (F.i ≫ pullback.fst F.toB «def.parameter_space_of_cubics».2.2.2) t ≫ F.i ≫
          pullback.snd F.toB «def.parameter_space_of_cubics».2.2.2),
      have : AlgebraicGeometry.IsProjective (cubicFiberX b).hom := (cubicFiberGeometry b).2.2.2.2.1
      have : Smooth (cubicFiberX b).hom := (cubicFiberGeometry b).2.2.2.2.2.2.1
      codimensionDegree
        (⟨cubicFiberX b, ⟨(cubicFiberGeometry b).2.2.2.2.2.2.1,
          stacksIsProjective_of_isProjective (cubicFiberX b).hom⟩⟩ :
            (SmoothProjectiveScheme ℂ).FullSubcategory) 4
        (codimensionChowGroupCongr (cubicFiberX b).hom (by norm_num : (2 : ℤ) + 2 = 4)
          (codimensionIntersectionProduct ℂ (cubicFiberX b).hom 2 2
            (closedSubschemeClass (cubicFiberX b).hom j 2)
            (closedSubschemeClass (cubicFiberX b).hom j 2))) = c := by
  have : AlgebraicGeometry.IsProjective (cubicFiberX b₀).hom := (cubicFiberGeometry b₀).2.2.2.2.1
  have : Smooth (cubicFiberX b₀).hom := (cubicFiberGeometry b₀).2.2.2.2.2.2.1
  refine ⟨codimensionDegree
      (⟨cubicFiberX b₀, ⟨(cubicFiberGeometry b₀).2.2.2.2.2.2.1,
        stacksIsProjective_of_isProjective (cubicFiberX b₀).hom⟩⟩ :
          (SmoothProjectiveScheme ℂ).FullSubcategory) 4
      (codimensionChowGroupCongr (cubicFiberX b₀).hom (by norm_num : (2 : ℤ) + 2 = 4)
        (codimensionIntersectionProduct ℂ (cubicFiberX b₀).hom 2 2
          (closedSubschemeClass (cubicFiberX b₀).hom j₀ 2)
          (closedSubschemeClass (cubicFiberX b₀).hom j₀ 2))), ?_⟩
  intro b t ht j _ hj1 hj2
  exact cubicFamily_chowSelfIntersection_eq F b b₀ t ht j hj1 hj2 t₀ ht₀ j₀ hj₀1 hj₀2

end HodgeAtoms
