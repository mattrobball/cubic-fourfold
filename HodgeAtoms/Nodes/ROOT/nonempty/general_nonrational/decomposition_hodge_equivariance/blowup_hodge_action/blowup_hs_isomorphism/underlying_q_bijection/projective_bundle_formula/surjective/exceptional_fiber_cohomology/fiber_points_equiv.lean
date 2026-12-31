module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Hironaka.Scheme.ProjectiveBundle.Defs

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- The scheme-theoretic fiber identification `θ` induces a bijection from the complex
points of the projective bundle of the fiber module to the analytic fiber of the
projective bundle over the corresponding complex point of the base, continuous and over
the fiber inclusion. -/
theorem exceptionalFiberPointsEquiv
    {T : Over (Spec (CommRingCat.of ℂ))} (F : T.left.Modules) [F.IsQuasicoherent]
    (z : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T)
    (Fz : (Spec (CommRingCat.of ℂ)).Modules) [Fz.IsQuasicoherent]
    (θ : Fz.projectiveBundle ≅ Limits.pullback F.projectiveBundleπ z.left)
    (hθ : θ.hom ≫ Limits.pullback.snd F.projectiveBundleπ z.left = Fz.projectiveBundleπ) :
    ∃ (j : Over.mk Fz.projectiveBundleπ ⟶ Over.mk (F.projectiveBundleπ ≫ T.hom)),
      j.left = θ.hom ≫ Limits.pullback.fst F.projectiveBundleπ z.left ∧
      ∃ b : ComplexPoint (Over.mk Fz.projectiveBundleπ) ≃
          {x : ComplexPoint (Over.mk (F.projectiveBundleπ ≫ T.hom)) //
            Point.continuousMap (Over.homMk F.projectiveBundleπ rfl) x = z},
        Continuous b ∧ ∀ y, (b y).1 = Point.continuousMap j y := by
  classical
  have hz : z.left ≫ T.hom = 𝟙 (Spec (CommRingCat.of ℂ)) := Over.w z
  have ha : Limits.pullback.fst F.projectiveBundleπ z.left ≫ F.projectiveBundleπ ≫ T.hom =
      Limits.pullback.snd F.projectiveBundleπ z.left :=
    (Category.assoc _ F.projectiveBundleπ T.hom).symm.trans
      ((congrArg (fun g => g ≫ T.hom) Limits.pullback.condition).trans
        ((Category.assoc _ z.left T.hom).trans
          ((congrArg (fun g => Limits.pullback.snd F.projectiveBundleπ z.left ≫ g) hz).trans
            (Category.comp_id _))))
  let j : Over.mk Fz.projectiveBundleπ ⟶ Over.mk (F.projectiveBundleπ ≫ T.hom) :=
    Over.homMk (θ.hom ≫ Limits.pullback.fst F.projectiveBundleπ z.left)
      ((Category.assoc θ.hom _ (F.projectiveBundleπ ≫ T.hom)).trans
        ((congrArg (fun g => θ.hom ≫ g) ha).trans hθ))
  refine ⟨j, rfl, ?_⟩
  have hjZ : ∀ y : ComplexPoint (Over.mk Fz.projectiveBundleπ),
      Point.continuousMap (Over.homMk F.projectiveBundleπ rfl) (Point.continuousMap j y) = z := by
    intro y
    have hjπ : j ≫ Over.homMk F.projectiveBundleπ rfl =
        Over.homMk (Fz.projectiveBundleπ ≫ z.left) (by simp [Category.assoc, hz]) := by
      ext
      show (θ.hom ≫ Limits.pullback.fst F.projectiveBundleπ z.left) ≫ F.projectiveBundleπ =
        Fz.projectiveBundleπ ≫ z.left
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hθ]
    have h1 : Point.continuousMap (Over.homMk F.projectiveBundleπ rfl)
        (Point.continuousMap j y) =
        Point.map (j ≫ Over.homMk F.projectiveBundleπ rfl) y :=
      (Point.map_comp_apply j (Over.homMk F.projectiveBundleπ rfl) y).symm
    rw [h1, hjπ]
    ext
    show y.left ≫ (Fz.projectiveBundleπ ≫ z.left) = z.left
    rw [← Category.assoc]
    have hy : y.left ≫ Fz.projectiveBundleπ = 𝟙 (Spec (CommRingCat.of ℂ)) := Over.w y
    rw [hy]; exact Category.id_comp _
  let b : ComplexPoint (Over.mk Fz.projectiveBundleπ) ≃
      {x : ComplexPoint (Over.mk (F.projectiveBundleπ ≫ T.hom)) //
        Point.continuousMap (Over.homMk F.projectiveBundleπ rfl) x = z} :=
    { toFun := fun y => ⟨Point.continuousMap j y, hjZ y⟩
      invFun := fun x => Over.homMk
        ((Limits.pullback.lift x.1.left (𝟙 (Spec (CommRingCat.of ℂ))) (by
          have h := congrArg (fun p : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T => p.left) x.2
          have h2 : x.1.left ≫ F.projectiveBundleπ = z.left := h
          rw [h2]; exact (Category.id_comp _).symm)) ≫ θ.inv)
        (by
          have hlift_snd : Limits.pullback.lift x.1.left (𝟙 (Spec (CommRingCat.of ℂ))) (by
                have h := congrArg (fun p : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T => p.left) x.2
                have h2 : x.1.left ≫ F.projectiveBundleπ = z.left := h
                rw [h2]; exact (Category.id_comp _).symm) ≫
              Limits.pullback.snd F.projectiveBundleπ z.left = 𝟙 _ :=
            Limits.pullback.lift_snd _ _ _
          rw [← hθ]
          show ((Limits.pullback.lift x.1.left (𝟙 (Spec (CommRingCat.of ℂ))) _) ≫ θ.inv) ≫
              (θ.hom ≫ Limits.pullback.snd F.projectiveBundleπ z.left) = 𝟙 _
          rw [Category.assoc, ← Category.assoc θ.inv θ.hom
            (Limits.pullback.snd F.projectiveBundleπ z.left), θ.inv_hom_id]
          simp only [Category.id_comp]
          exact hlift_snd)
      left_inv := by
        intro y
        ext
        have hlift : Limits.pullback.lift (Point.continuousMap j y).left
              (𝟙 (Spec (CommRingCat.of ℂ))) (by
                have h := congrArg (fun p : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ T => p.left) (hjZ y)
                have h2 : (Point.continuousMap j y).left ≫ F.projectiveBundleπ = z.left := h
                simpa using h2) = y.left ≫ θ.hom := by
          apply Limits.pullback.hom_ext
          · rw [Limits.pullback.lift_fst]
            show (Point.continuousMap j y).left =
              (y.left ≫ θ.hom) ≫ Limits.pullback.fst F.projectiveBundleπ z.left
            exact (Category.assoc _ _ _).symm
          · rw [Limits.pullback.lift_snd, Category.assoc, hθ]
            exact (Over.w y).symm
        show (Limits.pullback.lift (Point.continuousMap j y).left
            (𝟙 (Spec (CommRingCat.of ℂ))) _) ≫ θ.inv = y.left
        rw [hlift, Category.assoc, θ.hom_inv_id]; exact Category.comp_id _
      right_inv := by
        intro x
        apply Subtype.ext
        ext
        show (Limits.pullback.lift x.1.left (𝟙 (Spec (CommRingCat.of ℂ))) _) ≫ θ.inv ≫
            (θ.hom ≫ Limits.pullback.fst F.projectiveBundleπ z.left) = x.1.left
        rw [← Category.assoc θ.inv θ.hom (Limits.pullback.fst F.projectiveBundleπ z.left),
          θ.inv_hom_id]
        simp only [Category.id_comp, Limits.pullback.lift_fst] }
  refine ⟨b, ?_, fun y => rfl⟩
  exact (Point.continuousMap j).continuous.subtype_mk _

end HodgeAtoms
