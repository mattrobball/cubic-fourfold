module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SmoothClosedImmersionCoordinates
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth
public import StacksFrontier.AlgebraicGeometry.Blowup.SmoothCentre
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Hironaka.Scheme.BlowUp.ExceptionalSetSmooth

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

/-- An étale section of a smooth relative curve has an étale chart in which it is a coordinate
subspace, with `m = 0` and `n = 1` (Stacks Project, Tag 0FUE). -/
theorem A3 {S Z X : Scheme.{u}} (f : X ⟶ S) (i : Z ⟶ X) [IsClosedImmersion i]
    [SmoothOfRelativeDimension 1 f] [Etale (i ≫ f)] (z : Z) :
    ∃ (U : X.Opens) (_ : z ∈ i ⁻¹ᵁ U)
      (π : U.toScheme ⟶ AffineSpace (ULift.{u} (Fin (0 + 1))) S)
      (q : (i ⁻¹ᵁ U).toScheme ⟶ AffineSpace (ULift.{u} (Fin 0)) S),
      Etale π ∧ π ≫ (AffineSpace.over (ULift.{u} (Fin (0 + 1))) S).hom = U.ι ≫ f ∧
        IsPullback (i.resLE U (i ⁻¹ᵁ U) le_rfl) q π
          (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) := by
  classical
  have hover_eq : ∀ (k : Type u),
      (AffineSpace.over k S).hom = AffineSpace k S ↘ S := fun _ => rfl
  haveI : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  haveI : Smooth (i ≫ f) := inferInstance
  obtain ⟨m, n, U, hzU, π, q, hπetale, hπover, hsq⟩ :=
    Stacks.AlgebraicGeometry.exists_etale_coordinateSubspaceEmbedding_isPullback f i z
  let V : Z.Opens := i ⁻¹ᵁ U
  haveI : Nonempty U.toScheme := ⟨⟨i z, hzU⟩⟩
  have hmnsmooth : SmoothOfRelativeDimension (m + n) (U.ι ≫ f) := by
    haveI : SmoothOfRelativeDimension (m + n)
        (AffineSpace (ULift.{u} (Fin (m + n))) S ↘ S) :=
      AffineSpace.smoothOfRelativeDimension_fin (m + n)
    have h := Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.etale_comp (m + n) π
      (AffineSpace (ULift.{u} (Fin (m + n))) S ↘ S)
    rwa [← hover_eq, hπover] at h
  have hdimU : SmoothOfRelativeDimension 1 (U.ι ≫ f) :=
    Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.etale_comp 1 U.ι f
  have hmn : m + n = 1 := by
    letI := hmnsmooth
    letI := hdimU
    exact SmoothOfRelativeDimension.eq_of_nonempty (U.ι ≫ f) (n := m + n) (m := 1)
  haveI : Etale q :=
    CategoryTheory.MorphismProperty.of_isPullback (P := @Etale) hsq hπetale
  have hqeq : q ≫ (AffineSpace.over (ULift.{u} (Fin m)) S).hom = V.ι ≫ (i ≫ f) := by
    have h := congrArg
      (fun g => g ≫ (AffineSpace.over (ULift.{u} (Fin (m + n))) S).hom) hsq.w
    simp only [Category.assoc] at h
    rw [hπover, hover_eq (ULift.{u} (Fin (m + n)))] at h
    rw [Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding_over S m n] at h
    rw [Scheme.Hom.resLE_comp_ι_assoc] at h
    exact h.symm
  have hdimV : SmoothOfRelativeDimension m (V.ι ≫ (i ≫ f)) := by
    rw [← hqeq]
    haveI : SmoothOfRelativeDimension m
        (AffineSpace (ULift.{u} (Fin m)) S ↘ S) :=
      AffineSpace.smoothOfRelativeDimension_fin m
    have h := Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.etale_comp m q
      (AffineSpace (ULift.{u} (Fin m)) S ↘ S)
    rwa [← hover_eq] at h
  haveI : Nonempty V.toScheme := ⟨⟨z, hzU⟩⟩
  have hm : m = 0 := by
    haveI : SmoothOfRelativeDimension 0 (V.ι ≫ (i ≫ f)) := inferInstance
    haveI : SmoothOfRelativeDimension m (V.ι ≫ (i ≫ f)) := hdimV
    exact SmoothOfRelativeDimension.eq_of_nonempty (V.ι ≫ (i ≫ f)) (n := m) (m := 0)
  have hn : n = 1 := by
    rw [hm] at hmn
    omega
  subst m
  subst n
  exact ⟨U, hzU, π, q, hπetale, hπover, hsq⟩

end HodgeAtoms.Stack

