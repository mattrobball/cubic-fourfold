module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_opens
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.punctured_components
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibreSmoothLocus
import TauCeti.AlgebraicGeometry.Sites.BigZariski

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry (ConnectedAlongSection)
namespace HodgeAtoms

/-- Two smooth points over a common field-valued base point lift simultaneously to sections after a smooth affine change of base. -/
theorem bigJFixed_raise_pair {K : Type} [Field K] {D S : Scheme.{0}}
    (f : D ⟶ S) [LocallyOfFinitePresentation f] (a : Spec (.of K) ⟶ S)
    (x : Fin 2 → (Spec (.of K) ⟶ D)) (hx : ∀ i, x i ≫ f = a)
    (sm : ∀ i, Set.range (x i) ⊆ f.smoothLocus) :
    ∃ (R : Type) (_ : CommRing R) (b : Spec (.of R) ⟶ S) (y : Spec (.of K) ⟶ Spec (.of R))
      (t : Fin 2 → (Spec (.of R) ⟶ D)), Smooth b ∧ y ≫ b = a ∧
      (∀ i, t i ≫ f = b) ∧ ∀ i, y ≫ t i = x i := by
  have hh : Smooth (f.smoothLocus.ι ≫ f) :=
    Stacks.AlgebraicGeometry.smooth_smoothLocus_ι_comp f
  have hrange : ∀ i, Set.range (x i) ⊆ Set.range f.smoothLocus.ι := by
    intro i
    rw [Scheme.Opens.range_ι]
    exact sm i
  have hvx : ∀ i, IsOpenImmersion.lift f.smoothLocus.ι (x i) (hrange i) ≫
      f.smoothLocus.ι = x i :=
    fun i => IsOpenImmersion.lift_fac _ _ _
  have hvxh : ∀ i, IsOpenImmersion.lift f.smoothLocus.ι (x i) (hrange i) ≫
      (f.smoothLocus.ι ≫ f) = a := by
    intro i
    rw [← Category.assoc, hvx i]
    exact hx i
  let pair : Spec (.of K) ⟶
      pullback (f.smoothLocus.ι ≫ f) (f.smoothLocus.ι ≫ f) :=
    pullback.lift _ _ ((hvxh 0).trans (hvxh 1).symm)
  have hfst : pair ≫ pullback.fst (f.smoothLocus.ι ≫ f) (f.smoothLocus.ι ≫ f) =
      IsOpenImmersion.lift f.smoothLocus.ι (x 0) (hrange 0) := pullback.lift_fst ..
  have hsnd : pair ≫ pullback.snd (f.smoothLocus.ι ≫ f) (f.smoothLocus.ι ≫ f) =
      IsOpenImmersion.lift f.smoothLocus.ι (x 1) (hrange 1) := pullback.lift_snd ..
  have hsmooth_fst : Smooth (pullback.fst (f.smoothLocus.ι ≫ f) (f.smoothLocus.ι ≫ f)) := by
    have := hh
    exact inferInstance
  obtain ⟨i, w, hw⟩ := (pullback (f.smoothLocus.ι ≫ f)
    (f.smoothLocus.ι ≫ f)).affineCover.exists_eq (pair (IsLocalRing.closedPoint K))
  obtain ⟨R0, hR0⟩ := Scheme.exists_spec_affineCover_X _ i
  have hchart : IsOpenImmersion ((pullback (f.smoothLocus.ι ≫ f)
    (f.smoothLocus.ι ≫ f)).affineCover.f i) := Scheme.Cover.map_prop _ i
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hrange_pair : Set.range pair ⊆ Set.range ((pullback (f.smoothLocus.ι ≫ f)
      (f.smoothLocus.ι ≫ f)).affineCover.f i) := by
    rintro _ ⟨pt, rfl⟩
    have hpt : pt = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    rw [hpt]
    exact ⟨w, hw⟩
  have := hchart
  let y0 : Spec (.of K) ⟶ (pullback (f.smoothLocus.ι ≫ f)
      (f.smoothLocus.ι ≫ f)).affineCover.X i :=
    IsOpenImmersion.lift _ pair hrange_pair
  have hy0 : y0 ≫ (pullback (f.smoothLocus.ι ≫ f)
      (f.smoothLocus.ι ≫ f)).affineCover.f i = pair := IsOpenImmersion.lift_fac ..
  let e : (pullback (f.smoothLocus.ι ≫ f)
      (f.smoothLocus.ι ≫ f)).affineCover.X i ≅ Spec R0 := eqToIso hR0
  refine ⟨↥R0, inferInstance,
    e.inv ≫ (pullback (f.smoothLocus.ι ≫ f)
        (f.smoothLocus.ι ≫ f)).affineCover.f i ≫
      (pullback.fst (f.smoothLocus.ι ≫ f) (f.smoothLocus.ι ≫ f) ≫
        (f.smoothLocus.ι ≫ f)),
    y0 ≫ e.hom,
    fun j => e.inv ≫ (pullback (f.smoothLocus.ι ≫ f)
        (f.smoothLocus.ι ≫ f)).affineCover.f i ≫
      ![pullback.fst (f.smoothLocus.ι ≫ f) (f.smoothLocus.ι ≫ f),
        pullback.snd (f.smoothLocus.ι ≫ f) (f.smoothLocus.ι ≫ f)] j ≫
      f.smoothLocus.ι,
    ?_, ?_, ?_, ?_⟩
  · have := hh
    have := hsmooth_fst
    exact inferInstance
  · simp [Category.assoc]
    rw [← Category.assoc, hy0, ← Category.assoc, hfst]
    exact hvxh 0
  · intro j
    fin_cases j <;> simp [Category.assoc, pullback.condition]
  · intro j
    fin_cases j
    · simp [Category.assoc]
      rw [← Category.assoc, hy0, ← Category.assoc, hfst]
      exact hvx 0
    · simp [Category.assoc]
      rw [← Category.assoc, hy0, ← Category.assoc, hsnd]
      exact hvx 1

end HodgeAtoms
