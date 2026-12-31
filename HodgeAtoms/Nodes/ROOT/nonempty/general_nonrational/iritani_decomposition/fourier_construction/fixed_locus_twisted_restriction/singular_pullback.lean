module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_single
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.NoDeformations.LocalTriviality
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover
import TauCeti.AlgebraicGeometry.Pullback.Carrier

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry (sectionLift sectionLift_fst isPullback_sectionLift)
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Pull back a singular section together with its punctured family over
an affine change of base, keeping the actual pullback of the puncture. -/
theorem bigJFixed_singular_pullback {A R : Type} [CommRing A] [CommRing R]
    {D C : Scheme.{0}} [C.Over (Spec (.of A))] [PrestableFamily (C ↘ Spec (.of A))]
    (s : Spec (.of A) ⟶ (C.singularLocus A).subscheme)
    (hs : s ≫ (C.singularLocus A).subschemeι ≫ (C ↘ Spec (.of A)) = 𝟙 _)
    (j : D ⟶ C) [IsOpenImmersion j] [QuasiCompact j]
    (hj : Set.range j = (Set.range (s ≫ (C.singularLocus A).subschemeι))ᶜ)
    (b : Spec (.of R) ⟶ Spec (.of A)) :
    let π := (C ↘ Spec (.of A))
    let f := j ≫ π
    ∃ (Y : Scheme.{0}) (_ : Y.Over (Spec (.of R))) (_ : PrestableFamily (Y ↘ Spec (.of R)))
      (p : Y ⟶ C) (t : Spec (.of R) ⟶ (Y.singularLocus R).subscheme)
      (k : pullback f b ⟶ Y),
      let q := (Y ↘ Spec (.of R))
      let τ := t ≫ (Y.singularLocus R).subschemeι
      IsPullback p q π b ∧ τ ≫ p = b ≫ s ≫ (C.singularLocus A).subschemeι ∧
      τ ≫ q = 𝟙 _ ∧ (∀ y, τ y ∉ q.smoothLocus) ∧
      IsOpenImmersion k ∧ QuasiCompact k ∧ Set.range k = (Set.range τ)ᶜ ∧
      k ≫ q = pullback.snd f b ∧ Stacks.AlgebraicGeometry.FinitePresentation (k ≫ q) ∧
      GeometricallyReduced (k ≫ q) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective b
  letI : Algebra A R := φ.hom.toAlgebra
  have hb : b = Spec.map (CommRingCat.ofHom (algebraMap A R)) := by
    rw [← hφ, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  intro π f
  have sec : (s ≫ (C.singularLocus A).subschemeι) ≫ π = 𝟙 _ :=
    (Category.assoc _ _ _).trans hs
  let Y := pullback b π
  let p : Y ⟶ C := pullback.snd b π
  let q : Y ⟶ Spec (.of R) := pullback.fst b π
  have pb : IsPullback p q π b := (IsPullback.of_hasPullback b π).flip
  letI : Y.Over (Spec (.of R)) := ⟨q⟩
  have hp : PrestableFamily q :=
    MorphismProperty.of_isPullback (P := @PrestableFamily) pb inferInstance
  haveI : PrestableFamily (Y ↘ Spec (.of R)) := hp
  have pb' : IsPullback p q π (Spec.map (CommRingCat.ofHom (algebraMap A R))) := by
    rw [← hb]; exact pb
  have zpb := Scheme.isPullback_singularLocus_subschemeι
    (R := A) (R' := R) (X := C) (X' := Y) pb'
  let t0 := sectionLift b π (s ≫ (C.singularLocus A).subschemeι) sec
  have sq : IsPullback t0 b p (s ≫ (C.singularLocus A).subschemeι) :=
    isPullback_sectionLift b π _ sec
  have tq : t0 ≫ q = 𝟙 _ := sectionLift_fst ..
  let t : Spec (.of R) ⟶ (Y.singularLocus R).subscheme :=
    zpb.lift t0 (b ≫ s) (by rw [sq.w, Category.assoc])
  have zt : t ≫ (Y.singularLocus R).subschemeι = t0 := zpb.lift_fst ..
  let τ : Spec (.of R) ⟶ Y := t ≫ (Y.singularLocus R).subschemeι
  have hτ : τ = t0 := zt
  have sing : ∀ y, τ y ∉ q.smoothLocus := by
    intro y
    apply (Y.mem_support_singularLocus_iff_notMem_smoothLocus (R := R) (τ y)).mp
    change τ y ∈ ((Y.singularLocus R).support : Set Y)
    rw [← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨t y, rfl⟩
  let k : pullback f b ⟶ Y :=
    pullback.lift (pullback.snd f b) (pullback.fst f b ≫ j)
      (by rw [Category.assoc]; exact pullback.condition.symm)
  have kf : k ≫ p = pullback.fst f b ≫ j := pullback.lift_snd ..
  have kq : k ≫ q = pullback.snd f b := pullback.lift_fst ..
  have skB : IsPullback (pullback.fst f b) (pullback.snd f b) f b :=
    IsPullback.of_hasPullback f b
  have skB' : IsPullback (pullback.fst f b) (k ≫ q) (j ≫ π) b := by
    rw [kq]; exact skB
  have sk : IsPullback k (pullback.fst f b) p j :=
    (IsPullback.of_bot (v₁₁ := k) (v₁₂ := j) skB' kf.symm pb).flip
  haveI hopen : IsOpenImmersion k :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sk.flip inferInstance
  haveI hqc : QuasiCompact k :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) sk.flip inferInstance
  have ran : Set.range k = (Set.range τ)ᶜ := by
    rw [Scheme.Pullback.range_fst_of_isPullback sk, hj, Set.preimage_compl,
      ← Scheme.Pullback.range_fst_of_isPullback sq, hτ]
  haveI hredq : GeometricallyReduced q :=
    hp.atWorstNodalOfRelativeDimensionOne.geometricallyReduced
  have hred : GeometricallyReduced (k ≫ q) :=
    Stacks.AlgebraicGeometry.geometricallyReduced_comp_etale k q
  have hfp : Stacks.AlgebraicGeometry.FinitePresentation (k ≫ q) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  refine ⟨Y, ⟨q⟩, hp, p, t, k, pb, ?_, ?_, sing, hopen, hqc, ran, kq, hfp, hred⟩
  · rw [zt, sq.w]
  · rw [zt]; exact tq

end HodgeAtoms
