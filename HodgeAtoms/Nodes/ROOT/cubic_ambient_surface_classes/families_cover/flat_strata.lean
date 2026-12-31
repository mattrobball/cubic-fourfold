module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_family
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.flat_cover
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.integral_fiber_dimension_locus
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.rational_point_integral_fiber_dimension

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- A fixed closed incidence over a finite-type base has finitely many smooth integral
strata on which its base change is flat with integral two-dimensional complex fibers. -/
@[blueprint "cubic_generator_incidence_flat_strata"]
theorem cubicGeneratorIncidence_flatStrata {T W : Scheme.{0}}
    (q : T ⟶ «def.parameter_space_of_cubics».2.1.toScheme)
    (i : W ⟶ pullback q «def.parameter_space_of_cubics».2.2.2) [IsClosedImmersion i]
    (hp : LocallyOfFiniteType (q ≫ «def.parameter_space_of_cubics».2.1.ι ≫
      «def.parameter_space_of_cubics».1.hom))
    (hq : QuasiCompact (q ≫ «def.parameter_space_of_cubics».2.1.ι ≫
      «def.parameter_space_of_cubics».1.hom))
    (hf : IsProper (i ≫ pullback.fst q «def.parameter_space_of_cubics».2.2.2))
    (hfp : LocallyOfFinitePresentation (i ≫ pullback.fst q «def.parameter_space_of_cubics».2.2.2)) :
    let C := «def.parameter_space_of_cubics»
    let p := C.2.1.ι ≫ C.1.hom
    let π := C.2.2.2
    let f := i ≫ pullback.fst q π
    ∃ (n : ℕ) (F : Fin n → CubicSurfaceFamily)
      (r : ∀ k, (F k).T ⟶ T) (v : ∀ k, (F k).W ⟶ W),
      (∀ k, IsImmersion (r k) ∧ (F k).toB = r k ≫ q ∧
        IsPullback (v k) ((F k).i ≫ pullback.fst (F k).toB π) f (r k) ∧
        v k ≫ i ≫ pullback.snd q π = (F k).i ≫ pullback.snd (F k).toB π) ∧
      ∀ t : Spec (.of ℂ) ⟶ T, t ≫ q ≫ p = 𝟙 _ →
        IsIntegral (pullback f t) → topologicalKrullDim ↥(pullback f t) = 2 →
          ∃ (k : Fin n) (s : Spec (.of ℂ) ⟶ (F k).T), s ≫ r k = t := by
  classical
  dsimp only
  let C := «def.parameter_space_of_cubics»
  let p := C.2.1.ι ≫ C.1.hom
  let π := C.2.2.2
  let f := i ≫ pullback.fst q π
  have : IsProper f := hf
  have : LocallyOfFinitePresentation f := hfp
  have : LocallyOfFiniteType (q ≫ p) := hp
  have : QuasiCompact (q ≫ p) := hq
  obtain ⟨n, S, r, hr, hcover⟩ := finiteSmoothIntegralFlatCover (q ≫ p) f
  let g (k : Fin n) := pullback.snd f (r k)
  have hLoci (k : Fin n) : ∃ U : (S k).Opens,
      ∀ t : Spec (.of ℂ) ⟶ S k, t ≫ (r k ≫ q ≫ p) = 𝟙 _ →
        (Set.range t ⊆ U ↔
          IsIntegral (pullback (g k) t) ∧ topologicalKrullDim ↥(pullback (g k) t) = 2) := by
    have := (hr k).2.2.2.2
    have : IsProper (g k) := by dsimp [g]; infer_instance
    have : LocallyOfFinitePresentation (g k) := by dsimp [g]; infer_instance
    refine ⟨⟨_, properFlat_integralFiberDimension_locus (g k) 2⟩, ?_⟩
    intro t ht
    let x := IsLocalRing.closedPoint ℂ
    have hRange : Set.range t = {t x} :=
      Set.range_eq_singleton (f := ⇑t) (fun y ↦ congrArg (⇑t) (Subsingleton.elim y x))
    rw [hRange, Set.singleton_subset_iff]
    exact rationalPoint_integralFiberDimension_iff (r k ≫ q ≫ p) (g k) t ht 2
  choose U hU using hLoci
  let J := {k : Fin n // Nonempty (U k)}
  let e := (Finite.equivFin J).symm
  let V (k : J) := (U k.val).toScheme
  let R (k : J) : V k ⟶ T := (U k.val).ι ≫ r k.val
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace (q ≫ p)
  have : IsNoetherian T := { __ := LocallyOfFiniteType.isLocallyNoetherian (q ≫ p) }
  have hR (k : J) : IsImmersion (R k) := by
    have := (hr k.val).2.2.2.1
    dsimp [R]
    infer_instance
  have hCart {D A : Scheme.{0}} (r' : A ⟶ T) (s : D ⟶ A) :
      let g' := pullback.snd f r'
      IsPullback (pullback.fst g' s ≫ pullback.fst f r') (pullback.snd g' s) f (s ≫ r') :=
    (IsPullback.of_hasPullback (pullback.snd f r') s).paste_horiz (IsPullback.of_hasPullback f r')
  have hCompare {Y Z : Scheme.{0}} (a : Y ≅ Z) :
      (IsIntegral Y ∧ topologicalKrullDim ↥Y = 2) ↔
      (IsIntegral Z ∧ topologicalKrullDim ↥Z = 2) := by
    rw [a.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _]
    constructor
    · rintro ⟨h, hd⟩
      exact ⟨IsIntegral.of_isIso a.hom, hd⟩
    · rintro ⟨h, hd⟩
      exact ⟨IsIntegral.of_isIso a.inv, hd⟩
  let j (k : J) : pullback f (R k) ⟶ pullback (R k ≫ q) π :=
    pullback.lift (pullback.snd f (R k)) (pullback.fst f (R k) ≫ i ≫ pullback.snd q π)
      (by
        calc
          pullback.snd f (R k) ≫ (R k ≫ q) =
              pullback.fst f (R k) ≫ f ≫ q := by
                rw [← Category.assoc, ← pullback.condition (f := f), Category.assoc]
          _ = _ := by simp only [f, Category.assoc, pullback.condition])
  have hj (k : J) : j k ≫ pullback.fst (R k ≫ q) π = pullback.snd f (R k) :=
    pullback.lift_fst _ _ _
  have hπ (k : J) : j k ≫ pullback.snd (R k ≫ q) π =
      pullback.fst f (R k) ≫ i ≫ pullback.snd q π :=
    pullback.lift_snd _ _ _
  have hClosed (k : J) : IsClosedImmersion (j k) := by
    let a : pullback (R k ≫ q) π ⟶ pullback q π :=
      pullback.lift (pullback.fst (R k ≫ q) π ≫ R k) (pullback.snd (R k ≫ q) π)
        (by simpa only [Category.assoc] using pullback.condition (f := R k ≫ q) (g := π))
    have ha : a ≫ pullback.fst q π = pullback.fst (R k ≫ q) π ≫ R k :=
      pullback.lift_fst _ _ _
    have has : a ≫ pullback.snd q π = pullback.snd (R k ≫ q) π :=
      pullback.lift_snd _ _ _
    have hpa : IsPullback a (pullback.fst (R k ≫ q) π) (pullback.fst q π) (R k) := by
      refine IsPullback.of_right ?_ ha (IsPullback.of_hasPullback q π).flip
      rw [has]
      exact (IsPullback.of_hasPullback (R k ≫ q) π).flip
    have hpb : IsPullback (pullback.fst f (R k)) (j k) i a := by
      refine IsPullback.of_bot ?_ ?_ hpa
      · simpa only [hj] using IsPullback.of_hasPullback f (R k)
      · apply pullback.hom_ext
        · change (_ ≫ i) ≫ pullback.fst q π = (j k ≫ a) ≫ pullback.fst q π
          rw [Category.assoc, Category.assoc, ha, ← Category.assoc (j k), hj]
          exact pullback.condition
        · change (_ ≫ i) ≫ pullback.snd q π = (j k ≫ a) ≫ pullback.snd q π
          rw [Category.assoc, Category.assoc, has, hπ]
    exact MorphismProperty.of_isPullback hpb inferInstance
  let F (k : J) : CubicSurfaceFamily := {
    T := V k
    toB := R k ≫ q
    W := pullback f (R k)
    i := j k
    isIntegral_T := by
      have := (hr k.val).1
      have := k.property
      exact isIntegral_of_isOpenImmersion (U k.val).ι
    smooth_T := by
      have := (hr k.val).2.1
      simp only [R, Category.assoc]
      infer_instance
    quasiCompact_T := by
      have := hR k
      have : TopologicalSpace.NoetherianSpace (V k) := (R k).isEmbedding.isInducing.noetherianSpace
      infer_instance
    isClosedImmersion_i := hClosed k
    flat := by
      rw [hj]
      have := (hr k.val).2.2.2.2
      have h := hCart (r k.val) (U k.val).ι
      rw [← h.isoPullback_inv_snd]
      infer_instance
    fiber_integral := by
      intro t ht
      rw [hj]
      have hGood := (hU k.val (t ≫ (U k.val).ι)
        (by simpa only [R, Category.assoc] using ht)).mp (by
          rw [← Scheme.Opens.range_ι]
          change Set.range ((U k.val).ι ∘ t) ⊆ _
          exact Set.range_comp_subset_range _ _)
      apply (hCompare (hCart (R k) t).isoPullback).mpr
      rw [show t ≫ R k = (t ≫ (U k.val).ι) ≫ r k.val from (Category.assoc _ _ _).symm]
      exact (hCompare (hCart (r k.val) (t ≫ (U k.val).ι)).isoPullback).mp hGood }
  refine ⟨_, F ∘ e, fun k ↦ R (e k), fun k ↦ pullback.fst f (R (e k)), ?_, ?_⟩
  · intro k
    refine ⟨hR (e k), rfl, ?_, (hπ (e k)).symm⟩
    change IsPullback (pullback.fst f (R (e k))) (j (e k) ≫ pullback.fst (R (e k) ≫ q) π)
      f (R (e k))
    rw [hj]
    exact IsPullback.of_hasPullback _ _
  · intro t ht hi hd
    obtain ⟨k, s, hs⟩ := hcover t ht
    have hcs : s ≫ (r k ≫ q ≫ p) = 𝟙 _ := by rwa [← Category.assoc, hs]
    have hg := (hCompare (hCart (r k) s).isoPullback).mpr (by
      subst t
      exact ⟨hi, hd⟩)
    have hsu := (hU k s hcs).mpr hg
    have hsu' : Set.range s ⊆ Set.range (U k).ι := by simpa using hsu
    let k' : J := ⟨k, ⟨⟨s (IsLocalRing.closedPoint ℂ), hsu (Set.mem_range_self _)⟩⟩⟩
    refine ⟨e.symm k', ?_⟩
    change ∃ l : Spec (.of ℂ) ⟶ V (e (e.symm k')), l ≫ R (e (e.symm k')) = t
    rw [e.apply_symm_apply]
    exact ⟨IsOpenImmersion.lift (U k).ι s hsu', by
      change IsOpenImmersion.lift (U k).ι s hsu' ≫ ((U k).ι ≫ r k) = t
      rw [← Category.assoc, IsOpenImmersion.lift_fac, hs]⟩

end HodgeAtoms
