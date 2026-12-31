module
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.rigidity_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.fibre_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.degree_one
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
universe u
namespace HodgeAtoms

variable {A : Type u} [CommRing A]

/-- **A coordinate with the right fibres is an isomorphism.** Let `C ⟶ T` be a smooth proper family
of integral curves and `g` a morphism to `ℙ¹_A` under which `0` and `∞` pull back to two sections
of the family. Then `C ⟶ ℙ¹_T` is an isomorphism. -/
theorem isIso_lift_of_isPullback {C T : Scheme.{u}} (π : C ⟶ T) [IsProper π]
    [SmoothOfRelativeDimension 1 π] [GeometricallyIntegral π] (q : T ⟶ Spec (.of A))
    {x0 xi : T ⟶ C} (hx0 : x0 ≫ π = 𝟙 T) (hxi : xi ≫ π = 𝟙 T) (g : C ⟶ projectiveLine A)
    (hg : g ≫ (projectiveLine A ↘ Spec (.of A)) = π ≫ q)
    (h0 : IsPullback x0 q g (polynomialPoint A (RingHom.id A) 0 0))
    (hi : IsPullback xi q g (polynomialPoint A (RingHom.id A) 1 0)) :
    IsIso (pullback.lift g π hg) := by
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  let p := pullback.snd (projectiveLine A ↘ Spec (.of A)) q
  let φ : C ⟶ pullback (projectiveLine A ↘ Spec (.of A)) q := pullback.lift g π hg
  have hφ : φ ≫ p = π := pullback.lift_snd _ _ _
  have hφ' : φ ≫ pullback.fst _ _ = g := pullback.lift_fst _ _ _
  have : IsProper (φ ≫ p) := by rw [hφ]; infer_instance
  have : Flat (φ ≫ p) := by rw [hφ]; infer_instance
  have : LocallyOfFinitePresentation (φ ≫ p) := by rw [hφ]; infer_instance
  refine isIso_of_isIso_geometric_fibres φ p fun K _ _ s => ?_
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (s ≫ q)
  let _ : Algebra A K := ψ.hom.toAlgebra
  have hf : s ≫ q = Spec.map (CommRingCat.ofHom (algebraMap A K)) := hψ.symm
  obtain ⟨e, he, sq⟩ := isPullback_chart_projectiveLine q s hf
  let gK : pullback π s ⟶ projectiveLine K := sq.lift (pullback.fst π s ≫ φ) (pullback.snd π s)
    (by rw [Category.assoc, hφ, pullback.condition])
  have hgK : gK ≫ e = pullback.fst π s ≫ φ := sq.lift_fst _ _ _
  have hgK' : gK ≫ (projectiveLine K ↘ Spec (.of K)) = pullback.snd π s := sq.lift_snd _ _ _
  have hpt (i : Fin 2) (r : A) {x : T ⟶ C} (hx : x ≫ π = 𝟙 T)
      (hxg : x ≫ g = q ≫ polynomialPoint A (RingHom.id A) i r) :
      pullback.lift (s ≫ x) (𝟙 _) (by rw [Category.assoc, hx, Category.comp_id, Category.id_comp]) ≫
        gK = polynomialPoint K (RingHom.id K) i (algebraMap A K r) := by
    apply sq.hom_ext
    · rw [Category.assoc, hgK, pullback.lift_fst_assoc, Category.assoc]
      refine (polynomialPoint_id_comp_chart hf he sq i r (s := x ≫ φ) ?_ ?_).symm
      · rw [Category.assoc, hφ', hxg]
      · exact (Category.assoc _ _ _).trans ((congrArg _ hφ).trans hx)
    · rw [Category.assoc, hgK', pullback.lift_snd, polynomialPoint_id_over]
  have hpt0 := hpt 0 0 hx0 h0.w
  have hpti := hpt 1 0 hxi hi.w
  rw [map_zero] at hpt0 hpti
  have hiso : IsIso gK := by
    have : IsIntegral (pullback π s) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd π s)
    refine isIso_of_isPullback_origin (pullback.snd π s) gK hgK'
      (x := pullback.lift (s ≫ x0) (𝟙 _)
        (by rw [Category.assoc, hx0, Category.comp_id, Category.id_comp])) (b := 𝟙 _)
      (polynomialPoint K (RingHom.id K) 0 0) ?_ ?_
    · have sK := (isPullback_section (IsPullback.of_hasPullback π s) hx0
        (pullback.lift_snd _ _ _) (pullback.lift_fst (s ≫ x0) (𝟙 _)
          (by rw [Category.assoc, hx0, Category.comp_id, Category.id_comp]))).paste_vert h0
      have pK := isPullback_section (isPullback_baseChangeProjection A K)
        (polynomialPoint_id_over (R := A) 0 0) (polynomialPoint_id_over (R := K) 0 0) (by
          have := polynomialPoint_id_baseChange A K 0 0
          rwa [map_zero] at this)
      refine IsPullback.of_bot ?_ ?_ pK
      · have e1 : 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap A K)) = s ≫ q := by
          rw [Category.id_comp, hf]
        have e2 : gK ≫ baseChangeProjection A K = pullback.fst π s ≫ g := by
          rw [← he, ← Category.assoc, hgK, Category.assoc, hφ']
        rw [e1, e2]
        exact sK
      · rw [hpt0, Category.id_comp]
    · rintro ⟨y, hy⟩
      let o : Spec (.of K) := (⊥ : PrimeSpectrum K)
      have e0 := congrArg (fun m : Spec (.of K) ⟶ projectiveLine K => m o) hpt0
      have ei := congrArg (fun m : Spec (.of K) ⟶ projectiveLine K => m o) hpti
      simp only [Scheme.Hom.comp_apply, hy] at e0 ei
      have hm := polynomialPoint_mem_range_polynomialChartι K (RingHom.id K) 1 0 o
      rw [← ei, e0, polynomialPoint_mem_range_polynomialChartι_iff_of_ne K _ (by decide)] at hm
      exact hm (Ideal.zero_mem _)
  have sqφ : IsPullback (pullback.fst π s) gK φ e := by
    refine IsPullback.of_bot ?_ hgK.symm sq
    rw [hgK', hφ]
    exact IsPullback.of_hasPullback π s
  have : IsIso (pullback.snd φ e) := by
    rw [← sqφ.isoPullback_inv_snd]; infer_instance
  rw [← sq.isoPullback_inv_fst]
  exact isIso_snd_comp_of_isIso_snd φ e _

/-- **Uniqueness of the coordinate.** -/
theorem eq_of_isPullback_of_isPullback {C T : Scheme.{u}} (π : C ⟶ T) [IsProper π]
    [SmoothOfRelativeDimension 1 π] [GeometricallyIntegral π] (q : T ⟶ Spec (.of A))
    {x0 x1 xi : T ⟶ C} (hx0 : x0 ≫ π = 𝟙 T) (hx1 : x1 ≫ π = 𝟙 T) (hxi : xi ≫ π = 𝟙 T)
    {g g' : C ⟶ projectiveLine A}
    (hg : g ≫ (projectiveLine A ↘ Spec (.of A)) = π ≫ q)
    (h0 : IsPullback x0 q g (polynomialPoint A (RingHom.id A) 0 0))
    (hi : IsPullback xi q g (polynomialPoint A (RingHom.id A) 1 0))
    (h1 : x1 ≫ g = q ≫ polynomialPoint A (RingHom.id A) 0 1)
    (hg' : g' ≫ (projectiveLine A ↘ Spec (.of A)) = π ≫ q)
    (h0' : IsPullback x0 q g' (polynomialPoint A (RingHom.id A) 0 0))
    (hi' : IsPullback xi q g' (polynomialPoint A (RingHom.id A) 1 0))
    (h1' : x1 ≫ g' = q ≫ polynomialPoint A (RingHom.id A) 0 1) : g = g' := by
  have := isIso_lift_of_isPullback π q hx0 hxi g hg h0 hi
  let φ : C ⟶ pullback (projectiveLine A ↘ Spec (.of A)) q := pullback.lift g π hg
  have : IsIso φ := this
  have hφ : φ ≫ pullback.snd _ _ = π := pullback.lift_snd _ _ _
  have hφ' : φ ≫ pullback.fst _ _ = g := pullback.lift_fst _ _ _
  have hs {x : T ⟶ C} (hx : x ≫ π = 𝟙 T) : (x ≫ φ) ≫ pullback.snd _ _ = 𝟙 T := by
    rw [Category.assoc, hφ, hx]
  have hsq {x : T ⟶ C} {z : Spec (.of A) ⟶ projectiveLine A} (h : IsPullback x q g' z) :
      IsPullback (x ≫ φ) q (inv φ ≫ g') z := by
    have sq1 : IsPullback (x ≫ φ) (𝟙 T) (inv φ) x := IsPullback.of_vert_isIso
      ⟨by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]⟩
    have := sq1.paste_vert h
    rwa [Category.id_comp] at this
  have e := eq_fst_of_isPullback q (s0 := x0 ≫ φ) (s1 := x1 ≫ φ) (si := xi ≫ φ)
    (by rw [Category.assoc, hφ', h0.w]) (hs hx0) (by rw [Category.assoc, hφ', h1]) (hs hx1)
    (by rw [Category.assoc, hφ', hi.w]) (hs hxi) (inv φ ≫ g')
    (by rw [Category.assoc, hg', IsIso.inv_comp_eq, ← Category.assoc, hφ]) (hsq h0') (hsq hi')
    (by rw [Category.assoc, IsIso.hom_inv_id_assoc, h1'])
  rw [← hφ', ← e, IsIso.hom_inv_id_assoc]
end HodgeAtoms
