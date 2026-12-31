module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.standard_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_three_point_family_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.big_n_eval_agree.degree_zero_family_map_factors_through_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
public section
open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- The curve of a three-pointed stable map of degree zero is smooth over the base. -/
theorem smooth_curve_of_degree_zero_three_pointed (Y : SmoothProjectiveComplexVariety)
    [(degreeStableMapProperty Y 3 0).IsClosedUnderMapObj] (T : Over (Spec (.of ℂ)))
    (ξ : (degreeStableMapProperty Y 3 0).fullsubcategory.obj ⟨op T⟩) :
    Smooth ξ.obj.of.obj.curve.toBase := by
  obtain ⟨y, hy, hmap⟩ := degreeZeroFamilyMapFactorsThroughBase Y 3 T ξ.obj
    (degreeStableMapProperty_degree ξ.property)
  have hconst : ∀ (F : PrestableMap (pullback.snd Y.structureMap T.hom) 3)
      (σ : T.left ⟶ pullback Y.structureMap T.hom)
      (hσ : σ ≫ pullback.snd Y.structureMap T.hom = 𝟙 T.left),
      F.map = F.curve.toBase ≫ σ → F = PrestableMap.const F.curve σ hσ := by
    rintro ⟨curve, map, w⟩ σ hσ hmapF
    have h2 : map = curve.toBase ≫ σ := hmapF
    simp only [h2]
    rfl
  have hstable : (ξ.obj.of.obj).IsStableMap :=
    stableMapObjectProperty_prop_iff.mp (degreeStableMapProperty_stable ξ.property)
  rw [hconst ξ.obj.of.obj _ (pullback.lift_snd _ _ _) hmap] at hstable
  exact degreeZero_threePoint_family_smooth _ ξ.obj.of.property
    ((PrestableMap.isStableMap_const_iff _ _ _).mp hstable)

set_option backward.isDefEq.respectTransparency false in
/-- The curves of three-pointed stable maps of degree zero have coordinates to the projective
line, unique with the markings at zero, one and infinity; these are compatible with morphisms and
with pullback, and make each curve the pullback of the projective line. -/
theorem exists_coordinate_of_degree_zero_three_pointed (Y : SmoothProjectiveComplexVariety)
    [(degreeStableMapProperty Y 3 0).IsClosedUnderMapObj] :
    let M := (degreeStableMapProperty Y 3 0).fullsubcategory.comp catULift.{1}
    let S : Scheme.{0} := Spec (.of ℂ)
    let z : Fin 3 → (S ⟶ projectiveLine ℂ) :=
      ![projectiveLine.polynomialPoint ℂ (RingHom.id ℂ) 0 0,
        projectiveLine.polynomialPoint ℂ (RingHom.id ℂ) 0 1, projectiveLine.infinitySection ℂ]
    ∃ c : ∀ (T : Over S) (ξ : M.obj ⟨op T⟩), ξ.obj.of.obj.curve.total ⟶ projectiveLine ℂ,
      (∀ T ξ, IsPullback (c T ξ) ξ.obj.of.obj.curve.toBase (projectiveLine ℂ ↘ S) T.hom) ∧
      (∀ T (ξ η : M.obj ⟨op T⟩) (φ : ξ ⟶ η),
        φ.down.hom.iso.hom.hom.curve.hom ≫ c T η = c T ξ) ∧
      (∀ {T T' : Over S} (f : T' ⟶ T) (ξ : M.obj ⟨op T⟩),
        c T' ((M.map f.op.toLoc).toFunctor.obj ξ) =
          pullback.fst ξ.obj.of.obj.curve.toBase f.left ≫ c T ξ) ∧
      (∀ T (ξ : M.obj ⟨op T⟩) (i : Fin 3),
        ξ.obj.of.obj.curve.marking i ≫ c T ξ = T.hom ≫ z i) := by
  intro M S z
  have hsm (T : Over S) (ξ : M.obj ⟨op T⟩) : Smooth ξ.obj.of.obj.curve.toBase :=
    smooth_curve_of_degree_zero_three_pointed Y T ξ
  have hex (T : Over S) (ξ : M.obj ⟨op T⟩) := by
    have := hsm T ξ
    exact exists_iso_projectiveLine (A := ℂ) ξ.obj.of.obj.curve ξ.obj.of.property T.hom
  choose φ hφ h0 h1 h2 using hex
  refine ⟨fun T ξ => (φ T ξ).hom ≫ pullback.fst _ _, fun T ξ => ?_, fun T ξ η u => ?_,
    fun {T T'} f ξ => ?_, fun T ξ i => ?_⟩
  · exact IsPullback.of_iso_pullback ⟨by rw [Category.assoc, pullback.condition,
      ← Category.assoc, hφ]⟩ (φ T ξ) rfl (hφ T ξ)
  · have := hsm T ξ
    have k1 : u.down.hom.iso.hom.hom.curve.hom ≫ u.down.hom.iso.inv.hom.curve.hom = 𝟙 _ := by
      have h := congrArg (fun f => f.hom.curve.hom) (Iso.hom_inv_id u.down.hom.iso)
      simpa only [ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
        PointedPrestableFamily.comp_hom, ObjectProperty.FullSubcategory.id_hom,
        PrestableMap.id_curve, PointedPrestableFamily.id_hom] using h
    have k2 : u.down.hom.iso.inv.hom.curve.hom ≫ u.down.hom.iso.hom.hom.curve.hom = 𝟙 _ := by
      have h := congrArg (fun f => f.hom.curve.hom) (Iso.inv_hom_id u.down.hom.iso)
      simpa only [ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
        PointedPrestableFamily.comp_hom, ObjectProperty.FullSubcategory.id_hom,
        PrestableMap.id_curve, PointedPrestableFamily.id_hom] using h
    have kb : u.down.hom.iso.hom.hom.curve.hom ≫ η.obj.of.obj.curve.toBase =
        ξ.obj.of.obj.curve.toBase := u.down.hom.iso.hom.hom.curve.hom_comp_toBase
    have km (i : Fin 3) : ξ.obj.of.obj.curve.marking i ≫ u.down.hom.iso.hom.hom.curve.hom =
        η.obj.of.obj.curve.marking i := u.down.hom.iso.hom.hom.curve.marking_comp_hom i
    let e : ξ.obj.of.obj.curve.total ≅ η.obj.of.obj.curve.total := ⟨_, _, k1, k2⟩
    have he : e.hom = u.down.hom.iso.hom.hom.curve.hom := rfl
    have key := iso_projectiveLine_unique ξ.obj.of.obj.curve T.hom (e ≪≫ φ T η) (φ T ξ)
      (by rw [Iso.trans_hom, Category.assoc, hφ, he, kb])
      (by rw [Iso.trans_hom, Category.assoc, he, reassoc_of% (km 0), h0])
      (by rw [Iso.trans_hom, Category.assoc, he, reassoc_of% (km 1), h1])
      (by rw [Iso.trans_hom, Category.assoc, he, reassoc_of% (km 2), h2])
      (hφ T ξ) (h0 T ξ) (h1 T ξ) (h2 T ξ)
    rw [← he, ← Category.assoc, ← Iso.trans_hom, key]
  · have := hsm T ξ
    let ξ' := (M.map f.op.toLoc).toFunctor.obj ξ
    have key := iso_projectiveLine_base_change ξ.obj.of.obj.curve T.hom f.left (Over.w f)
      (φ T ξ) (hφ T ξ) (h0 T ξ) (h1 T ξ) (h2 T ξ)
      (φ T' ξ') (hφ T' ξ') (h0 T' ξ') (h1 T' ξ') (h2 T' ξ') (by simp) (by simp [Over.w f])
    have key' := congrArg (· ≫ pullback.fst _ _) key
    simp only [pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id] at key'
    exact key'
  · rw [show ξ.obj.of.obj.curve.marking i ≫ (φ T ξ).hom ≫ pullback.fst _ _ = T.hom ≫ z i from ?_]
    fin_cases i
    · exact h0 T ξ
    · exact h1 T ξ
    · exact (h2 T ξ).trans (congrArg (T.hom ≫ ·) (projectiveLine.polynomialPoint_zero ℂ))

end HodgeAtoms.Stack
