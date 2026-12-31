module
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.coordinate_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.family_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.rigidity_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.stable_smooth
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
universe u
namespace HodgeAtoms

variable {A : Type u} [CommRing A]

/-- The square of a section carried to a constant point by an isomorphism with the projective
line. -/
theorem isPullback_section_of_iso {C T : Scheme.{u}} {π : C ⟶ T} {q : T ⟶ Spec (.of A)}
    (φ : C ≅ pullback (projectiveLine A ↘ Spec (.of A)) q) (hφ : φ.hom ≫ pullback.snd _ _ = π)
    {x : T ⟶ C} (hx : x ≫ π = 𝟙 T) {z : Spec (.of A) ⟶ projectiveLine A}
    (hz : z ≫ (projectiveLine A ↘ Spec (.of A)) = 𝟙 _)
    (h : x ≫ φ.hom ≫ pullback.fst _ _ = q ≫ z) :
    IsPullback x q (φ.hom ≫ pullback.fst _ _) z := by
  have s1 := isPullback_section (IsPullback.of_hasPullback (projectiveLine A ↘ Spec (.of A)) q) hz
    (x' := x ≫ φ.hom) (by rw [Category.assoc, hφ, hx]) (by rw [Category.assoc, h])
  have s2 : IsPullback x (𝟙 T) φ.hom (x ≫ φ.hom) :=
    IsPullback.of_vert_isIso ⟨by rw [Category.id_comp]⟩
  have s3 := s2.paste_vert s1
  rwa [Category.id_comp] at s3

/-- **Existence.** A smooth three-pointed family of genus zero is isomorphic to the projective
line, with the markings going to zero, one and infinity. -/
theorem exists_iso_projectiveLine {T : Scheme.{u}} (C : PointedPrestableFamily T 3)
    (hG : Stack.GenusZero C.toBase) [Smooth C.toBase] (q : T ⟶ Spec (.of A)) :
    ∃ φ : C.total ≅ pullback (projectiveLine A ↘ Spec (.of A)) q,
      φ.hom ≫ pullback.snd _ _ = C.toBase ∧
      C.marking 0 ≫ φ.hom ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) 0 0 ∧
      C.marking 1 ≫ φ.hom ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) 0 1 ∧
      C.marking 2 ≫ φ.hom ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) 1 0 := by
  have := smoothOfRelativeDimension_one_of_prestableFamily C.toBase
  obtain ⟨g, hg, h0, hi, h1⟩ := exists_coordinate C.toBase hG q (C.marking_comp_toBase 0)
    (C.marking_comp_toBase 1) (C.marking_comp_toBase 2)
    (C.pairwise_disjoint_range (by decide)) (C.pairwise_disjoint_range (by decide))
    (C.pairwise_disjoint_range (by decide))
  have := isIso_lift_of_isPullback C.toBase q (C.marking_comp_toBase 0)
    (C.marking_comp_toBase 2) g hg h0 hi
  refine ⟨asIso (pullback.lift g C.toBase hg), pullback.lift_snd _ _ _, ?_, ?_, ?_⟩
  · rw [asIso_hom, pullback.lift_fst, h0.w]
  · rw [asIso_hom, pullback.lift_fst, h1]
  · rw [asIso_hom, pullback.lift_fst, hi.w]

/-- **Compatibility with base change.** The isomorphisms with the projective line of a smooth
three-pointed family and of its base change agree. -/
theorem iso_projectiveLine_base_change {T T' : Scheme.{u}} (C : PointedPrestableFamily T 3)
    [Smooth C.toBase] (q : T ⟶ Spec (.of A)) (a : T' ⟶ T) {q' : T' ⟶ Spec (.of A)}
    (hq : a ≫ q = q') (φ : C.total ≅ pullback (projectiveLine A ↘ Spec (.of A)) q)
    (hφ : φ.hom ≫ pullback.snd _ _ = C.toBase)
    (h0 : C.marking 0 ≫ φ.hom ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) 0 0)
    (h1 : C.marking 1 ≫ φ.hom ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) 0 1)
    (hi : C.marking 2 ≫ φ.hom ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) 1 0)
    (φ' : (C.pullback a).total ≅ pullback (projectiveLine A ↘ Spec (.of A)) q')
    (hφ' : φ'.hom ≫ pullback.snd _ _ = (C.pullback a).toBase)
    (h0' : (C.pullback a).marking 0 ≫ φ'.hom ≫ pullback.fst _ _ =
      q' ≫ polynomialPoint A (RingHom.id A) 0 0)
    (h1' : (C.pullback a).marking 1 ≫ φ'.hom ≫ pullback.fst _ _ =
      q' ≫ polynomialPoint A (RingHom.id A) 0 1)
    (hi' : (C.pullback a).marking 2 ≫ φ'.hom ≫ pullback.fst _ _ =
      q' ≫ polynomialPoint A (RingHom.id A) 1 0)
    (e₁ : (projectiveLine A ↘ Spec (.of A)) ≫ 𝟙 _ = 𝟙 _ ≫ (projectiveLine A ↘ Spec (.of A)))
    (e₂ : q' ≫ 𝟙 _ = a ≫ q) :
    φ'.hom ≫ pullback.map (projectiveLine A ↘ Spec (.of A)) q' (projectiveLine A ↘ Spec (.of A)) q
        (𝟙 _) a (𝟙 _) e₁ e₂ = pullback.fst C.toBase a ≫ φ.hom := by
  subst hq
  have : Smooth (C.pullback a).toBase := inferInstanceAs (Smooth (pullback.snd C.toBase a))
  have := smoothOfRelativeDimension_one_of_prestableFamily (C.pullback a).toBase
  -- the projection to the family, with the total space of the pulled-back family as source
  obtain ⟨j, hj, hsq, hm⟩ : ∃ j : (C.pullback a).total ⟶ C.total, j = pullback.fst C.toBase a ∧
      j ≫ C.toBase = (C.pullback a).toBase ≫ a ∧
      ∀ i, IsPullback ((C.pullback a).marking i) a j (C.marking i) :=
    ⟨pullback.fst C.toBase a, rfl, pullback.condition, C.isPullback_pullback_marking a⟩
  have key : φ'.hom ≫ pullback.fst _ _ = j ≫ φ.hom ≫ pullback.fst _ _ := by
    refine eq_of_isPullback_of_isPullback (C.pullback a).toBase (a ≫ q)
      ((C.pullback a).marking_comp_toBase 0) ((C.pullback a).marking_comp_toBase 1)
      ((C.pullback a).marking_comp_toBase 2) ?_
      (isPullback_section_of_iso φ' hφ' ((C.pullback a).marking_comp_toBase 0)
        (polynomialPoint_id_over 0 0) h0')
      (isPullback_section_of_iso φ' hφ' ((C.pullback a).marking_comp_toBase 2)
        (polynomialPoint_id_over 1 0) hi') h1' ?_
      ((hm 0).paste_vert (isPullback_section_of_iso φ hφ (C.marking_comp_toBase 0)
        (polynomialPoint_id_over 0 0) h0))
      ((hm 2).paste_vert (isPullback_section_of_iso φ hφ (C.marking_comp_toBase 2)
        (polynomialPoint_id_over 1 0) hi)) ?_
    · rw [Category.assoc, pullback.condition, ← Category.assoc, hφ']
    · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc φ.hom, hφ,
        ← Category.assoc, hsq, Category.assoc]
    · rw [← Category.assoc, (hm 1).w, Category.assoc, h1, Category.assoc]
  refine Eq.trans ?_ (congrArg (· ≫ φ.hom) hj)
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.comp_id, key]
  · rw [Category.assoc, Category.assoc, pullback.lift_snd, hφ, hsq, ← Category.assoc, hφ']

/-- **Uniqueness.** Two isomorphisms of a smooth three-pointed family with the projective line
over the base that carry the markings to zero, one and infinity are equal. -/
theorem iso_projectiveLine_unique {T : Scheme.{u}} (C : PointedPrestableFamily T 3)
    [Smooth C.toBase] (q : T ⟶ Spec (.of A))
    (φ φ' : C.total ≅ pullback (projectiveLine A ↘ Spec (.of A)) q)
    (hφ : φ.hom ≫ pullback.snd _ _ = C.toBase)
    (h0 : C.marking 0 ≫ φ.hom ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) 0 0)
    (h1 : C.marking 1 ≫ φ.hom ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) 0 1)
    (hi : C.marking 2 ≫ φ.hom ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) 1 0)
    (hφ' : φ'.hom ≫ pullback.snd _ _ = C.toBase)
    (h0' : C.marking 0 ≫ φ'.hom ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) 0 0)
    (h1' : C.marking 1 ≫ φ'.hom ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) 0 1)
    (hi' : C.marking 2 ≫ φ'.hom ≫ pullback.fst _ _ = q ≫ polynomialPoint A (RingHom.id A) 1 0) :
    φ = φ' := by
  have := smoothOfRelativeDimension_one_of_prestableFamily C.toBase
  have hz (i : Fin 2) (r : A) := polynomialPoint_id_over (R := A) i r
  have hg (ψ : C.total ≅ pullback (projectiveLine A ↘ Spec (.of A)) q)
      (hψ : ψ.hom ≫ pullback.snd _ _ = C.toBase) :
      (ψ.hom ≫ pullback.fst _ _) ≫ (projectiveLine A ↘ Spec (.of A)) = C.toBase ≫ q := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hψ]
  refine Iso.ext (pullback.hom_ext ?_ (hφ.trans hφ'.symm))
  exact eq_of_isPullback_of_isPullback C.toBase q (C.marking_comp_toBase 0)
    (C.marking_comp_toBase 1) (C.marking_comp_toBase 2) (hg φ hφ)
    (isPullback_section_of_iso φ hφ (C.marking_comp_toBase 0) (hz 0 0) h0)
    (isPullback_section_of_iso φ hφ (C.marking_comp_toBase 2) (hz 1 0) hi) h1 (hg φ' hφ')
    (isPullback_section_of_iso φ' hφ' (C.marking_comp_toBase 0) (hz 0 0) h0')
    (isPullback_section_of_iso φ' hφ' (C.marking_comp_toBase 2) (hz 1 0) hi') h1'

end HodgeAtoms
