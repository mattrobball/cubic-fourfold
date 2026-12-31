module
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.coordinate_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.family_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.ideal_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.rigidity_over_base
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
universe u
namespace HodgeAtoms

variable {A : Type u} [CommRing A]

/-- The test for a section to be the pullback of a section of the target may be made in the
ambient family when the family is a base change of it along a monomorphism. -/
theorem isPullback_section_iff_of_isPullback {C C' T T' Y S : Scheme.{u}} {π : C ⟶ T}
    {π' : C' ⟶ T'} {j : C' ⟶ C} {k : T' ⟶ T} (sq : IsPullback j π' π k) [Mono j] {q : T ⟶ S}
    {p : Y ⟶ S} {g : C' ⟶ Y} (hg : g ≫ p = π' ≫ k ≫ q) {x : T ⟶ C} {x' : T' ⟶ C'}
    (hx' : x' ≫ π' = 𝟙 T') (h : x' ≫ j = k ≫ x) {z : S ⟶ Y} (hz : z ≫ p = 𝟙 S) :
    IsPullback x' (k ≫ q) g z ↔ ∀ (Z : Scheme.{u}) (a : Z ⟶ C'),
      a ≫ g = a ≫ j ≫ π ≫ q ≫ z ↔ a ≫ j = a ≫ j ≫ π ≫ x := by
  rw [isPullback_section_iff hg hx' hz]
  refine forall_congr' fun Z => forall_congr' fun a => ?_
  have e1 : a ≫ π' ≫ (k ≫ q) ≫ z = a ≫ j ≫ π ≫ q ≫ z := by
    rw [Category.assoc k, ← sq.w_assoc]
  have e2 : a = a ≫ π' ≫ x' ↔ a ≫ j = a ≫ j ≫ π ≫ x := by
    rw [← cancel_mono j, Category.assoc, Category.assoc, h, ← sq.w_assoc]
  rw [e1, e2]

/-- **Local existence of the coordinate.** -/
theorem exists_open_coordinate {C T : Scheme.{u}} (π : C ⟶ T) [PrestableFamily π]
    [SmoothOfRelativeDimension 1 π] (hG : Stack.GenusZero π) (q : T ⟶ Spec (.of A))
    {x0 x1 xi : T ⟶ C} (hx0 : x0 ≫ π = 𝟙 T) (hx1 : x1 ≫ π = 𝟙 T) (hxi : xi ≫ π = 𝟙 T)
    (h0i : Disjoint (Set.range x0) (Set.range xi)) (h10 : Disjoint (Set.range x1) (Set.range x0))
    (h1i : Disjoint (Set.range x1) (Set.range xi)) (t : T) :
    ∃ U : T.Opens, t ∈ U ∧ ∃ (x0' x1' xi' : U.toScheme ⟶ (π ⁻¹ᵁ U).toScheme)
      (g : (π ⁻¹ᵁ U).toScheme ⟶ projectiveLine A),
      (x0' ≫ (π ⁻¹ᵁ U).ι = U.ι ≫ x0 ∧ x1' ≫ (π ⁻¹ᵁ U).ι = U.ι ≫ x1 ∧
        xi' ≫ (π ⁻¹ᵁ U).ι = U.ι ≫ xi) ∧
      (x0' ≫ (π ∣_ U) = 𝟙 _ ∧ x1' ≫ (π ∣_ U) = 𝟙 _ ∧ xi' ≫ (π ∣_ U) = 𝟙 _) ∧
      g ≫ (projectiveLine A ↘ Spec (.of A)) = (π ∣_ U) ≫ U.ι ≫ q ∧
      IsPullback x0' (U.ι ≫ q) g (polynomialPoint A (RingHom.id A) 0 0) ∧
      IsPullback xi' (U.ι ≫ q) g (polynomialPoint A (RingHom.id A) 1 0) ∧
      x1' ≫ g = (U.ι ≫ q) ≫ polynomialPoint A (RingHom.id A) 0 1 := by
  have := SmoothOfRelativeDimension.smooth 1 π
  have : IsClosedImmersion x0 := x0.isClosedImmersion_of_comp_eq_id hx0
  have : IsClosedImmersion xi := xi.isClosedImmersion_of_comp_eq_id hxi
  have hI0 : x0.ker.IsEffectiveCartier :=
    Scheme.IdealSheafData.IsRelativeEffectiveCartier.isEffectiveCartier
      (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension x0 hx0)
  have hIi : xi.ker.IsEffectiveCartier :=
    Scheme.IdealSheafData.IsRelativeEffectiveCartier.isEffectiveCartier
      (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension xi hxi)
  obtain ⟨U, htU, hU⟩ := exists_open_pullback_class_sections_eq π hG hx0 hxi hI0 hIi t
  refine ⟨U, htU, ?_⟩
  have sq : IsPullback (π ⁻¹ᵁ U).ι (π ∣_ U) π U.ι := (isPullback_morphismRestrict π U).flip
  have hw {x : T ⟶ C} (hx : x ≫ π = 𝟙 T) : (U.ι ≫ x) ≫ π = 𝟙 _ ≫ U.ι := by
    rw [Category.assoc, hx, Category.comp_id, Category.id_comp]
  let s {x : T ⟶ C} (hx : x ≫ π = 𝟙 T) : U.toScheme ⟶ (π ⁻¹ᵁ U).toScheme :=
    sq.lift (U.ι ≫ x) (𝟙 _) (hw hx)
  have hs1 {x : T ⟶ C} (hx : x ≫ π = 𝟙 T) : s hx ≫ (π ⁻¹ᵁ U).ι = U.ι ≫ x := sq.lift_fst _ _ _
  have hs2 {x : T ⟶ C} (hx : x ≫ π = 𝟙 T) : s hx ≫ (π ∣_ U) = 𝟙 _ := sq.lift_snd _ _ _
  have hsc {x : T ⟶ C} (hx : x ≫ π = 𝟙 T) : IsClosedImmersion (s hx) :=
    (s hx).isClosedImmersion_of_comp_eq_id (hs2 hx)
  have := hsc hx0
  have := hsc hxi
  have hdis {x y : T ⟶ C} (hx : x ≫ π = 𝟙 T) (hy : y ≫ π = 𝟙 T)
      (h : Disjoint (Set.range x) (Set.range y)) :
      Disjoint (Set.range (s hx)) (Set.range (s hy)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have ha : x (U.ι a) = (π ⁻¹ᵁ U).ι (s hx a) := by
      rw [← Scheme.Hom.comp_apply, ← hs1 hx, Scheme.Hom.comp_apply]
    have hb' : y (U.ι b) = (π ⁻¹ᵁ U).ι (s hx a) := by
      rw [← Scheme.Hom.comp_apply, ← hs1 hy, Scheme.Hom.comp_apply, hb]
    exact Set.disjoint_left.1 h ⟨U.ι a, ha⟩ ⟨U.ι b, hb'⟩
  have hker {x : T ⟶ C} (hx : x ≫ π = 𝟙 T) [IsClosedImmersion x] :
      (s hx).ker = x.ker.comap (π ⁻¹ᵁ U).ι :=
    Scheme.IdealSheafData.ker_eq_comap_of_isPullback _
      (isPullback_section sq hx (hs2 hx) (hs1 hx))
  have hC {x : T ⟶ C} (hx : x ≫ π = 𝟙 T) : (s hx).ker.IsEffectiveCartier := by
    have : SmoothOfRelativeDimension 1 (π ∣_ U) :=
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) sq inferInstance
    have := hsc hx
    exact Scheme.IdealSheafData.IsRelativeEffectiveCartier.isEffectiveCartier
      (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension (s hx) (hs2 hx))
  have hcl {x : T ⟶ C} (hx : x ≫ π = 𝟙 T) [IsClosedImmersion x] (hI : x.ker.IsEffectiveCartier) :
      LineBundleClass.mk (hC hx).toInvertibleSheaf =
        LineBundleClass.pullback sq.isoPullback.hom (LineBundleClass.pullback (pullback.fst π U.ι)
          (LineBundleClass.mk hI.toInvertibleSheaf)) := by
    have hI' : (x.ker.comap (π ⁻¹ᵁ U).ι).IsEffectiveCartier := hker hx ▸ hC hx
    rw [LineBundleClass.pullback_comp, sq.isoPullback_hom_fst,
      hI.pullback_mk_toInvertibleSheaf hI']
    congr 1
    congr 1
    exact hker hx
  have e : Nonempty ((s hx0).ker.sheaf ≅ (s hxi).ker.sheaf) := by
    have h := (hcl hx0 hI0).trans ((congrArg _ hU).trans (hcl hxi hIi).symm)
    rw [LineBundleClass.mk_eq_mk_iff, Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj,
      Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj] at h
    exact h
  obtain ⟨g, hg, h0, hi, h1⟩ := exists_hom_projectiveLine_of_iso (π ∣_ U) (U.ι ≫ q) (s hx0) (s hx1)
    (s hxi) (hs2 hx0) (hs2 hx1) (hs2 hxi) (hdis hx0 hxi h0i) (hdis hx1 hx0 h10)
    (hdis hx1 hxi h1i) e.some
  rw [← polynomialPoint_zero] at hi
  exact ⟨s hx0, s hx1, s hxi, g, ⟨hs1 hx0, hs1 hx1, hs1 hxi⟩,
    ⟨hs2 hx0, hs2 hx1, hs2 hxi⟩, hg, h0, hi, h1⟩

/-- **Existence of the coordinate.** A smooth genus-zero family with three disjoint sections has a
morphism to the projective line under which `0` and `∞` pull back to the first and the last
section, and which takes the second section to `1`. -/
theorem exists_coordinate {C T : Scheme.{u}} (π : C ⟶ T) [PrestableFamily π]
    [SmoothOfRelativeDimension 1 π] [GeometricallyIntegral π] (hG : Stack.GenusZero π)
    (q : T ⟶ Spec (.of A))
    {x0 x1 xi : T ⟶ C} (hx0 : x0 ≫ π = 𝟙 T) (hx1 : x1 ≫ π = 𝟙 T) (hxi : xi ≫ π = 𝟙 T)
    (h0i : Disjoint (Set.range x0) (Set.range xi)) (h10 : Disjoint (Set.range x1) (Set.range x0))
    (h1i : Disjoint (Set.range x1) (Set.range xi)) :
    ∃ g : C ⟶ projectiveLine A, g ≫ (projectiveLine A ↘ Spec (.of A)) = π ≫ q ∧
      IsPullback x0 q g (polynomialPoint A (RingHom.id A) 0 0) ∧
      IsPullback xi q g (polynomialPoint A (RingHom.id A) 1 0) ∧
      x1 ≫ g = q ≫ polynomialPoint A (RingHom.id A) 0 1 := by
  let z0 := polynomialPoint A (RingHom.id A) 0 0
  let z1 := polynomialPoint A (RingHom.id A) 0 1
  let zi := polynomialPoint A (RingHom.id A) 1 0
  -- the condition on a morphism over an open part of the base, tested on objects
  let Q : ∀ U : T.Opens, ((π ⁻¹ᵁ U).toScheme ⟶ projectiveLine A) → Prop := fun U g =>
    g ≫ (projectiveLine A ↘ Spec (.of A)) = (π ⁻¹ᵁ U).ι ≫ π ≫ q ∧
    (∀ (Z : Scheme.{u}) (a : Z ⟶ (π ⁻¹ᵁ U).toScheme),
      a ≫ g = a ≫ (π ⁻¹ᵁ U).ι ≫ π ≫ q ≫ z0 ↔ a ≫ (π ⁻¹ᵁ U).ι = a ≫ (π ⁻¹ᵁ U).ι ≫ π ≫ x0) ∧
    (∀ (Z : Scheme.{u}) (a : Z ⟶ (π ⁻¹ᵁ U).toScheme),
      a ≫ g = a ≫ (π ⁻¹ᵁ U).ι ≫ π ≫ q ≫ zi ↔ a ≫ (π ⁻¹ᵁ U).ι = a ≫ (π ⁻¹ᵁ U).ι ≫ π ≫ xi) ∧
    (∀ (Z : Scheme.{u}) (a : Z ⟶ (π ⁻¹ᵁ U).toScheme),
      a ≫ (π ⁻¹ᵁ U).ι = a ≫ (π ⁻¹ᵁ U).ι ≫ π ≫ x1 → a ≫ g = a ≫ (π ⁻¹ᵁ U).ι ≫ π ≫ q ≫ z1)
  have sq (U : T.Opens) : IsPullback (π ⁻¹ᵁ U).ι (π ∣_ U) π U.ι :=
    (isPullback_morphismRestrict π U).flip
  have hz (i : Fin 2) (r : A) := polynomialPoint_id_over (R := A) i r
  have hres : ∀ (U V : T.Opens) (h : V ≤ U) (g : (π ⁻¹ᵁ U).toScheme ⟶ projectiveLine A), Q U g →
      Q V (C.homOfLE (π.preimage_mono h) ≫ g) := by
    rintro U V h g ⟨hg, h0, hi, h1⟩
    refine ⟨?_, fun Z a => ?_, fun Z a => ?_, fun Z a ha => ?_⟩
    · rw [Category.assoc, hg, Scheme.homOfLE_ι_assoc]
    · have := h0 Z (a ≫ C.homOfLE (π.preimage_mono h))
      simpa only [Category.assoc, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι] using this
    · have := hi Z (a ≫ C.homOfLE (π.preimage_mono h))
      simpa only [Category.assoc, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι] using this
    · have := h1 Z (a ≫ C.homOfLE (π.preimage_mono h))
      simp only [Category.assoc, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι] at this
      exact this ha
  have huniq : ∀ (U : T.Opens) (g g' : (π ⁻¹ᵁ U).toScheme ⟶ projectiveLine A),
      Q U g → Q U g' → g = g' := by
    rintro U g g' ⟨hg, h0, hi, h1⟩ ⟨hg', h0', hi', h1'⟩
    have : IsProper (π ∣_ U) := MorphismProperty.of_isPullback (P := @IsProper) (sq U) inferInstance
    have : SmoothOfRelativeDimension 1 (π ∣_ U) :=
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) (sq U) inferInstance
    have : GeometricallyIntegral (π ∣_ U) :=
      MorphismProperty.of_isPullback (P := @GeometricallyIntegral) (sq U) inferInstance
    have hw {x : T ⟶ C} (hx : x ≫ π = 𝟙 T) : (U.ι ≫ x) ≫ π = 𝟙 _ ≫ U.ι := by
      rw [Category.assoc, hx, Category.comp_id, Category.id_comp]
    let s {x : T ⟶ C} (hx : x ≫ π = 𝟙 T) : U.toScheme ⟶ (π ⁻¹ᵁ U).toScheme :=
      (sq U).lift (U.ι ≫ x) (𝟙 _) (hw hx)
    have hs1 {x : T ⟶ C} (hx : x ≫ π = 𝟙 T) : s hx ≫ (π ⁻¹ᵁ U).ι = U.ι ≫ x :=
      (sq U).lift_fst _ _ _
    have hs2 {x : T ⟶ C} (hx : x ≫ π = 𝟙 T) : s hx ≫ (π ∣_ U) = 𝟙 _ := (sq U).lift_snd _ _ _
    have ho {g : (π ⁻¹ᵁ U).toScheme ⟶ projectiveLine A}
        (hg : g ≫ (projectiveLine A ↘ Spec (.of A)) = (π ⁻¹ᵁ U).ι ≫ π ≫ q) :
        g ≫ (projectiveLine A ↘ Spec (.of A)) = (π ∣_ U) ≫ U.ι ≫ q := by
      rw [hg, (sq U).w_assoc]
    have hone {g : (π ⁻¹ᵁ U).toScheme ⟶ projectiveLine A}
        (h : ∀ (Z : Scheme.{u}) (a : Z ⟶ (π ⁻¹ᵁ U).toScheme),
          a ≫ (π ⁻¹ᵁ U).ι = a ≫ (π ⁻¹ᵁ U).ι ≫ π ≫ x1 →
            a ≫ g = a ≫ (π ⁻¹ᵁ U).ι ≫ π ≫ q ≫ z1) :
        s hx1 ≫ g = (U.ι ≫ q) ≫ z1 := by
      have e : s hx1 ≫ (π ⁻¹ᵁ U).ι ≫ π = U.ι := by
        rw [← Category.assoc, hs1 hx1, Category.assoc, hx1, Category.comp_id]
      rw [h _ (s hx1) (by rw [reassoc_of% e, hs1 hx1]), reassoc_of% e, Category.assoc]
    exact eq_of_isPullback_of_isPullback (π ∣_ U) (U.ι ≫ q) (hs2 hx0) (hs2 hx1) (hs2 hxi) (ho hg)
      ((isPullback_section_iff_of_isPullback (sq U) (ho hg) (hs2 hx0) (hs1 hx0) (hz 0 0)).2 h0)
      ((isPullback_section_iff_of_isPullback (sq U) (ho hg) (hs2 hxi) (hs1 hxi) (hz 1 0)).2 hi)
      (hone h1) (ho hg')
      ((isPullback_section_iff_of_isPullback (sq U) (ho hg') (hs2 hx0) (hs1 hx0) (hz 0 0)).2 h0')
      ((isPullback_section_iff_of_isPullback (sq U) (ho hg') (hs2 hxi) (hs1 hxi) (hz 1 0)).2 hi')
      (hone h1')
  have hloc : ∀ t : T, ∃ U : T.Opens, t ∈ U ∧ ∃ g, Q U g := by
    intro t
    obtain ⟨U, htU, x0', x1', xi', g, ⟨e0, e1, ei⟩, ⟨s0, s1, si⟩, hg, h0, hi, h1⟩ :=
      exists_open_coordinate π hG q hx0 hx1 hxi h0i h10 h1i t
    refine ⟨U, htU, g, by rw [hg, (sq U).w_assoc],
      (isPullback_section_iff_of_isPullback (sq U) hg s0 e0 (hz 0 0)).1 h0,
      (isPullback_section_iff_of_isPullback (sq U) hg si ei (hz 1 0)).1 hi, fun Z a ha => ?_⟩
    have ha' : a = a ≫ (π ∣_ U) ≫ x1' := by
      rw [← cancel_mono (π ⁻¹ᵁ U).ι, Category.assoc, Category.assoc, e1, ← (sq U).w_assoc]
      exact ha
    calc a ≫ g = (a ≫ (π ∣_ U) ≫ x1') ≫ g := by rw [← ha']
      _ = a ≫ (π ∣_ U) ≫ U.ι ≫ q ≫ z1 := by simp only [Category.assoc, h1, z1]
      _ = _ := by rw [(sq U).w_assoc]
  obtain ⟨g, hg⟩ := exists_glued_of_local_unique π Q hres huniq hloc
  have hover : g ≫ (projectiveLine A ↘ Spec (.of A)) = π ≫ q := by
    refine Scheme.hom_ext_of_forall _ _ fun x => ?_
    obtain ⟨U, hU, h, -⟩ := hg (π x)
    exact ⟨π ⁻¹ᵁ U, hU, by rw [← Category.assoc, h]⟩
  -- the parts of a test object
  have hpart {Z : Scheme.{u}} (a : Z ⟶ C) (U : T.Opens) :
      (a ⁻¹ᵁ π ⁻¹ᵁ U).ι ≫ a = (a ∣_ (π ⁻¹ᵁ U)) ≫ (π ⁻¹ᵁ U).ι :=
    (isPullback_morphismRestrict a (π ⁻¹ᵁ U)).w.symm
  refine ⟨g, hover, (isPullback_section_iff hover hx0 (hz 0 0)).2 fun Z a => ⟨fun h => ?_, fun h => ?_⟩,
    (isPullback_section_iff hover hxi (hz 1 0)).2 fun Z a => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · refine Scheme.hom_ext_of_forall _ _ fun y => ?_
    obtain ⟨U, hU, -, h0, -, -⟩ := hg (π (a y))
    refine ⟨a ⁻¹ᵁ π ⁻¹ᵁ U, hU, ?_⟩
    have := (h0 _ (a ∣_ (π ⁻¹ᵁ U))).1 (by
      rw [← reassoc_of% hpart a U, ← reassoc_of% hpart a U, h])
    rwa [← hpart, ← reassoc_of% hpart a U] at this
  · refine Scheme.hom_ext_of_forall _ _ fun y => ?_
    obtain ⟨U, hU, -, h0, -, -⟩ := hg (π (a y))
    refine ⟨a ⁻¹ᵁ π ⁻¹ᵁ U, hU, ?_⟩
    have := (h0 _ (a ∣_ (π ⁻¹ᵁ U))).2 (by
      rw [← hpart, ← reassoc_of% hpart a U]; exact congrArg _ h)
    rwa [← reassoc_of% hpart a U, ← reassoc_of% hpart a U] at this
  · refine Scheme.hom_ext_of_forall _ _ fun y => ?_
    obtain ⟨U, hU, -, -, hi, -⟩ := hg (π (a y))
    refine ⟨a ⁻¹ᵁ π ⁻¹ᵁ U, hU, ?_⟩
    have := (hi _ (a ∣_ (π ⁻¹ᵁ U))).1 (by
      rw [← reassoc_of% hpart a U, ← reassoc_of% hpart a U, h])
    rwa [← hpart, ← reassoc_of% hpart a U] at this
  · refine Scheme.hom_ext_of_forall _ _ fun y => ?_
    obtain ⟨U, hU, -, -, hi, -⟩ := hg (π (a y))
    refine ⟨a ⁻¹ᵁ π ⁻¹ᵁ U, hU, ?_⟩
    have := (hi _ (a ∣_ (π ⁻¹ᵁ U))).2 (by
      rw [← hpart, ← reassoc_of% hpart a U]; exact congrArg _ h)
    rwa [← reassoc_of% hpart a U, ← reassoc_of% hpart a U] at this
  · refine Scheme.hom_ext_of_forall _ _ fun y => ?_
    obtain ⟨U, hU, -, -, -, h1⟩ := hg (π (x1 y))
    refine ⟨x1 ⁻¹ᵁ π ⁻¹ᵁ U, hU, ?_⟩
    have := h1 _ (x1 ∣_ (π ⁻¹ᵁ U)) (by
      rw [← hpart, ← reassoc_of% hpart x1 U, reassoc_of% hx1])
    rwa [← reassoc_of% hpart x1 U, ← reassoc_of% hpart x1 U, reassoc_of% hx1] at this
end HodgeAtoms
