module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Hironaka.Scheme.BlowUp.Defs
public import Hironaka.Scheme.BlowUp.Glue.BlowUp
public import Hironaka.Scheme.BlowUp.AffineAlgebra
import Hironaka.Scheme.BlowUp.Glue.GlobalCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.blowup_chart_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_points

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "ev[" z "]" => (Spec.preimage (z).left).hom

/-- Proportional nonzero vectors define the same complex point of projective space. -/
theorem masterTwoWeight_vectorToComplexPoint_eq_of_smul {n : ℕ} {v w : CoordinateSpace n}
    (hv : v ≠ 0) (hw : w ≠ 0) (c : ℂ) (h : ∀ i, w i = c * v i) :
    vectorToComplexPoint w hw = vectorToComplexPoint v hv := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hw (funext fun i => by simpa using h i)
  obtain rfl : w = c • v := funext h
  exact vectorToComplexPoint_smul v hv c hc

/-- In a chart of an affine blowup a function in the centre is the chart generator times its
fraction. -/
theorem masterTwoWeight_algebraMap_eq_mul_frac {R : Type} [CommRing R] {J : Ideal R} {a x : R}
    (hx : x ∈ J) :
    algebraMap R (affineBlowUpAlgebra J a) x =
      algebraMap R (affineBlowUpAlgebra J a) a * affineBlowUpAlgebra.frac (a := a) hx := by
  refine Subtype.ext ?_
  change algebraMap R (Localization.Away a) x = algebraMap R (Localization.Away a) a *
    (algebraMap R (Localization.Away a) x * IsLocalization.Away.invSelf a)
  rw [mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]

/-- The fraction of the chart generator is one. -/
theorem masterTwoWeight_frac_self {R : Type} [CommRing R] {J : Ideal R} {a : R}
    (ha : a ∈ J) : affineBlowUpAlgebra.frac (a := a) ha = 1 := by
  refine Subtype.ext ?_
  change algebraMap R (Localization.Away a) a * IsLocalization.Away.invSelf a = 1
  exact IsLocalization.Away.mul_invSelf a

/-- A function on an affine scheme is nonzero at a complex point exactly when the point lies in
its basic open. -/
theorem masterTwoWeight_mem_basicOpen_iff {R : Type} [CommRing R]
    (f : Spec (CommRingCat.of R) ⟶ S) (z : ComplexPoint (Over.mk f)) (r : R) :
    z.left (IsLocalRing.closedPoint ℂ) ∈ PrimeSpectrum.basicOpen r ↔ ev[z] r ≠ 0 := by
  have hz : Spec.map (Spec.preimage z.left) = z.left := Spec.map_preimage z.left
  conv_lhs => rw [← hz]
  change r ∉ (IsLocalRing.closedPoint ℂ).asIdeal.comap (Spec.preimage z.left).hom ↔ _
  rw [Ideal.mem_comap]
  change _ ∉ IsLocalRing.maximalIdeal ℂ ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, isUnit_iff_ne_zero]

section Chart

variable {Q : Over S} (J : Q.left.IdealSheafData) (U : Q.left.affineOpens)

local notation "Bl" => (Over.mk (J.blowUpπ ≫ Q.hom) : Over S)
local notation "πB" => (Over.homMk J.blowUpπ rfl : (Over.mk (J.blowUpπ ≫ Q.hom) : Over S) ⟶ Q)
local notation "Ch[" a "]" => (Over.mk (Scheme.IdealSheafData.blowUp.chart J U a ≫
  J.blowUpπ ≫ Q.hom) : Over S)
local notation "ch[" a "]" => (Over.homMk (Scheme.IdealSheafData.blowUp.chart J U a) rfl :
  (Over.mk (Scheme.IdealSheafData.blowUp.chart J U a ≫ J.blowUpπ ≫ Q.hom) : Over S) ⟶
    Over.mk (J.blowUpπ ≫ Q.hom))
local notation "alg[" a "]" => algebraMap Γ(Q.left, U.1)
  (affineBlowUpAlgebra (J.ideal U) (a : Γ(Q.left, U.1)))
local notation "fr[" g "," k "]" =>
  affineBlowUpAlgebra.frac (I := J.ideal U) (a := (g : Γ(Q.left, U.1))) (Subtype.property k)

/-- At a complex point of a chart of the blowup, functions on the base are evaluated through the
chart ring. -/
theorem masterTwoWeight_chart_evaluate (a : J.ideal U) (v : ComplexPoint Ch[a])
    (z : ComplexPoint Bl) (hz : Point.map ch[a] v = z) :
    (Point.map πB z).underlying ∈ U.1 ∧
      ∀ s, Point.evaluate U.1 s (Point.map πB z) = ev[v] (alg[a] s) := by
  subst hz
  have h := masterTwoWeight_evaluate_of_left_eq (affineOpens_isAffineOpen U)
    (Point.map πB (Point.map ch[a] v)) (CommRingCat.ofHom alg[a] ≫ Spec.preimage v.left) (by
      change (v.left ≫ Scheme.IdealSheafData.blowUp.chart J U a) ≫ J.blowUpπ = _
      rw [Category.assoc, Scheme.IdealSheafData.blowUp.chart_π, Spec.map_comp, Category.assoc,
        Spec.map_preimage, IsAffineOpen.isoSpec_inv_ι])
  exact h

/-- In a chart of the blowup the fractions of generators of the centre are proportional to any
nonzero vector which is proportional to the values of the generators. -/
theorem masterTwoWeight_chart_frac_eq {d : ℕ} (a : Fin (d + 1) → J.ideal U) (i : Fin (d + 1))
    (v : ComplexPoint Ch[a i]) (z : ComplexPoint Bl) (hz : Point.map ch[a i] v = z)
    (H : CoordinateSpace d) (hH : H ≠ 0) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ k, Point.evaluate U.1 (a k).1 (Point.map πB z) = c * H k) :
    ∃ c' : ℂ, ∀ k, ev[v] fr[a i, a k] = c' * H k := by
  have h2 := (masterTwoWeight_chart_evaluate J U (a i) v z hz).2
  have h3 : ∀ k, c * H k = ev[v] (alg[a i] (a i).1) * ev[v] fr[a i, a k] := fun k => by
    rw [← h k, h2, masterTwoWeight_algebraMap_eq_mul_frac (a := (a i).1) (a k).2, map_mul]
  have h4 : ev[v] (alg[a i] (a i).1) ≠ 0 := by
    intro h0
    apply hH
    funext k
    have := h3 k
    rw [h0, zero_mul] at this
    exact (mul_eq_zero.mp this).resolve_left hc
  refine ⟨(ev[v] (alg[a i] (a i).1))⁻¹ * c, fun k => ?_⟩
  rw [mul_assoc, h3 k, inv_mul_cancel_left₀ h4]

/-- A point of one chart of the blowup at which the fraction of another generator is nonzero
lies in the chart of that generator. -/
theorem masterTwoWeight_chart_change (a b : J.ideal U) (v : ComplexPoint Ch[a])
    (h : ev[v] fr[a, b] ≠ 0) :
    ∃ w : ComplexPoint Ch[b], Point.map ch[b] w = Point.map ch[a] v := by
  have hb : IsOpenImmersion (ch[b]).left :=
    Scheme.IdealSheafData.blowUp.isOpenImmersion_chart J U b
  apply masterTwoWeight_exists_point_of_mem_range
  rw [← masterTwoWeight_mem_basicOpen_iff] at h
  have h5 := Scheme.IdealSheafData.blowUp.preimage_range_chart J U a b
  have h6 : v.left (IsLocalRing.closedPoint ℂ) ∈
      Scheme.IdealSheafData.blowUp.chart J U a ⁻¹'
        Set.range (Scheme.IdealSheafData.blowUp.chart J U b) := by
    rw [h5]
    exact h
  exact h6

/-- Two points of one chart of the blowup agree if they have the same blowdown and proportional
fractions. -/
theorem masterTwoWeight_chart_ext {d : ℕ} (a : Fin (d + 1) → J.ideal U)
    (ha : J.ideal U = Ideal.span (Set.range fun k => (a k).1)) (i : Fin (d + 1))
    (v w : ComplexPoint Ch[a i])
    (hπ : Point.map πB (Point.map ch[a i] v) = Point.map πB (Point.map ch[a i] w))
    (c : ℂ) (h : ∀ k, ev[w] fr[a i, a k] = c * ev[v] fr[a i, a k]) : v = w := by
  have hc : c = 1 := by
    have := h i
    rw [masterTwoWeight_frac_self (a i).2, map_one, map_one, mul_one] at this
    exact this.symm
  have hρ : ev[v] = ev[w] := by
    refine affineBlowUpAlgebra_ringHom_ext_of_span ha (fun s => ?_) ?_
    · rw [← (masterTwoWeight_chart_evaluate J U (a i) v _ rfl).2 s,
        ← (masterTwoWeight_chart_evaluate J U (a i) w _ rfl).2 s, hπ]
    · rintro _ ⟨l, rfl⟩ hl
      have := h l
      rw [hc, one_mul] at this
      exact this.symm
  apply Over.OverMorphism.ext
  apply Spec.homEquiv.injective
  exact CommRingCat.hom_ext hρ

/-- A nonempty chart of the blowup contains a nonempty open subset on which the chart generator
does not vanish. -/
theorem masterTwoWeight_chart_open (a : J.ideal U)
    (y : Spec (CommRingCat.of (affineBlowUpAlgebra (J.ideal U) (a : Γ(Q.left, U.1))))) :
    ∃ O : J.blowUp.Opens, (O : Set J.blowUp).Nonempty ∧
      ∀ z : ComplexPoint Bl, z.underlying ∈ O → (Point.map πB z).underlying ∈ U.1 ∧
        Point.evaluate U.1 a.1 (Point.map πB z) ≠ 0 := by
  have hj : IsOpenImmersion (Scheme.IdealSheafData.blowUp.chart J U a) :=
    Scheme.IdealSheafData.blowUp.isOpenImmersion_chart J U a
  have hj' : IsOpenImmersion (ch[a]).left := hj
  have hnt : Nontrivial (affineBlowUpAlgebra (J.ideal U) (a : Γ(Q.left, U.1))) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨y⟩
  have hr : ((PrimeSpectrum.basicOpen (alg[a] a.1) : TopologicalSpace.Opens _) :
      Set (PrimeSpectrum (affineBlowUpAlgebra (J.ideal U) (a : Γ(Q.left, U.1))))).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro h0
    have h1 : PrimeSpectrum.basicOpen (alg[a] a.1) = ⊥ := TopologicalSpace.Opens.ext h0
    rw [PrimeSpectrum.basicOpen_eq_bot_iff] at h1
    obtain ⟨n, hn⟩ := h1
    exact zero_notMem_nonZeroDivisors (hn ▸ pow_mem
      (affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors (I := J.ideal U) (a := a.1)) n)
  refine ⟨Scheme.IdealSheafData.blowUp.chart J U a ''ᵁ (PrimeSpectrum.basicOpen (alg[a] a.1)),
    hr.image _, fun z hz => ?_⟩
  obtain ⟨y', hy', hyz⟩ := hz
  obtain ⟨v, hv⟩ := masterTwoWeight_exists_point_of_mem_range ch[a] z ⟨y', hyz⟩
  have hvy : v.left (IsLocalRing.closedPoint ℂ) = y' := by
    apply (Scheme.IdealSheafData.blowUp.chart J U a).isOpenEmbedding.injective
    refine Eq.trans ?_ hyz.symm
    rw [← hv]
    rfl
  obtain ⟨h2, h3⟩ := masterTwoWeight_chart_evaluate J U a v z hv
  refine ⟨h2, ?_⟩
  rw [h3, ← masterTwoWeight_mem_basicOpen_iff, hvy]
  exact hy'

/-- In a chart of the blowup the fractions of the generators generate the unit ideal. -/
theorem masterTwoWeight_chart_span {d : ℕ} (a : Fin (d + 1) → J.ideal U) (i : Fin (d + 1)) :
    Ideal.span (Set.range fun k => fr[a i, a k]) = ⊤ := by
  have h1 : fr[a i, a i] = 1 := masterTwoWeight_frac_self (a i).2
  have h2 : fr[a i, a i] ∈ Ideal.span (Set.range fun k => fr[a i, a k]) :=
    Ideal.subset_span (Set.mem_range_self i)
  rw [h1] at h2
  exact (Ideal.eq_top_iff_one _).mpr h2

/-- The fractions of the generators are homogeneous coordinates on a chart of the blowup. -/
theorem masterTwoWeight_chart_coordinates {d : ℕ} (a : Fin (d + 1) → J.ideal U)
    (i : Fin (d + 1)) :
    ∃ m : Ch[a i] ⟶ Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) S),
      ∀ v : ComplexPoint Ch[a i], ∃ hne : (fun k => ev[v] fr[a i, a k]) ≠ 0,
        Point.map m v = vectorToComplexPoint _ hne :=
  masterTwoWeight_exists_affine_coordinates _ _ (masterTwoWeight_chart_span J U a i)

/-- Over an affine open, every point of the blowup lies in the chart of one of the generators. -/
theorem masterTwoWeight_chart_cover {d : ℕ} (a : Fin (d + 1) → J.ideal U)
    (ha : J.ideal U = Ideal.span (Set.range fun k => (a k).1)) (b : J.blowUp)
    (hb : J.blowUpπ b ∈ U.1) :
    ∃ i, b ∈ Set.range (Scheme.IdealSheafData.blowUp.chart J U (a i)) := by
  have h1 := Scheme.IdealSheafData.blowUp.iUnion_range_chart_of_span_eq J U
    (Set.range a) (by rw [← Set.range_comp]; exact ha.symm)
  have h2 : b ∈ (J.blowUpπ ⁻¹ᵁ U.1 : Set J.blowUp) := hb
  rw [← h1] at h2
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Set.mem_iUnion₂.mp h2
  exact ⟨i, hi⟩

end Chart

/-- Homogeneous coordinates on a blowup. Let `J` be an ideal sheaf on a complex scheme `Q`
which is locally generated by functions whose values are proportional to the values of one
vector valued function `H`. Then the blowup has a map to projective space which is given by `H`
wherever `H` is nonzero, separates the points of each fibre of the blowdown, and `H` is nonzero
over a nonempty open subset. -/
theorem masterTwoWeight_blowUp_exists_coordinates {Q : Over S} [LocallyOfFiniteType Q.hom]
    (J : Q.left.IdealSheafData) [IsIntegral J.blowUp] {d : ℕ}
    (H : ComplexPoint Q → CoordinateSpace d)
    (hH : ∀ q : Q.left, ∃ (U : Q.left.affineOpens) (h : Fin (d + 1) → Γ(Q.left, U.1)),
      q ∈ U.1 ∧ J.ideal U = Ideal.span (Set.range h) ∧
        ∀ p : ComplexPoint Q, p.underlying ∈ U.1 →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ i, Point.evaluate U.1 (h i) p = c * H p i) :
    let B : Over S := Over.mk (J.blowUpπ ≫ Q.hom)
    let π : B ⟶ Q := Over.homMk J.blowUpπ rfl
    ∃ Φ : B ⟶ Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) S),
      (∀ (z : ComplexPoint B) (hz : H (Point.map π z) ≠ 0),
        Point.map Φ z = vectorToComplexPoint _ hz) ∧
      (∀ z w : ComplexPoint B, Point.map π z = Point.map π w →
        Point.map Φ z = Point.map Φ w → z = w) ∧
      ∃ O : B.left.Opens, (O : Set B.left).Nonempty ∧
        ∀ z : ComplexPoint B, z.underlying ∈ O → H (Point.map π z) ≠ 0 := by
  intro B π
  have hH' : ∀ q : Q.left, ∃ (U : Q.left.affineOpens) (a : Fin (d + 1) → J.ideal U),
      q ∈ U.1 ∧ J.ideal U = Ideal.span (Set.range fun k => (a k).1) ∧
        ∀ p : ComplexPoint Q, p.underlying ∈ U.1 →
          ∃ c : ℂ, c ≠ 0 ∧ ∀ i, Point.evaluate U.1 (a i).1 p = c * H p i := by
    intro q
    obtain ⟨U, h, h1, h2, h3⟩ := hH q
    exact ⟨U, fun i => ⟨h i, h2 ▸ Ideal.subset_span ⟨i, rfl⟩⟩, h1, h2, h3⟩
  choose U a hU ha hc using hH'
  let V : Q.left × Fin (d + 1) → Over S := fun t =>
    Over.mk (Scheme.IdealSheafData.blowUp.chart J (U t.1) (a t.1 t.2) ≫ J.blowUpπ ≫ Q.hom)
  let j : ∀ t, V t ⟶ B := fun t =>
    Over.homMk (Scheme.IdealSheafData.blowUp.chart J (U t.1) (a t.1 t.2)) rfl
  have hj : ∀ t, IsOpenImmersion (j t).left := fun t =>
    Scheme.IdealSheafData.blowUp.isOpenImmersion_chart J (U t.1) (a t.1 t.2)
  let m : ∀ t, V t ⟶ Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) S) := fun t =>
    Classical.choose (masterTwoWeight_chart_coordinates J (U t.1) (a t.1) t.2)
  have hm := fun t : Q.left × Fin (d + 1) =>
    Classical.choose_spec (masterTwoWeight_chart_coordinates J (U t.1) (a t.1) t.2)
  -- where the vector `H` is nonzero it gives the chart coordinates
  have hval : ∀ t (v : ComplexPoint (V t)) (z : ComplexPoint B), Point.map (j t) v = z →
      ∀ hz : H (Point.map π z) ≠ 0, Point.map (m t) v = vectorToComplexPoint _ hz := by
    intro t v z hvz hz
    obtain ⟨c, hc0, hc1⟩ := hc t.1 _
      (masterTwoWeight_chart_evaluate J (U t.1) (a t.1 t.2) v z hvz).1
    obtain ⟨c', hc'⟩ := masterTwoWeight_chart_frac_eq J (U t.1) (a t.1) t.2 v z hvz _ hz c hc0 hc1
    obtain ⟨hne, hv⟩ := hm t v
    exact hv.trans (masterTwoWeight_vectorToComplexPoint_eq_of_smul _ _ c' hc')
  -- a nonempty open subset where `H` is nonzero
  have hO : ∃ O : B.left.Opens, (O : Set B.left).Nonempty ∧
      ∀ z : ComplexPoint B, z.underlying ∈ O → H (Point.map π z) ≠ 0 := by
    obtain ⟨b⟩ : Nonempty J.blowUp := inferInstance
    obtain ⟨i, y, hy⟩ := masterTwoWeight_chart_cover J (U (J.blowUpπ b)) (a _) (ha _) b (hU _)
    obtain ⟨O, hO1, hO2⟩ := masterTwoWeight_chart_open J (U (J.blowUpπ b)) (a _ i) y
    refine ⟨O, hO1, fun z hz h0 => ?_⟩
    obtain ⟨h1, h2⟩ := hO2 z hz
    obtain ⟨c, -, hc1⟩ := hc _ _ h1
    apply h2
    rw [hc1 i, h0]
    simp
  have : IsLocallyNoetherian Q.left := LocallyOfFiniteType.isLocallyNoetherian Q.hom
  have : IsProper J.blowUpπ := Scheme.IdealSheafData.blowUp.isProper_π J
  have : LocallyOfFiniteType B.hom := inferInstanceAs (LocallyOfFiniteType (J.blowUpπ ≫ Q.hom))
  have : IsIntegral B.left := inferInstanceAs (IsIntegral J.blowUp)
  have : IsProper (Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) S)).hom :=
    inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin (d + 1)) S))
  obtain ⟨O, hOn, hOH⟩ := hO
  obtain ⟨Φ, hΦ⟩ := masterTwoWeight_exists_glued_hom V j
    (fun y => by
      obtain ⟨i, hi⟩ := masterTwoWeight_chart_cover J (U (J.blowUpπ y)) (a _) (ha _) y (hU _)
      exact ⟨(J.blowUpπ y, i), hi⟩) m O hOn (by
      intro t t' v w hvw hv
      exact (hval t v _ rfl (hOH _ hv)).trans (hval t' w _ hvw.symm (hOH _ hv)).symm)
  have hΦm : ∀ t (v : ComplexPoint (V t)), Point.map Φ (Point.map (j t) v) = Point.map (m t) v :=
    fun t v => by rw [← hΦ t]; rfl
  have hpt : ∀ (q : Q.left) (z : ComplexPoint B), (Point.map π z).underlying ∈ (U q).1 →
      ∃ i, ∃ v : ComplexPoint (V (q, i)), Point.map (j (q, i)) v = z := by
    intro q z hz
    obtain ⟨i, hi⟩ := masterTwoWeight_chart_cover J (U q) (a q) (ha q) z.underlying hz
    exact ⟨i, masterTwoWeight_exists_point_of_mem_range (j (q, i)) z hi⟩
  refine ⟨Φ, fun z hz => ?_, fun z w hπ hzw => ?_, O, hOn, hOH⟩
  · obtain ⟨i, v, hv⟩ := hpt _ z (hU _)
    exact ((congrArg (Point.map Φ) hv).symm.trans (hΦm _ v)).trans (hval _ v _ hv hz)
  · let q := (Point.map π z).underlying
    obtain ⟨i, v, hv⟩ := hpt q z (hU _)
    obtain ⟨k, v', hv'⟩ := hpt q w (by rw [← hπ]; exact hU _)
    have h1 : Point.map (m (q, i)) v = Point.map (m (q, k)) v' := by
      rw [← hΦm, ← hΦm, hv, hv', hzw]
    obtain ⟨hn1, he1⟩ := hm (q, i) v
    obtain ⟨hn2, he2⟩ := hm (q, k) v'
    obtain ⟨c, hc0, hc1⟩ := masterTwoWeight_exists_smul_eq_of_vectorToComplexPoint_eq hn1 hn2
      ((he1.symm.trans h1).trans he2)
    obtain ⟨v'', hv''⟩ := masterTwoWeight_chart_change J (U q) (a q k) (a q i) v' (by
      refine ne_of_eq_of_ne (congrFun hc1 i) ?_
      change c * _ ≠ 0
      refine mul_ne_zero hc0 ?_
      dsimp only
      rw [masterTwoWeight_frac_self, map_one]
      exact one_ne_zero)
    have h2 : Point.map (m (q, i)) v = Point.map (m (q, i)) v'' := by
      rw [← hΦm, ← hΦm, hv, hzw, ← hv']
      exact congrArg (Point.map Φ) hv''.symm
    obtain ⟨hn3, he3⟩ := hm (q, i) v''
    obtain ⟨c', -, hc'⟩ := masterTwoWeight_exists_smul_eq_of_vectorToComplexPoint_eq hn1 hn3
      ((he1.symm.trans h2).trans he3)
    have hvv : v = v'' := masterTwoWeight_chart_ext J (U q) (a q) (ha q) i v v''
      ((congrArg (Point.map π) hv).trans (hπ.trans
        (congrArg (Point.map π) (hv'.symm.trans hv''.symm)))) c' (fun l => congrFun hc' l)
    rw [← hv, ← hv', hvv]
    exact hv''

end HodgeAtoms
