module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Hironaka.Manifold.AdaptedChart
public import Hironaka.Manifold.Submanifold.Charts
public import TauCeti.RingTheory.Kaehler.FormallyEtale

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts.proper_compactness_cover_descent.chow_lemma_quasi_projective_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts.proper_compactness_cover_descent.proper_quasi_projective_is_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts.proper_compactness_cover_descent.surjective_complex_points
import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

open CategoryTheory Topology AlgebraicGeometry
open scoped Manifold ContDiff AlgebraicGeometry TensorProduct

namespace HodgeAtoms

/-- For a complex scheme `Y` over `Spec ℂ`, the analytic topology on the complex points of
`Y ×_{Spec ℂ} Y` is the product topology on `Y(ℂ) × Y(ℂ)`. Here the pullback is taken along the
structure morphism `Y.hom : Y.left ⟶ Spec ℂ`. This is the topological compatibility needed to
transfer closedness of the scheme-theoretic relative diagonal to the ordinary product topology. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts.separated_analytic_points_t2.diagonal_closed.complex_point_pullback_homeomorph_product"]
theorem complex_point_pullback_homeomorph_product
    (Y : Over (Spec ↧ℂ))
    (d : Y ⟶ Over.mk (Limits.pullback.fst Y.hom Y.hom ≫ Y.hom))
    (hd : d.left = Limits.pullback.diagonal Y.hom) :
    ∃ e : ComplexPoint (Over.mk (Limits.pullback.fst Y.hom Y.hom ≫ Y.hom)) ≃ₜ
      ComplexPoint Y × ComplexPoint Y,
      ∀ z : ComplexPoint Y, e (Point.map d z) = (z, z) := by
  let Z : Over (Spec ↧ℂ) :=
    Over.mk (Limits.pullback.fst Y.hom Y.hom ≫ Y.hom)
  let p₁ : Z ⟶ Y := Over.homMk (Limits.pullback.fst Y.hom Y.hom)
  let p₂ : Z ⟶ Y := Over.homMk (Limits.pullback.snd Y.hom Y.hom)
    (Limits.pullback.condition.symm)
  let pair : ComplexPoint Y × ComplexPoint Y → ComplexPoint Z := fun z =>
    Over.homMk (Limits.pullback.lift z.1.left z.2.left
      ((Over.w z.1).trans (Over.w z.2).symm)) (by
        change Limits.pullback.lift z.1.left z.2.left _ ≫
          (Limits.pullback.fst Y.hom Y.hom ≫ Y.hom) = 𝟙 (Spec ↧ℂ)
        rw [Limits.pullback.lift_fst_assoc]
        exact Over.w z.1)
  have hpair_fst (z : ComplexPoint Y × ComplexPoint Y) :
      Point.map p₁ (pair z) = z.1 := by
    apply Over.OverMorphism.ext
    exact Limits.pullback.lift_fst _ _ _
  have hpair_snd (z : ComplexPoint Y × ComplexPoint Y) :
      Point.map p₂ (pair z) = z.2 := by
    apply Over.OverMorphism.ext
    exact Limits.pullback.lift_snd _ _ _
  have hpair_left (z : ComplexPoint Z) :
      pair (Point.map p₁ z, Point.map p₂ z) = z := by
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext
    · exact Limits.pullback.lift_fst _ _ _
    · exact Limits.pullback.lift_snd _ _ _
  have hpair_subbasis_preimage_open (U : Z.left.Opens) (s : Γ(Z.left, U))
      (V : Set ℂ) (hV : IsOpen V) :
      IsOpen (pair ⁻¹' (Point.overOpen U ∩ Point.evaluate U s ⁻¹' V)) := by
    classical
    let (A : CommRingCat) : TopologicalSpace (A ⟶ ↧ℂ) :=
      CommRingCat.HomTopology.instTopologicalSpaceHom
    have heval (X : Over (Spec ↧ℂ)) (A : X.left.Opens)
        (z : Point.OverOpen A) (t : Γ(X.left, A)) :
        (Point.evaluationHom A z).hom t = Point.evaluate A t z.1 :=
      Point.evaluationHom_apply A z t
    have hevaluation (X : Over (Spec ↧ℂ)) (A : X.left.Opens) :
        Continuous (Point.evaluationHom A : Point.OverOpen A → (Γ(X.left, A) ⟶ ↧ℂ)) := by
      rw [continuous_induced_rng]
      apply continuous_pi
      intro t
      simp only [Function.comp_apply, heval]
      rw [continuous_def]
      intro O hO
      have hopen := (Point.isOpen_overOpen_inter_preimage A t O hO).preimage
        (continuous_subtype_val : Continuous (Subtype.val : Point.OverOpen A → ComplexPoint X))
      convert hopen using 1
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff]
      exact (and_iff_right x.2).symm
    have hrectangle (A B : Y.left.Opens) (hA : IsAffineOpen A) (hB : IsAffineOpen B) :
        let W := p₁.left ⁻¹ᵁ A ⊓ p₂.left ⁻¹ᵁ B
        IsAffineOpen W ∧ ∀ t : Γ(Z.left, W),
          ContinuousOn (fun x => Point.evaluate W t (pair x))
            (Point.overOpen A ×ˢ Point.overOpen B) := by
      let W := p₁.left ⁻¹ᵁ A ⊓ p₂.left ⁻¹ᵁ B
      let D : Set (ComplexPoint Y × ComplexPoint Y) := Point.overOpen A ×ˢ Point.overOpen B
      have hW (x : D) : pair x.1 ∈ Point.overOpen W := by
        constructor
        · exact (Point.mem_overOpen_map_iff p₁ (pair x.1) A).mp
            (by rw [hpair_fst]; exact x.2.1)
        · exact (Point.mem_overOpen_map_iff p₂ (pair x.1) B).mp
            (by rw [hpair_snd]; exact x.2.2)
      have H : IsPullback p₁.left p₂.left Y.hom Y.hom :=
        IsPullback.of_hasPullback _ _
      have hAtop : A ≤ Y.hom ⁻¹ᵁ ⊤ := by simp
      have hBtop : B ≤ Y.hom ⁻¹ᵁ ⊤ := by simp
      let q := pushoutSection H hBtop hAtop (show W = _ from rfl)
      have : IsIso q := isIso_pushoutSection_of_isAffineOpen H hBtop hAtop rfl
        (isAffineOpen_top (Spec ↧ℂ)) hB hA
      have hWAff : IsAffineOpen W := by
        let : IsAffine A.toScheme := hA
        let : IsAffine B.toScheme := hB
        let : IsAffine (⊤ : (Spec ↧ℂ).Opens).toScheme := isAffineOpen_top (Spec ↧ℂ)
        exact IsAffine.of_isPullback (Scheme.Hom.isPullback_resLE H hBtop hAtop rfl)
      let E : D → (Γ(Z.left, W) ⟶ ↧ℂ) := fun x =>
        Point.evaluationHom W ⟨pair x.1, hW x⟩
      have hE₁ : Continuous (fun x : D =>
          p₁.left.appLE A W inf_le_left ≫ E x) := by
        have hc := (hevaluation Y A).comp
          ((continuous_fst.comp continuous_subtype_val).subtype_mk fun x : D => x.2.1)
        convert hc using 1
        funext x
        apply CommRingCat.hom_ext
        ext t
        change (p₁.left.appLE A W inf_le_left ≫ E x) t =
          Point.evaluationHom A ⟨x.1.1, x.2.1⟩ t
        rw [CommRingCat.comp_apply]
        change (Point.evaluationHom W ⟨pair x.1, hW x⟩).hom
          (p₁.left.appLE A W inf_le_left t) =
          (Point.evaluationHom A ⟨x.1.1, x.2.1⟩).hom t
        rw [heval, heval]
        dsimp only [Subtype.coe_mk]
        rw [← hpair_fst x.1, Point.evaluate_map]
        exact (Point.evaluate_res inf_le_left (p₁.left.app A t) (pair x.1) (hW x)).symm
      have hE₂ : Continuous (fun x : D =>
          p₂.left.appLE B W inf_le_right ≫ E x) := by
        have hc := (hevaluation Y B).comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk fun x : D => x.2.2)
        convert hc using 1
        funext x
        apply CommRingCat.hom_ext
        ext t
        change (p₂.left.appLE B W inf_le_right ≫ E x) t =
          Point.evaluationHom B ⟨x.1.2, x.2.2⟩ t
        rw [CommRingCat.comp_apply]
        change (Point.evaluationHom W ⟨pair x.1, hW x⟩).hom
          (p₂.left.appLE B W inf_le_right t) =
          (Point.evaluationHom B ⟨x.1.2, x.2.2⟩).hom t
        rw [heval, heval]
        dsimp only [Subtype.coe_mk]
        rw [← hpair_snd x.1, Point.evaluate_map]
        exact (Point.evaluate_res inf_le_right (p₂.left.app B t) (pair x.1) (hW x)).symm
      have hE : Continuous E := by
        have hind := ((CommRingCat.HomTopology.isEmbedding_pushout (R := ↧ℂ)
          (Y.hom.appLE ⊤ A hAtop) (Y.hom.appLE ⊤ B hBtop)).comp
          (CommRingCat.HomTopology.isHomeomorph_precomp (R := ↧ℂ) q).isEmbedding).isInducing
        apply hind.continuous_iff.mpr
        convert hE₁.prodMk hE₂ using 1
        funext x
        dsimp only [Function.comp_apply, q, pushoutSection]
        apply Prod.ext
        · dsimp only [Prod.fst]
          rw [← Category.assoc, Limits.pushout.inl_desc]
        · dsimp only [Prod.snd]
          rw [← Category.assoc, Limits.pushout.inr_desc]
      refine ⟨hWAff, fun t => ?_⟩
      rw [continuousOn_iff_continuous_domRestrict]
      have hc := (CommRingCat.HomTopology.continuous_apply (R := ↧ℂ) t).comp hE
      change Continuous (fun x : D => (Point.evaluationHom W ⟨pair x.1, hW x⟩).hom t) at hc
      simp only [heval] at hc
      convert hc using 1
      funext x
      rfl
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨hxU, hxV⟩
    obtain ⟨A, hA, hxA, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := x.1.underlying) (U := ⊤) trivial
    obtain ⟨B, hB, hxB, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := x.2.underlying) (U := ⊤) trivial
    let W := p₁.left ⁻¹ᵁ A ⊓ p₂.left ⁻¹ᵁ B
    let D : Set (ComplexPoint Y × ComplexPoint Y) := Point.overOpen A ×ˢ Point.overOpen B
    have hD : IsOpen D := (Point.isOpen_overOpen A).prod (Point.isOpen_overOpen B)
    have hpairW (y : D) : pair y.1 ∈ Point.overOpen W := by
      constructor
      · exact (Point.mem_overOpen_map_iff p₁ (pair y.1) A).mp
          (by rw [hpair_fst]; exact y.2.1)
      · exact (Point.mem_overOpen_map_iff p₂ (pair y.1) B).mp
          (by rw [hpair_snd]; exact y.2.2)
    have hxD : x ∈ D := ⟨hxA, hxB⟩
    obtain ⟨hW, hcont⟩ := hrectangle A B hA hB
    obtain ⟨g, hgle, hxg⟩ := hW.exists_basicOpen_le
      (⟨(pair x).underlying, ⟨hxU, hpairW ⟨x, hxD⟩⟩⟩ : (U ⊓ W : Z.left.Opens))
      (hpairW ⟨x, hxD⟩)
    have hgU : Z.left.basicOpen g ≤ U := hgle.trans inf_le_left
    obtain ⟨k, a, hka⟩ := Point.exists_evaluate_basicOpen_eq_div hW g
      (Z.left.presheaf.map (homOfLE hgU).op s)
    let N : Set (ComplexPoint Y × ComplexPoint Y) :=
      D ∩ (fun y => Point.evaluate W g (pair y)) ⁻¹' ({0}ᶜ : Set ℂ)
    have hN : IsOpen N := (hcont g).isOpen_inter_preimage hD isClosed_singleton.isOpen_compl
    have hNg (y : ComplexPoint Y × ComplexPoint Y) (hy : y ∈ N) :
        pair y ∈ Point.overOpen (Z.left.basicOpen g) :=
      (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero g (pair y)
        (hpairW ⟨y, hy.1⟩)).mpr hy.2
    have hdiv : ContinuousOn (fun y =>
        Point.evaluate W a (pair y) / Point.evaluate W g (pair y) ^ k) N :=
      ((hcont a).mono fun _ (h : _ ∈ N) => h.1).div
        (((hcont g).mono fun _ (h : _ ∈ N) => h.1).pow k) fun y hy => pow_ne_zero k hy.2
    let M := N ∩ (fun y =>
      Point.evaluate W a (pair y) / Point.evaluate W g (pair y) ^ k) ⁻¹' V
    refine ⟨M, ?_, hdiv.isOpen_inter_preimage hN hV, ?_⟩
    · rintro y ⟨hyN, hyV⟩
      refine ⟨hgU (hNg y hyN), ?_⟩
      change Point.evaluate U s (pair y) ∈ V
      rw [Point.evaluate_res hgU s (pair y) (hNg y hyN), hka (pair y) (hNg y hyN)]
      exact hyV
    · have hxN : x ∈ N := ⟨hxD,
        (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero g (pair x)
          (hpairW ⟨x, hxD⟩)).mp hxg⟩
      refine ⟨hxN, ?_⟩
      change Point.evaluate W a (pair x) / Point.evaluate W g (pair x) ^ k ∈ V
      rw [← hka (pair x) hxg, ← Point.evaluate_res hgU s (pair x) hxg]
      exact hxV
  have hpair_continuous : Continuous pair := by
    rw [Point.continuous_iff_analyticSubbasis]
    rintro W ⟨U, s, V, hV, rfl⟩
    exact hpair_subbasis_preimage_open U s V hV
  let e : ComplexPoint Z ≃ₜ ComplexPoint Y × ComplexPoint Y :=
    { toFun := fun z => (Point.map p₁ z, Point.map p₂ z)
      invFun := pair
      left_inv := hpair_left
      right_inv := fun z => Prod.ext (hpair_fst z) (hpair_snd z)
      continuous_toFun := (Point.continuous_map p₁).prodMk (Point.continuous_map p₂)
      continuous_invFun := hpair_continuous }
  refine ⟨e, ?_⟩
  intro z
  apply Prod.ext
  · change Point.map p₁ (Point.map d z) = z
    apply Over.OverMorphism.ext
    change z.left ≫ d.left ≫ Limits.pullback.fst Y.hom Y.hom = z.left
    rw [hd, Limits.pullback.diagonal_fst, Category.comp_id]
  · change Point.map p₂ (Point.map d z) = z
    apply Over.OverMorphism.ext
    change z.left ≫ d.left ≫ Limits.pullback.snd Y.hom Y.hom = z.left
    rw [hd, Limits.pullback.diagonal_snd, Category.comp_id]


/-! The projective cover in Chow's lemma is used only on complex points here.  The admitted
proposition records that the actual cover is a proper projective-algebraic domination; compactness
is then proved from the existing projective analytification result. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts.proper_analytic_points_compact.proper_compactness_cover_descent"]
theorem proper_compactness_cover_descent
    (Y : Over (Spec ↧ℂ)) [IsProper Y.hom] :
    ∃ (T : Over (Spec ↧ℂ)), IsProjective T.hom ∧
      ∃ f : T ⟶ Y, IsProper f.left ∧ Function.Surjective (Point.map f) := by
  classical
  obtain ⟨T₀, g, hgproper, hgsurjective, n, j, hj, hbase⟩ :=
    HodgeAtoms.chow_lemma_quasi_projective_cover ℂ Y.left Y.hom
  let T : Over (Spec ↧ℂ) := Over.mk (g ≫ Y.hom)
  let f : T ⟶ Y := Over.homMk g (by rfl)
  have hTproper : IsProper T.hom := by
    change IsProper (g ≫ Y.hom)
    letI : IsProper g := hgproper
    infer_instance
  have hTprojective : IsProjective T.hom :=
    HodgeAtoms.proper_quasi_projective_is_projective T hTproper n j hj (by
      simpa [T] using hbase)
  have hpoints : Function.Surjective (Point.map f) :=
    HodgeAtoms.surjective_complex_points T Y f
      (by change LocallyOfFiniteType g; letI : IsProper g := hgproper; infer_instance)
      (by change Surjective g; exact hgsurjective)
  exact ⟨T, hTprojective, f, hgproper, hpoints⟩

/-! Proper complex schemes admit projective algebraic dominations by Chow's lemma.  The induced
map on complex points is continuous, and its source is compact by projective analytification. -/





end HodgeAtoms
