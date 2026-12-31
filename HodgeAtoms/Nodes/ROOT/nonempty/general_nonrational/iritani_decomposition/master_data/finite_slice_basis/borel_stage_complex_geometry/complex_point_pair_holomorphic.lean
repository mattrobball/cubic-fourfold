module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Composition
import Mathlib.RingTheory.TensorProduct.Basic
import StacksFrontier.AlgebraicGeometry.Descent.Modules.AlgebraDescentFromPushout

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Manifold ContDiff AlgebraicGeometry TensorProduct

/-- For smooth complex schemes, the pairing of complex points into the product is
holomorphic: the universal point of the product, obtained from a pair of complex points,
is holomorphic for the canonical complex manifold structures. The product is automatically
smooth of relative dimension e + d. -/
@[blueprint "complex_point_pair_holomorphic"]
theorem complex_point_pair_holomorphic {X Y : Over (Spec ↧ℂ)} {d e : ℕ}
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    [SmoothOfRelativeDimension (e + d) (X ⊗ Y).hom] :
    ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin (e + d) → ℂ) ω
      (fun z : ComplexPoint X × ComplexPoint Y =>
        show Point ℂ (X ⊗ Y) from CartesianMonoidalCategory.lift z.1 z.2) := by
  intro z
  let f : ComplexPoint X × ComplexPoint Y → Point ℂ (X ⊗ Y) :=
    fun w => lift w.1 w.2
  let p₁ : (X ⊗ Y) ⟶ X := fst X Y
  let p₂ : (X ⊗ Y) ⟶ Y := snd X Y
  have hpull : IsPullback p₁.left p₂.left X.hom Y.hom :=
    Over.isPullback_of_binaryFan_isLimit (Limits.BinaryFan.mk p₁ p₂)
      (tensorProductIsBinaryProduct X Y)
  have hpair_fst (w : ComplexPoint X × ComplexPoint Y) :
      Point.map p₁ (f w) = w.1 := by
    simp [Point.map, f, p₁, lift_fst]
  have hpair_snd (w : ComplexPoint X × ComplexPoint Y) :
      Point.map p₂ (f w) = w.2 := by
    simp [Point.map, f, p₂, lift_snd]
  have hf_cont : Continuous f := by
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
        (continuous_subtypeVal : Continuous (Subtype.val : Point.OverOpen A → ComplexPoint X))
      convert hopen using 1
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff]
      exact (and_iff_right x.2).symm
    have hrectangle (A : X.left.Opens) (B : Y.left.Opens) (hA : IsAffineOpen A)
        (hB : IsAffineOpen B) :
        let W := p₁.left ⁻¹ᵁ A ⊓ p₂.left ⁻¹ᵁ B
        IsAffineOpen W ∧ ∀ t : Γ((X ⊗ Y).left, W),
          ContinuousOn (fun x => Point.evaluate W t (f x))
            (Point.overOpen A ×ˢ Point.overOpen B) := by
      let W := p₁.left ⁻¹ᵁ A ⊓ p₂.left ⁻¹ᵁ B
      let D : Set (ComplexPoint X × ComplexPoint Y) := Point.overOpen A ×ˢ Point.overOpen B
      have hW (x : D) : f x.1 ∈ Point.overOpen W := by
        constructor
        · exact (Point.mem_overOpen_map_iff p₁ (f x.1) A).mp
            (by rw [hpair_fst]; exact x.2.1)
        · exact (Point.mem_overOpen_map_iff p₂ (f x.1) B).mp
            (by rw [hpair_snd]; exact x.2.2)
      have hAtop : A ≤ X.hom ⁻¹ᵁ ⊤ := by simp
      have hBtop : B ≤ Y.hom ⁻¹ᵁ ⊤ := by simp
      let q := pushoutSection hpull hBtop hAtop (show W = _ from rfl)
      have : IsIso q := isIso_pushoutSection_of_isAffineOpen hpull hBtop hAtop rfl
        (isAffineOpen_top (Spec ↧ℂ)) hB hA
      have hWAff : IsAffineOpen W := by
        let : IsAffine A.toScheme := hA
        let : IsAffine B.toScheme := hB
        let : IsAffine (⊤ : (Spec ↧ℂ).Opens).toScheme := isAffineOpen_top (Spec ↧ℂ)
        exact IsAffine.of_isPullback (Scheme.Hom.isPullback_resLE hpull hBtop hAtop rfl)
      let E : D → (Γ((X ⊗ Y).left, W) ⟶ ↧ℂ) := fun x =>
        Point.evaluationHom W ⟨f x.1, hW x⟩
      have hE₁ : Continuous (fun x : D =>
          p₁.left.appLE A W inf_le_left ≫ E x) := by
        have hc := (hevaluation X A).comp
          ((continuous_fst.comp continuous_subtypeVal).subtype_mk fun x : D => x.2.1)
        convert hc using 1
        funext x
        apply CommRingCat.hom_ext
        ext t
        change (p₁.left.appLE A W inf_le_left ≫ E x) t =
          Point.evaluationHom A ⟨x.1.1, x.2.1⟩ t
        rw [CommRingCat.comp_apply]
        change (Point.evaluationHom W ⟨f x.1, hW x⟩).hom
          (p₁.left.appLE A W inf_le_left t) =
          (Point.evaluationHom A ⟨x.1.1, x.2.1⟩).hom t
        rw [heval, heval]
        dsimp only [Subtype.coe_mk]
        rw [← hpair_fst x.1, Point.evaluate_map]
        exact (Point.evaluate_res inf_le_left (p₁.left.app A t) (f x.1) (hW x)).symm
      have hE₂ : Continuous (fun x : D =>
          p₂.left.appLE B W inf_le_right ≫ E x) := by
        have hc := (hevaluation Y B).comp
          ((continuous_snd.comp continuous_subtypeVal).subtype_mk fun x : D => x.2.2)
        convert hc using 1
        funext x
        apply CommRingCat.hom_ext
        ext t
        change (p₂.left.appLE B W inf_le_right ≫ E x) t =
          Point.evaluationHom B ⟨x.1.2, x.2.2⟩ t
        rw [CommRingCat.comp_apply]
        change (Point.evaluationHom W ⟨f x.1, hW x⟩).hom
          (p₂.left.appLE B W inf_le_right t) =
          (Point.evaluationHom B ⟨x.1.2, x.2.2⟩).hom t
        rw [heval, heval]
        dsimp only [Subtype.coe_mk]
        rw [← hpair_snd x.1, Point.evaluate_map]
        exact (Point.evaluate_res inf_le_right (p₂.left.app B t) (f x.1) (hW x)).symm
      have hE : Continuous E := by
        have hind := ((CommRingCat.HomTopology.isEmbedding_pushout (R := ↧ℂ)
          (X.hom.appLE ⊤ A hAtop) (Y.hom.appLE ⊤ B hBtop)).comp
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
      change Continuous (fun x : D => (Point.evaluationHom W ⟨f x.1, hW x⟩).hom t) at hc
      simp only [heval] at hc
      convert hc using 1
      funext x
      rfl
    rw [Point.continuous_iff_analyticSubbasis]
    rintro W ⟨U, s, V, hV, rfl⟩
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨hxU, hxV⟩
    obtain ⟨A, hA, hxA, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := x.1.underlying) (U := ⊤) trivial
    obtain ⟨B, hB, hxB, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := x.2.underlying) (U := ⊤) trivial
    let W := p₁.left ⁻¹ᵁ A ⊓ p₂.left ⁻¹ᵁ B
    let D : Set (ComplexPoint X × ComplexPoint Y) := Point.overOpen A ×ˢ Point.overOpen B
    have hD : IsOpen D := (Point.isOpen_overOpen A).prod (Point.isOpen_overOpen B)
    have hpairW (y : D) : f y.1 ∈ Point.overOpen W := by
      constructor
      · exact (Point.mem_overOpen_map_iff p₁ (f y.1) A).mp
          (by rw [hpair_fst]; exact y.2.1)
      · exact (Point.mem_overOpen_map_iff p₂ (f y.1) B).mp
          (by rw [hpair_snd]; exact y.2.2)
    have hxD : x ∈ D := ⟨hxA, hxB⟩
    obtain ⟨hW, hcont⟩ := hrectangle A B hA hB
    obtain ⟨g, hgle, hxg⟩ := hW.exists_basicOpen_le
      (⟨(f x).underlying, ⟨hxU, hpairW ⟨x, hxD⟩⟩⟩ : (U ⊓ W : (X ⊗ Y).left.Opens))
      (hpairW ⟨x, hxD⟩)
    have hgU : (X ⊗ Y).left.basicOpen g ≤ U := hgle.trans inf_le_left
    obtain ⟨k, a, hka⟩ := Point.exists_evaluate_basicOpen_eq_div hW g
      ((X ⊗ Y).left.presheaf.map (homOfLE hgU).op s)
    let N : Set (ComplexPoint X × ComplexPoint Y) :=
      D ∩ (fun y => Point.evaluate W g (f y)) ⁻¹' ({0}ᶜ : Set ℂ)
    have hN : IsOpen N := (hcont g).isOpen_inter_preimage hD isClosed_singleton.isOpen_compl
    have hNg (y : ComplexPoint X × ComplexPoint Y) (hy : y ∈ N) :
        f y ∈ Point.overOpen ((X ⊗ Y).left.basicOpen g) :=
      (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero g (f y)
        (hpairW ⟨y, hy.1⟩)).mpr hy.2
    have hdiv : ContinuousOn (fun y =>
        Point.evaluate W a (f y) / Point.evaluate W g (f y) ^ k) N :=
      ((hcont a).mono fun _ (h : _ ∈ N) => h.1).div
        (((hcont g).mono fun _ (h : _ ∈ N) => h.1).pow k) fun y hy => pow_ne_zero k hy.2
    let M := N ∩ (fun y =>
      Point.evaluate W a (f y) / Point.evaluate W g (f y) ^ k) ⁻¹' V
    refine ⟨M, ?_, hdiv.isOpen_inter_preimage hN hV, ?_⟩
    · rintro y ⟨hyN, hyV⟩
      refine ⟨hgU (hNg y hyN), ?_⟩
      change Point.evaluate U s (f y) ∈ V
      rw [Point.evaluate_res hgU s (f y) (hNg y hyN), hka (f y) (hNg y hyN)]
      exact hyV
    · have hxN : x ∈ N := ⟨hxD,
        (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero g (f x)
          (hpairW ⟨x, hxD⟩)).mp hxg⟩
      refine ⟨hxN, ?_⟩
      change Point.evaluate W a (f x) / Point.evaluate W g (f x) ^ k ∈ V
      rw [← hka (f x) hxg, ← Point.evaluate_res hgU s (f x) hxg]
      exact hxV
  change ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
    𝓘(ℂ, Fin (e + d) → ℂ) ω f z
  refine (contMDiffAt_iff
      (I := 𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
      (I' := 𝓘(ℂ, Fin (e + d) → ℂ))).2 ⟨hf_cont.continuousAt, ?_⟩
  rw [ModelWithCorners.range_prod, ModelWithCorners.range_eq_univ, ModelWithCorners.range_eq_univ,
    Set.univ_prod_univ, contDiffWithinAt_univ]
  let cX := ComplexPoint.localChart X d z.1
  let cY := ComplexPoint.localChart Y e z.2
  let cZ := ComplexPoint.localChart (X ⊗ Y) (e + d) (f z)
  let p0 : (Fin d → ℂ) × (Fin e → ℂ) := (cX z.1, cY z.2)
  have hcx : chartAt (Fin d → ℂ) z.1 = cX := rfl
  have hcy : chartAt (Fin e → ℂ) z.2 = cY := rfl
  have hcz : chartAt (Fin (e + d) → ℂ) (f z) = cZ := rfl
  have hsym (p : (Fin d → ℂ) × (Fin e → ℂ)) :
      (extChartAt ((𝓘(ℂ, Fin d → ℂ)).prod (𝓘(ℂ, Fin e → ℂ))) z).symm p =
        (cX.symm p.1, cY.symm p.2) := by
    rw [extChartAt_prod, congrFun (PartialEquiv.prod_coe_symm
      (extChartAt 𝓘(ℂ, Fin d → ℂ) z.1) (extChartAt 𝓘(ℂ, Fin e → ℂ) z.2)) p]
    simp [hcx, hcy]
  have hfwd (q : Point ℂ (X ⊗ Y)) :
      extChartAt (𝓘(ℂ, Fin (e + d) → ℂ)) (f z) q = cZ q := by
    simp [hcz]
  have hrepr :
      (extChartAt (𝓘(ℂ, Fin (e + d) → ℂ)) (f z) ∘ f ∘
        (extChartAt ((𝓘(ℂ, Fin d → ℂ)).prod (𝓘(ℂ, Fin e → ℂ))) z).symm) =
      fun p => cZ (f (cX.symm p.1, cY.symm p.2)) := by
    funext p
    rw [Function.comp_apply, Function.comp_apply, hsym, hfwd]
  have hpt : extChartAt ((𝓘(ℂ, Fin d → ℂ)).prod (𝓘(ℂ, Fin e → ℂ))) z z = p0 := by
    rw [extChartAt_prod, congrFun (PartialEquiv.prod_coe
      (extChartAt 𝓘(ℂ, Fin d → ℂ) z.1) (extChartAt 𝓘(ℂ, Fin e → ℂ) z.2)) z]
    simp [p0, hcx, hcy]
  rw [hrepr, hpt]
  apply AnalyticAt.contDiffAt
  apply AnalyticAt.pi
  intro i
  let DZ := ComplexPoint.localEtaleCoordinates (X ⊗ Y) (e + d) (f z)
  let V := DZ.ambientCoordinateOpen
  let s := DZ.ambientCoordinateSection i
  have hfs : f z ∈ cZ.source := ComplexPoint.mem_localChart_source _ _ _
  have hVz : f z ∈ Point.overOpen V := by
    have hmem := ComplexPoint.mem_coordinateNeighborhood_of_mem_localChart_source
      (X ⊗ Y) (e + d) (f z) (f z) hfs
    simpa only [DZ, V, LocalEtaleCoordinates.ambientCoordinateOpen,
      Scheme.Opens.ι_image_top] using hmem
  have hchartSymm : ContinuousAt (fun p : (Fin d → ℂ) × (Fin e → ℂ) =>
      (cX.symm p.1, cY.symm p.2)) p0 := by
    refine ContinuousAt.prodMk ?_ ?_
    · have hfst : ContinuousAt (fun p : (Fin d → ℂ) × (Fin e → ℂ) => p.1) p0 :=
        continuous_fst.continuousAt
      have hsym : ContinuousAt cX.symm p0.1 :=
        cX.continuousAt_symm (by
          simpa [p0] using cX.map_source (ComplexPoint.mem_localChart_source X d z.1))
      exact hsym.comp hfst
    · have hsnd : ContinuousAt (fun p : (Fin d → ℂ) × (Fin e → ℂ) => p.2) p0 :=
        continuous_snd.continuousAt
      have hsym : ContinuousAt cY.symm p0.2 :=
        cY.continuousAt_symm (by
          simpa [p0] using cY.map_source (ComplexPoint.mem_localChart_source Y e z.2))
      exact hsym.comp hsnd
  have hchartSymm_p0 : (cX.symm p0.1, cY.symm p0.2) = z := by
    apply Prod.ext
    · exact cX.left_inv (ComplexPoint.mem_localChart_source X d z.1)
    · exact cY.left_inv (ComplexPoint.mem_localChart_source Y e z.2)
  have hf_at : ContinuousAt f z := hf_cont.continuousAt
  have hpairedCont : ContinuousAt (f ∘ fun p => (cX.symm p.1, cY.symm p.2)) p0 :=
    ContinuousAt.comp_of_eq hf_at hchartSymm hchartSymm_p0
  -- Evaluation of an affine-rectangle section, read through the source charts, is analytic.
  have hrect_an (A : X.left.Opens) (B : Y.left.Opens) (hA : IsAffineOpen A) (hB : IsAffineOpen B)
      (hzA : z.1 ∈ Point.overOpen A) (hzB : z.2 ∈ Point.overOpen B)
      (t : Γ((X ⊗ Y).left, p₁.left ⁻¹ᵁ A ⊓ p₂.left ⁻¹ᵁ B)) :
      AnalyticAt ℂ (fun p : (Fin d → ℂ) × (Fin e → ℂ) =>
        Point.evaluate (p₁.left ⁻¹ᵁ A ⊓ p₂.left ⁻¹ᵁ B) t
          (f (cX.symm p.1, cY.symm p.2))) p0 := by
    let W := p₁.left ⁻¹ᵁ A ⊓ p₂.left ⁻¹ᵁ B
    have hAtop : A ≤ X.hom ⁻¹ᵁ ⊤ := by simp
    have hBtop : B ≤ Y.hom ⁻¹ᵁ ⊤ := by simp
    let q := pushoutSection hpull hBtop hAtop (show W = _ from rfl)
    have : IsIso q := isIso_pushoutSection_of_isAffineOpen hpull hBtop hAtop rfl
      (isAffineOpen_top (Spec ↧ℂ)) hB hA
    let RS := Γ(Spec ↧ℂ, ⊤)
    let RA := Γ(X.left, A)
    let RB := Γ(Y.left, B)
    let : Algebra RS RA := (X.hom.appLE ⊤ A hAtop).hom.toAlgebra
    let : Algebra RS RB := (Y.hom.appLE ⊤ B hBtop).hom.toAlgebra
    have hpush : IsPushout (CommRingCat.ofHom (algebraMap RS RA))
        (CommRingCat.ofHom (algebraMap RS RB))
        (Limits.pushout.inl (X.hom.appLE ⊤ A hAtop) (Y.hom.appLE ⊤ B hBtop))
        (Limits.pushout.inr (X.hom.appLE ⊤ A hAtop) (Y.hom.appLE ⊤ B hBtop)) :=
      IsPushout.of_hasPushout _ _
    let eT := Stacks.CommRingCat.tensorProductIsoOfIsPushout hpush
    let ψ : RA ⊗[RS] RB → Γ((X ⊗ Y).left, W) := fun r => q.hom (eT.hom.hom r)
    have hsurj : Function.Surjective ψ := by
      intro t
      obtain ⟨u, hu⟩ := (asIso q).commRingCatIsoToRingEquiv.surjective t
      obtain ⟨r, hr⟩ := eT.commRingCatIsoToRingEquiv.surjective u
      refine ⟨r, ?_⟩
      have hq : (asIso q).commRingCatIsoToRingEquiv u = (asIso q).hom.hom u :=
        RingHom.congr_fun (Iso.commRingCatIsoToRingEquiv_toRingHom (asIso q)) u
      have he : eT.commRingCatIsoToRingEquiv r = eT.hom.hom r :=
        RingHom.congr_fun (Iso.commRingCatIsoToRingEquiv_toRingHom eT) r
      dsimp only [ψ]
      rw [(asIso_hom q).symm, ← he, hr, ← hq, hu]
    have heval_add (u v : Γ((X ⊗ Y).left, W)) (pt : Point ℂ (X ⊗ Y)) :
        Point.evaluate W (u + v) pt =
          Point.evaluate W u pt + Point.evaluate W v pt := by
      classical
      by_cases hpt : pt ∈ Point.overOpen W
      · calc Point.evaluate W (u + v) pt
            = (Point.evaluationHom W ⟨pt, hpt⟩).hom (u + v) :=
              (Point.evaluationHom_apply W ⟨pt, hpt⟩ (u + v)).symm
          _ = (Point.evaluationHom W ⟨pt, hpt⟩).hom u +
              (Point.evaluationHom W ⟨pt, hpt⟩).hom v :=
              (Point.evaluationHom W ⟨pt, hpt⟩).hom.map_add u v
          _ = Point.evaluate W u pt + Point.evaluate W v pt := by
              rw [Point.evaluationHom_apply, Point.evaluationHom_apply]
      · rw [Point.evaluate, Point.evaluate, Point.evaluate,
          dite_eq_right (by simpa [Point.overOpen] using hpt),
          dite_eq_right (by simpa [Point.overOpen] using hpt),
          dite_eq_right (by simpa [Point.overOpen] using hpt)]
        simp only [zero_add]
    have heval_mul (u v : Γ((X ⊗ Y).left, W)) (pt : Point ℂ (X ⊗ Y))
        (hpt : pt ∈ Point.overOpen W) :
        Point.evaluate W (u * v) pt =
          Point.evaluate W u pt * Point.evaluate W v pt := by
      calc Point.evaluate W (u * v) pt
          = (Point.evaluationHom W ⟨pt, hpt⟩).hom (u * v) :=
            (Point.evaluationHom_apply W ⟨pt, hpt⟩ (u * v)).symm
        _ = (Point.evaluationHom W ⟨pt, hpt⟩).hom u *
            (Point.evaluationHom W ⟨pt, hpt⟩).hom v :=
            (Point.evaluationHom W ⟨pt, hpt⟩).hom.map_mul u v
        _ = Point.evaluate W u pt * Point.evaluate W v pt := by
            rw [Point.evaluationHom_apply, Point.evaluationHom_apply]
    have hψ_tmul (a : RA) (b : RB) :
        ψ (a ⊗ₜ[RS] b) =
          (p₁.left.appLE A W inf_le_left).hom a * (p₂.left.appLE B W inf_le_right).hom b := by
      have hfac : a ⊗ₜ[RS] b = (a ⊗ₜ[RS] (1 : RB)) * ((1 : RA) ⊗ₜ[RS] b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      let iA := Limits.pushout.inl (X.hom.appLE ⊤ A hAtop) (Y.hom.appLE ⊤ B hBtop)
      let iB := Limits.pushout.inr (X.hom.appLE ⊤ A hAtop) (Y.hom.appLE ⊤ B hBtop)
      have h1 : eT.hom.hom (a ⊗ₜ[RS] (1 : RB)) = iA.hom a :=
        Stacks.CommRingCat.tensorProductIsoOfIsPushout_hom_tmul_one hpush a
      have h2 : eT.hom.hom ((1 : RA) ⊗ₜ[RS] b) = iB.hom b :=
        Stacks.CommRingCat.tensorProductIsoOfIsPushout_hom_one_tmul hpush b
      have hL : q.hom (iA.hom a) = (p₁.left.appLE A W inf_le_left).hom a := by
        rw [← CommRingCat.comp_apply, Limits.pushout.inl_desc]
      have hR : q.hom (iB.hom b) = (p₂.left.appLE B W inf_le_right).hom b := by
        rw [← CommRingCat.comp_apply, Limits.pushout.inr_desc]
      have hmul_e := map_mul eT.hom.hom (a ⊗ₜ[RS] (1 : RB)) ((1 : RA) ⊗ₜ[RS] b)
      have hmul_q := map_mul q.hom
        (eT.hom.hom (a ⊗ₜ[RS] (1 : RB))) (eT.hom.hom ((1 : RA) ⊗ₜ[RS] b))
      calc ψ (a ⊗ₜ[RS] b)
          = q.hom (eT.hom.hom ((a ⊗ₜ[RS] (1 : RB)) * ((1 : RA) ⊗ₜ[RS] b))) := by
            rw [hfac]
        _ = q.hom (eT.hom.hom (a ⊗ₜ[RS] (1 : RB)) *
            eT.hom.hom ((1 : RA) ⊗ₜ[RS] b)) := by
            rw [hmul_e]
        _ = q.hom (eT.hom.hom (a ⊗ₜ[RS] (1 : RB))) *
            q.hom (eT.hom.hom ((1 : RA) ⊗ₜ[RS] b)) := by
            rw [hmul_q]
        _ = q.hom (iA.hom a) * q.hom (iB.hom b) := by rw [h1, h2]
        _ = _ := by rw [hL, hR]
    have hevA : ∀ᶠ p in nhds p0, cX.symm p.1 ∈ Point.overOpen A := by
      have hcont : ContinuousAt (fun p : (Fin d → ℂ) × (Fin e → ℂ) => cX.symm p.1) p0 :=
        ContinuousAt.comp (f := fun p : (Fin d → ℂ) × (Fin e → ℂ) => p.1) (g := cX.symm)
          (x := p0)
          (cX.continuousAt_symm (by
            simpa [p0] using cX.map_source (ComplexPoint.mem_localChart_source X d z.1)))
          continuous_fst.continuousAt
      refine hcont ((Point.isOpen_overOpen A).mem_nhds ?_)
      change cX.symm p0.1 ∈ Point.overOpen A
      have hmem : cX.symm p0.1 = z.1 :=
        cX.left_inv (ComplexPoint.mem_localChart_source X d z.1)
      rw [hmem]
      exact hzA
    have hevB : ∀ᶠ p in nhds p0, cY.symm p.2 ∈ Point.overOpen B := by
      have hcont : ContinuousAt (fun p : (Fin d → ℂ) × (Fin e → ℂ) => cY.symm p.2) p0 :=
        ContinuousAt.comp (f := fun p : (Fin d → ℂ) × (Fin e → ℂ) => p.2) (g := cY.symm)
          (x := p0)
          (cY.continuousAt_symm (by
            simpa [p0] using cY.map_source (ComplexPoint.mem_localChart_source Y e z.2)))
          continuous_snd.continuousAt
      refine hcont ((Point.isOpen_overOpen B).mem_nhds ?_)
      change cY.symm p0.2 ∈ Point.overOpen B
      have hmem : cY.symm p0.2 = z.2 :=
        cY.left_inv (ComplexPoint.mem_localChart_source Y e z.2)
      rw [hmem]
      exact hzB
    have hevW : ∀ᶠ p in nhds p0, f (cX.symm p.1, cY.symm p.2) ∈ Point.overOpen W := by
      filter_upwards [hevA, hevB] with p hpA hpB
      constructor
      · exact (Point.mem_overOpen_map_iff p₁ (f (cX.symm p.1, cY.symm p.2)) A).mp
          (by rw [hpair_fst]; exact hpA)
      · exact (Point.mem_overOpen_map_iff p₂ (f (cX.symm p.1, cY.symm p.2)) B).mp
          (by rw [hpair_snd]; exact hpB)
    have heq_pull (a : RA) (p : (Fin d → ℂ) × (Fin e → ℂ))
        (hpW : f (cX.symm p.1, cY.symm p.2) ∈ Point.overOpen W) :
        Point.evaluate W ((p₁.left.appLE A W inf_le_left).hom a)
          (f (cX.symm p.1, cY.symm p.2)) =
        Point.evaluate A a (cX.symm p.1) := by
      have hpt1 : Point.map p₁ (f (cX.symm p.1, cY.symm p.2)) = cX.symm p.1 :=
        hpair_fst _
      conv_rhs => rw [← hpt1]
      rw [Point.evaluate_map]
      exact (Point.evaluate_res inf_le_left (p₁.left.app A a)
        (f (cX.symm p.1, cY.symm p.2)) hpW).symm
    have heq_pullB (b : RB) (p : (Fin d → ℂ) × (Fin e → ℂ))
        (hpW : f (cX.symm p.1, cY.symm p.2) ∈ Point.overOpen W) :
        Point.evaluate W ((p₂.left.appLE B W inf_le_right).hom b)
          (f (cX.symm p.1, cY.symm p.2)) =
        Point.evaluate B b (cY.symm p.2) := by
      have hpt2 : Point.map p₂ (f (cX.symm p.1, cY.symm p.2)) = cY.symm p.2 :=
        hpair_snd _
      conv_rhs => rw [← hpt2]
      rw [Point.evaluate_map]
      exact (Point.evaluate_res inf_le_right (p₂.left.app B b)
        (f (cX.symm p.1, cY.symm p.2)) hpW).symm
    have htargetX : cX z.1 ∈ cX.target :=
      cX.map_source (ComplexPoint.mem_localChart_source X d z.1)
    have htargetY : cY z.2 ∈ cY.target :=
      cY.map_source (ComplexPoint.mem_localChart_source Y e z.2)
    have hmemX : cX.symm (cX z.1) ∈ Point.overOpen A := by
      rw [cX.left_inv (ComplexPoint.mem_localChart_source X d z.1)]
      exact hzA
    have hmemY : cY.symm (cY z.2) ∈ Point.overOpen B := by
      rw [cY.left_inv (ComplexPoint.mem_localChart_source Y e z.2)]
      exact hzB
    suffices ∀ r : RA ⊗[RS] RB, AnalyticAt ℂ (fun p =>
        Point.evaluate W (ψ r) (f (cX.symm p.1, cY.symm p.2))) p0 by
      obtain ⟨r, hr⟩ := hsurj t
      apply AnalyticAt.congr (this r)
      filter_upwards with p
      rw [hr]
    intro r
    refine TensorProduct.inductionOn r ?_ ?_
    · intro a b
      have hAX : AnalyticAt ℂ (fun p : (Fin d → ℂ) × (Fin e → ℂ) =>
          Point.evaluate A a (cX.symm p.1)) p0 :=
        AnalyticAt.comp (f := fun p : (Fin d → ℂ) × (Fin e → ℂ) => p.1) (x := p0)
          (ComplexPoint.analyticAt_localChart_symm_evaluate X d z.1 htargetX A a hmemX)
          ((ContinuousLinearMap.fst ℂ (Fin d → ℂ) (Fin e → ℂ)).analyticAt p0)
      have hBY : AnalyticAt ℂ (fun p : (Fin d → ℂ) × (Fin e → ℂ) =>
          Point.evaluate B b (cY.symm p.2)) p0 :=
        AnalyticAt.comp (f := fun p : (Fin d → ℂ) × (Fin e → ℂ) => p.2) (x := p0)
          (ComplexPoint.analyticAt_localChart_symm_evaluate Y e z.2 htargetY B b hmemY)
          ((ContinuousLinearMap.snd ℂ (Fin d → ℂ) (Fin e → ℂ)).analyticAt p0)
      apply AnalyticAt.congr (hAX.mul hBY)
      filter_upwards [hevW] with p hpW
      rw [hψ_tmul, heval_mul _ _ _ hpW, heq_pull a p hpW, heq_pullB b p hpW, Pi.mul_apply]
    · intro r₁ r₂ hr₁ hr₂
      apply AnalyticAt.congr (hr₁.add hr₂)
      filter_upwards with p
      dsimp only [ψ]
      rw [map_add eT.hom.hom, map_add q.hom, heval_add, Pi.add_apply]
  obtain ⟨A, hA, hzA, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := z.1.underlying) (U := ⊤) trivial
  obtain ⟨B, hB, hzB, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := z.2.underlying) (U := ⊤) trivial
  let W := p₁.left ⁻¹ᵁ A ⊓ p₂.left ⁻¹ᵁ B
  have hAtop : A ≤ X.hom ⁻¹ᵁ ⊤ := by simp
  have hBtop : B ≤ Y.hom ⁻¹ᵁ ⊤ := by simp
  have hWaff : IsAffineOpen W := by
    let : IsAffine A.toScheme := hA
    let : IsAffine B.toScheme := hB
    let : IsAffine (⊤ : (Spec ↧ℂ).Opens).toScheme := isAffineOpen_top (Spec ↧ℂ)
    exact IsAffine.of_isPullback (Scheme.Hom.isPullback_resLE hpull hBtop hAtop rfl)
  have hWz : f z ∈ Point.overOpen W := by
    constructor
    · exact (Point.mem_overOpen_map_iff p₁ (f z) A).mp (by rw [hpair_fst]; exact hzA)
    · exact (Point.mem_overOpen_map_iff p₂ (f z) B).mp (by rw [hpair_snd]; exact hzB)
  obtain ⟨g, hgle, hxg⟩ := hWaff.exists_basicOpen_le
    (⟨(f z).underlying, ⟨hVz, hWz⟩⟩ : (V ⊓ W : (X ⊗ Y).left.Opens)) hWz
  have hgV : (X ⊗ Y).left.basicOpen g ≤ V := hgle.trans inf_le_left
  obtain ⟨k, a, hka⟩ := Point.exists_evaluate_basicOpen_eq_div hWaff g
    ((X ⊗ Y).left.presheaf.map (homOfLE hgV).op s)
  have hga : AnalyticAt ℂ (fun p =>
      Point.evaluate W a (f (cX.symm p.1, cY.symm p.2))) p0 :=
    hrect_an A B hA hB hzA hzB a
  have hgg : AnalyticAt ℂ (fun p =>
      Point.evaluate W g (f (cX.symm p.1, cY.symm p.2))) p0 :=
    hrect_an A B hA hB hzA hzB g
  have hden : Point.evaluate W g (f (cX.symm p0.1, cY.symm p0.2)) ≠ 0 := by
    rw [hchartSymm_p0]
    exact (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero g (f z) hWz).mp hxg
  have hdiv : AnalyticAt ℂ (fun p =>
      Point.evaluate W a (f (cX.symm p.1, cY.symm p.2)) /
        Point.evaluate W g (f (cX.symm p.1, cY.symm p.2)) ^ k) p0 :=
    hga.div (hgg.pow k) (pow_ne_zero k hden)
  have hevBasic : ∀ᶠ p in nhds p0,
      f (cX.symm p.1, cY.symm p.2) ∈
        Point.overOpen ((X ⊗ Y).left.basicOpen g) := by
    refine hpairedCont.eventually_mem ((Point.isOpen_overOpen _).mem_nhds ?_)
    rw [Function.comp_apply, hchartSymm_p0]
    exact hxg
  have heq_div : (fun p => Point.evaluate V s (f (cX.symm p.1, cY.symm p.2))) =ᶠ[nhds p0]
      fun p => Point.evaluate W a (f (cX.symm p.1, cY.symm p.2)) /
        Point.evaluate W g (f (cX.symm p.1, cY.symm p.2)) ^ k := by
    filter_upwards [hevBasic] with p hp
    rw [Point.evaluate_res hgV s _ hp, hka _ hp]
  have heq_comp : (fun p => cZ (f (cX.symm p.1, cY.symm p.2)) i) =ᶠ[nhds p0]
      fun p => Point.evaluate V s (f (cX.symm p.1, cY.symm p.2)) := by
    have hsrc : (f ∘ fun p => (cX.symm p.1, cY.symm p.2)) p0 ∈ cZ.source := by
      rw [Function.comp_apply, hchartSymm_p0]
      exact hfs
    filter_upwards [hpairedCont.eventually_mem (cZ.open_source.mem_nhds hsrc)] with p hp
    exact ComplexPoint.localChart_apply_component_eq_evaluate (X ⊗ Y) (e + d) (f z)
      (f (cX.symm p.1, cY.symm p.2)) hp i
  exact hdiv.congr ((heq_comp.trans heq_div).symm)
