module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_global_sections
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_proj_space
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_proj_triv
import StacksFrontier.AlgebraicGeometry.DeRham.HodgeWeil.HodgeTrivialProjectiveBundle
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.FibreProjectiveSpace
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiniteCover
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DirectSum MonoidalCategory
open Stacks.WeilCohomology Stacks.WeilCohomology.SmoothProjectiveScheme

namespace HodgeAtoms.BettiWeil

/-- Evaluation of a finite sum in a direct sum at an index `k`. -/
private theorem directSum_finset_sum_apply {ι κ : Type*} [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)]
    (s : Finset κ) (f : κ → ⨁ i, M i) (i : ι) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, (f a) i := by
  change (DirectSum.component ℚ ι M i) (∑ a ∈ s, f a) = ∑ a ∈ s, (DirectSum.component ℚ ι M i) (f a)
  exact map_sum (DirectSum.component ℚ ι M i) f s

/-- Every power of a degree-2 Betti cohomology class is concentrated in degree `2n`. -/
private theorem directSum_of_two_pow_eq (Z : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (c : bettiNatPiece Z 2) (n : ℕ) :
    ∃ v : bettiNatPiece Z (2 * n),
      (DirectSum.of (bettiNatPiece Z) 2 c) ^ n = DirectSum.of (bettiNatPiece Z) (2 * n) v := by
  induction n with
  | zero =>
    refine ⟨(bettiSpace Z).singularCohomologyZeroOne (k := ℚ), ?_⟩
    rw [pow_zero]
    exact TopCat.one_singularCohomology (bettiSpace Z)
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨(bettiSpace Z).singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * n) 2 (2 * (n + 1)) rfl v c, ?_⟩
    rw [pow_succ, hv]
    exact TopCat.of_mul_of_singularCohomology (bettiSpace Z) v c

/-- Relating `tateTwistCoordinates (LinearEquiv.refl ℚ ℚ) 1` to `bettiUntwist _ 1` by a nonzero
rational scalar, using naturality in `V`. -/
private theorem tateTwistCoordinates_eq_smul_bettiUntwist :
    ∃ u : ℚ, u ≠ 0 ∧ ∀ (V : Type 0) [AddCommGroup V] [Module ℚ V] (z : tateTwist ℚ ℚ V 1),
      tateTwistCoordinates (tateLineCoordinate (Module.finrank_self ℚ)) 1 z =
        u • bettiUntwist V 1 z := by
  let e1 := tateTwistCoordinates (tateLineCoordinate (Module.finrank_self ℚ)) (V := ℚ) 1
  let e2 := bettiUntwist ℚ 1
  let u : ℚ := e1 (e2.symm 1)
  have hu : u ≠ 0 := by
    intro h0
    have h1 : e2.symm 1 = 0 := e1.injective (h0.trans (map_zero e1).symm)
    have h2 : (1 : ℚ) = 0 := by
      have := congrArg e2 h1
      simp [e2] at this
    exact one_ne_zero h2
  refine ⟨u, hu, fun V _ _ z => ?_⟩
  let v : V := bettiUntwist V 1 z
  let f : ℚ →ₗ[ℚ] V := LinearMap.toSpanSingleton ℚ V v
  have hz : z = tateTwistMap (L := ℚ) f 1 (e2.symm 1) := by
    apply (bettiUntwist V 1).injective
    rw [bettiUntwist_tateTwistMap]
    change v = f (e2 (e2.symm 1))
    simp [f]
  rw [hz, tateTwistCoordinates_map, bettiUntwist_tateTwistMap]
  change f u = u • f (e2 (e2.symm 1))
  simp [f]

/-- Abstract graded Leray-Hirsch assembly: if a map `Φ : (Fin (r + 1) → ⨁ n, A n) → ⨁ m, B m`
matches degreewise bijections `LH m` on the graded pieces `2i + q = m`, then `Φ` is bijective. -/
private theorem abstractLerayHirsch_bijective (r : ℕ)
    (A B : ℕ → Type 0)
    [∀ n, AddCommGroup (A n)] [∀ n, Module ℚ (A n)]
    [∀ m, AddCommGroup (B m)] [∀ m, Module ℚ (B m)]
    (LH : ∀ m : ℕ,
      (⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m}, { i : Fin (r + 1) // 2 * i.val = pq.1.1 },
        A j.1.1.2) →ₗ[ℚ] B m)
    (hLH : ∀ m, Function.Bijective (LH m))
    (Φ : (Fin (r + 1) → ⨁ n, A n) → ⨁ m, B m)
    (hΦ_deg : ∀ (a : Fin (r + 1) → ⨁ n, A n) (m : ℕ),
      (Φ a) m =
        LH m (∑ i : { i : Fin (r + 1) // 2 * i.val ≤ m },
          DirectSum.lof ℚ
            (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m}, { i : Fin (r + 1) // 2 * i.val = pq.1.1 })
            (fun j => A j.1.1.2)
            ⟨⟨(2 * i.1.val, m - 2 * i.1.val), by omega⟩, ⟨i.1, rfl⟩⟩
            (a i.1 (m - 2 * i.1.val)))) :
    Function.Bijective Φ := by
  classical
  refine ⟨fun a b hab => ?_, fun c => ?_⟩
  · funext i
    apply DirectSum.ext
    intro q
    have hdeg := congrArg (fun x : ⨁ m, B m => x (2 * i.val + q)) hab
    rw [hΦ_deg a (2 * i.val + q), hΦ_deg b (2 * i.val + q)] at hdeg
    have heq := (hLH (2 * i.val + q)).1 hdeg
    have hcoeff := congrArg (fun x => x ⟨⟨(2 * i.val, q), rfl⟩, ⟨i, rfl⟩⟩) heq
    have hsum_val : ∀ (u : Fin (r + 1) → ⨁ n, A n),
        (∑ k : { k : Fin (r + 1) // 2 * k.val ≤ 2 * i.val + q },
          DirectSum.lof ℚ
            (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = 2 * i.val + q},
              { i : Fin (r + 1) // 2 * i.val = pq.1.1 })
            (fun j => A j.1.1.2)
            ⟨⟨(2 * k.1.val, 2 * i.val + q - 2 * k.1.val), by omega⟩, ⟨k.1, rfl⟩⟩
            (u k.1 (2 * i.val + q - 2 * k.1.val)))
          ⟨⟨(2 * i.val, q), rfl⟩, ⟨i, rfl⟩⟩ = u i q := by
      intro u
      rw [directSum_finset_sum_apply]
      let i' : { k : Fin (r + 1) // 2 * k.val ≤ 2 * i.val + q } := ⟨i, by omega⟩
      rw [Finset.sum_eq_single i'
        (fun k _ hki => by
          have hne : (⟨⟨(2 * k.1.val, 2 * i.val + q - 2 * k.1.val), by omega⟩, ⟨k.1, rfl⟩⟩ :
              Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = 2 * i.val + q},
                { i : Fin (r + 1) // 2 * i.val = pq.1.1 }) ≠
              ⟨⟨(2 * i.val, q), rfl⟩, ⟨i, rfl⟩⟩ := by
            intro heq'
            apply hki
            apply Subtype.ext
            have h1 := congrArg (fun z => z.1.1.1) heq'
            dsimp only [i'] at h1 ⊢
            exact Fin.ext (by omega)
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne)])
        (fun h => (h (Finset.mem_univ i')).elim)]
      rw [DirectSum.lof_eq_of]
      dsimp only [i']
      have hof : ∀ (q' : ℕ) (hp : 2 * i.val + q' = 2 * i.val + q),
          (DirectSum.of (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = 2 * i.val + q},
              { i : Fin (r + 1) // 2 * i.val = pq.1.1 } => A j.1.1.2)
            ⟨⟨(2 * i.val, q'), hp⟩, ⟨i, rfl⟩⟩ (u i q'))
            ⟨⟨(2 * i.val, q), rfl⟩, ⟨i, rfl⟩⟩ = u i q := by
        intro q' hp
        have hqq' : q' = q := by omega
        subst hqq'
        exact DirectSum.of_eq_same _ _
      exact hof (2 * i.val + q - 2 * i.val) (by omega)
    rw [hsum_val a, hsum_val b] at hcoeff
    exact hcoeff
  · let pre : ∀ m : ℕ,
        ⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m}, { i : Fin (r + 1) // 2 * i.val = pq.1.1 },
          A j.1.1.2 := fun m => ((hLH m).2 (c m)).choose
    have hpre : ∀ m : ℕ, LH m (pre m) = c m := fun m => ((hLH m).2 (c m)).choose_spec
    let a : Fin (r + 1) → ⨁ n, A n := fun i =>
      ∑ m ∈ c.support,
        if h : 2 * i.val ≤ m then
          DirectSum.of A (m - 2 * i.val)
            (pre m ⟨⟨(2 * i.val, m - 2 * i.val), by omega⟩, ⟨i, rfl⟩⟩)
        else 0
    refine ⟨a, DirectSum.ext fun m => ?_⟩
    rw [hΦ_deg a m]
    by_cases hm : m ∈ c.support
    · have hsum_eq : (∑ i : { i : Fin (r + 1) // 2 * i.val ≤ m },
          DirectSum.lof ℚ
            (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m}, { i : Fin (r + 1) // 2 * i.val = pq.1.1 })
            (fun j => A j.1.1.2)
            ⟨⟨(2 * i.1.val, m - 2 * i.1.val), by omega⟩, ⟨i.1, rfl⟩⟩
            (a i.1 (m - 2 * i.1.val))) = pre m := by
        apply DirectSum.ext
        rintro ⟨⟨⟨d, q⟩, hdq⟩, ⟨i, hi⟩⟩
        dsimp only at hdq hi
        have hle : 2 * i.val ≤ m := by omega
        have hdm : d = 2 * i.val := hi.symm
        have hqm : q = m - 2 * i.val := by omega
        subst hdm hqm
        rw [directSum_finset_sum_apply]
        let i' : { i : Fin (r + 1) // 2 * i.val ≤ m } := ⟨i, hle⟩
        rw [Finset.sum_eq_single i'
          (fun k _ hki => by
            have hne : (⟨⟨(2 * k.1.val, m - 2 * k.1.val), by omega⟩, ⟨k.1, rfl⟩⟩ :
                Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m},
                  { i : Fin (r + 1) // 2 * i.val = pq.1.1 }) ≠
                ⟨⟨(2 * i.val, m - 2 * i.val), hdq⟩, ⟨i, hi⟩⟩ := by
              intro heq'
              apply hki
              apply Subtype.ext
              have h1 := congrArg (fun z => z.1.1.1) heq'
              dsimp only [i'] at h1 ⊢
              exact Fin.ext (by omega)
            rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne)])
          (fun h => (h (Finset.mem_univ i')).elim)]
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
        simp only [a, i']
        rw [directSum_finset_sum_apply]
        rw [Finset.sum_eq_single m
          (fun m' _ hm' => by
            split_ifs with hle'
            · have hne : m' - 2 * i.val ≠ m - 2 * i.val := by omega
              rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne)]
            · rfl)
          (fun h => (h hm).elim)]
        rw [dite_eq_left_of_eq_true (eq_true hle), DirectSum.of_eq_same]
      rw [hsum_eq, hpre m]
    · have hcm0 : c m = 0 := DFinsupp.notMem_support_iff.1 hm
      have hsum0 : (∑ i : { i : Fin (r + 1) // 2 * i.val ≤ m },
          DirectSum.lof ℚ
            (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m}, { i : Fin (r + 1) // 2 * i.val = pq.1.1 })
            (fun j => A j.1.1.2)
            ⟨⟨(2 * i.1.val, m - 2 * i.1.val), by omega⟩, ⟨i.1, rfl⟩⟩
            (a i.1 (m - 2 * i.1.val))) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hai0 : a i.1 (m - 2 * i.1.val) = 0 := by
          simp only [a]
          rw [directSum_finset_sum_apply]
          apply Finset.sum_eq_zero
          intro m' hm'
          split_ifs with hle'
          · have hne : m' - 2 * i.1.val ≠ m - 2 * i.1.val := by
              intro h
              have : m' = m := by omega
              exact hm (this ▸ hm')
            rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne)]
          · rfl
        rw [hai0, map_zero]
      rw [hsum0, map_zero, hcm0]

/-- **Axiom (A3)**: the projective bundle formula for rational Betti cohomology. -/
theorem betti_projectiveBundleAxiom : bettiFirstChernClassData.ProjectiveBundleAxiom := by
  intro X E r hE
  classical
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank E (r + 1) := hE
  have := Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree E (r + 1)
  let P := SmoothProjectiveScheme.bundle X E r
  let π : P ⟶ X := SmoothProjectiveScheme.bundleProj X E r
  let pTop : bettiSpace P ⟶ bettiSpace X := bettiMap π
  let hTw_ag := Stacks.Chow.isInvertible_bundleTwist E
  let hTw := (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
    P.obj.left.presheaf P.obj.left.ringCatSheaf.property (Stacks.Chow.bundleTwist E)).2 hTw_ag
  let ξ : bettiNatPiece P 2 := bettiC1OfSheaf P (Stacks.Chow.bundleTwist E) hTw
  let ξRing : bettiCohomology P := DirectSum.of (bettiNatPiece P) 2 ξ
  let ι : ℕ → Type 0 := fun d => { i : Fin (r + 1) // 2 * i.val = d }
  let eClass : ∀ d, ι d → bettiNatPiece P d := fun d j => (ξRing ^ j.1.val) d
  let Pr := Stacks.WeilDeRham.projectiveSpace ℂ r
  let hTwPr := (Stacks.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible
    Pr.obj.left.presheaf Pr.obj.left.ringCatSheaf.property
    (Stacks.ProjectiveBundleDeRham.projectiveTwistOne ℂ r)).2
    (Stacks.ProjectiveBundleDeRham.isInvertible_projectiveTwistOne ℂ r)
  have hTrivAt := fun x : bettiSpace X => bettiBundleTrivializationAt X E r x
  choose tAt hxAt hfibAt using hTrivAt
  have : AlgebraicGeometry.IsProjective X.obj.hom := bettiIsProjective X
  have : CompactSpace (bettiSpace X) := IsProjective.complexPoint_compactSpace
  have hcov_all : (Set.univ : Set (bettiSpace X)) ⊆ ⋃ x : bettiSpace X, (tAt x).baseSet :=
    fun x _ => Set.mem_iUnion.2 ⟨x, hxAt x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (tAt x).baseSet)
    (fun x => (tAt x).open_baseSet) hcov_all
  have hs_univ : (⋃ x ∈ s, (tAt x).baseSet) = Set.univ :=
    Set.eq_univ_of_univ_subset hs
  have hLH : ∀ m : ℕ, Function.Bijective (TopCat.lerayHirsch pTop m eClass) := by
    intro m
    refine TopCat.lerayHirsch_bijective_of_trivializations (k := ℚ) (p := pTop) (e := eClass)
      s tAt hs_univ m (fun d _ => moduleFinite_bettiHomology Pr d) (fun i _ y hy d _ => ?_) m le_rfl
    obtain ⟨fy, hfyTop, hfyPic⟩ := hfibAt i y hy
    have hpull_e : ∀ j : ι d,
        (TopCat.singularCohomologyMap ((tAt i).fiberInclusion hy) d).hom (eClass d j) =
          ((DirectSum.of (bettiNatPiece Pr) 2
            (bettiC1OfSheaf Pr (Stacks.ProjectiveBundleDeRham.projectiveTwistOne ℂ r) hTwPr)) ^
            j.1.val) d := by
      intro j
      rw [hfyTop]
      have hpull_ring : bettiPull fy ξRing =
          DirectSum.of (bettiNatPiece Pr) 2
            (bettiC1OfSheaf Pr (Stacks.ProjectiveBundleDeRham.projectiveTwistOne ℂ r) hTwPr) := by
        have hA2 := betti_pullbackAxiom fy (Stacks.Chow.bundleTwist E) hTw_ag
        have hA2' := congrArg (bettiUntwist (bettiCohomology Pr) 1) hA2
        rw [bettiUntwist_tateTwistMap, bettiUntwist_bettiC1, bettiUntwist_bettiC1] at hA2'
        have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
            ((toScheme ℂ).obj (bundle X E r)).presheaf
            ((toScheme ℂ).obj (bundle X E r)).ringCatSheaf.property
            (Stacks.Chow.bundleTwist E) := hTw_ag
        have hPicEq : Stacks.WeilCohomology.picardClassOf ((toScheme ℂ).obj Pr)
            ((Scheme.Modules.pullback ((toScheme ℂ).map fy)).obj (Stacks.Chow.bundleTwist E))
            (Stacks.AlgebraicGeometry.SheafOfModules.isInvertible_pullback ((toScheme ℂ).map fy)
              (Stacks.Chow.bundleTwist E)) =
            Stacks.WeilCohomology.picardClassOf Pr.obj.left
              (Stacks.ProjectiveBundleDeRham.projectiveTwistOne ℂ r)
              (Stacks.ProjectiveBundleDeRham.isInvertible_projectiveTwistOne ℂ r) :=
          (Stacks.ProjectiveBundleFibre.pullbackPicardHom_picardClassOf
            fy.hom.left (Stacks.Chow.bundleTwist E) hTw_ag).symm.trans hfyPic
        rw [hPicEq] at hA2'
        have h1 : bettiC1Piece (bundle X E r) (Stacks.WeilCohomology.picardClassOf
            ((toScheme ℂ).obj (bundle X E r)) (Stacks.Chow.bundleTwist E) hTw_ag) = ξ :=
          bettiC1Piece_picardClass P (Stacks.Chow.bundleTwist E) hTw
        have h2 : bettiC1Piece Pr (Stacks.WeilCohomology.picardClassOf Pr.obj.left
            (Stacks.ProjectiveBundleDeRham.projectiveTwistOne ℂ r)
            (Stacks.ProjectiveBundleDeRham.isInvertible_projectiveTwistOne ℂ r)) =
            bettiC1OfSheaf Pr (Stacks.ProjectiveBundleDeRham.projectiveTwistOne ℂ r) hTwPr :=
          bettiC1Piece_picardClass Pr (Stacks.ProjectiveBundleDeRham.projectiveTwistOne ℂ r) hTwPr
        rw [h1, h2] at hA2'
        exact hA2'
      have hpull_pow : bettiPull fy (ξRing ^ j.1.val) = (bettiPull fy ξRing) ^ j.1.val :=
        map_pow (bettiPull fy) ξRing j.1.val
      have hcoeff : ∀ (a : bettiCohomology P),
          (bettiPull fy a) d = (TopCat.singularCohomologyMap (bettiMap fy) d).hom (a d) := by
        intro a
        induction a using DirectSum.induction_on with
        | zero => simp
        | of k v =>
          rw [bettiPull_of]
          by_cases hkd : k = d
          · subst hkd; simp
          · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkd)]
        | add a b ha hb => simp [map_add, ha, hb]
      rw [← hcoeff (ξRing ^ j.1.val), hpull_pow, hpull_ring]
    by_cases hd : Even d ∧ d ≤ 2 * r
    · obtain ⟨k, hk⟩ := hd.1
      have hkr : k ≤ r := by omega
      have h2k : 2 * k = d := by omega
      let j₀ : ι d := ⟨⟨k, by omega⟩, h2k⟩
      have huniq : ∀ j : ι d, j = j₀ := fun j => Subtype.ext (Fin.ext (by
        have := j.property; omega))
      have hne0 : (TopCat.singularCohomologyMap ((tAt i).fiberInclusion hy) d).hom (eClass d j₀) ≠ 0 := by
        rw [hpull_e j₀]
        have hneRing := projectiveSpace_c1_pow_ne_zero r hkr
        intro h0
        apply hneRing
        apply DirectSum.ext
        intro m
        by_cases hmd : m = d
        · subst hmd; exact h0
        · obtain ⟨v, hv⟩ := directSum_of_two_pow_eq Pr
            (bettiC1OfSheaf Pr (Stacks.ProjectiveBundleDeRham.projectiveTwistOne ℂ r) hTwPr) k
          have hm2k : m ≠ 2 * k := by omega
          rw [hv, DirectSum.of_eq_of_ne _ _ _ hm2k]
          rfl
      have hfin1 : Module.finrank ℚ (bettiNatPiece Pr d) = 1 := by
        rw [projectiveSpace_betti_finrank r d, ite_eq_left_iff.mpr (fun h => (h hd).elim)]
      have hLI : LinearIndependent ℚ (fun j : ι d =>
          (TopCat.singularCohomologyMap ((tAt i).fiberInclusion hy) d).hom (eClass d j)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg j
        have hsum : ∑ a : ι d, g a • (TopCat.singularCohomologyMap ((tAt i).fiberInclusion hy) d).hom
            (eClass d a) = g j₀ • (TopCat.singularCohomologyMap ((tAt i).fiberInclusion hy) d).hom
              (eClass d j₀) := by
          rw [Finset.sum_eq_single j₀ (fun a _ ha => (ha (huniq a)).elim)
            (fun h => (h (Finset.mem_univ j₀)).elim)]
        rw [hsum] at hg
        rw [huniq j]
        exact (smul_eq_zero.mp hg).resolve_right hne0
      refine ⟨hLI, ?_⟩
      have hfinV : Module.Finite ℚ (bettiNatPiece Pr d) :=
        Module.finite_of_finrank_pos (by omega)
      have hcard : Fintype.card (ι d) = 1 :=
        Fintype.card_eq_one_iff.2 ⟨j₀, huniq⟩
      have hspan_top : Submodule.span ℚ (Set.range fun j : ι d =>
          (TopCat.singularCohomologyMap ((tAt i).fiberInclusion hy) d).hom (eClass d j)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (by rw [finrank_span_eq_card hLI, hcard, hfin1])
      exact hspan_top.ge
    · have hEmpty : IsEmpty (ι d) := ⟨fun ⟨j, hj⟩ => hd ⟨⟨j.val, by omega⟩, by have := j.isLt; omega⟩⟩
      have hzero : Subsingleton (bettiNatPiece Pr d) := by
        have hmem : ¬ (Even d ∧ d ≤ 2 * r) := hd
        rw [not_and_or, Nat.not_even_iff_odd, not_le] at hmem
        let eTop : bettiSpace Pr ≅ TopCat.of (TauCeti.ComplexProjectiveSpace r) :=
          TopCat.isoOfHomeo (projectiveSpace_homeo_CP r).some
        let eCoh := (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
          (ModuleCat.of ℚ ℚ) d).mapIso eTop.op
        have hz := hmem.elim
          (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd (n := r)
            (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ))
          (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := r)
            (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ))
        exact ⟨fun a b => eCoh.symm.toLinearEquiv.injective
          (@Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz) _ _)⟩
      refine ⟨linearIndependent_empty_type, fun v _ => ?_⟩
      rw [Subsingleton.elim v 0]
      exact Submodule.zero_mem _
  let Φ : (Fin (r + 1) → bettiCohomology X) → bettiCohomology P :=
    fun a => ∑ i : Fin (r + 1), ξRing ^ i.val * bettiPull π (a i)
  have hΦ_deg : ∀ (a : Fin (r + 1) → bettiCohomology X) (m : ℕ),
      (Φ a) m =
        TopCat.lerayHirsch pTop m eClass
          (∑ i : { i : Fin (r + 1) // 2 * i.val ≤ m },
            DirectSum.lof ℚ (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m}, ι pq.1.1)
              (fun j => bettiNatPiece X j.1.1.2)
              ⟨⟨(2 * i.1.val, m - 2 * i.1.val), by omega⟩, ⟨i.1, rfl⟩⟩
              (a i.1 (m - 2 * i.1.val))) := by
    intro a m
    rw [map_sum]
    change (∑ i : Fin (r + 1), ξRing ^ i.val * bettiPull π (a i)) m = _
    rw [directSum_finset_sum_apply]
    have hterm : ∀ i : Fin (r + 1),
        (ξRing ^ i.val * bettiPull π (a i)) m =
          if h : 2 * i.val ≤ m then
            TopCat.lerayHirsch pTop m eClass
              (DirectSum.lof ℚ (Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = m}, ι pq.1.1)
                (fun j => bettiNatPiece X j.1.1.2)
                ⟨⟨(2 * i.val, m - 2 * i.val), by omega⟩, ⟨i, rfl⟩⟩
                (a i (m - 2 * i.val)))
          else 0 := by
      intro i
      have hξi : ξRing ^ i.val =
          DirectSum.of (bettiNatPiece P) (2 * i.val) (eClass (2 * i.val) ⟨i, rfl⟩) := by
        obtain ⟨v, hv⟩ := directSum_of_two_pow_eq P ξ i.val
        have : eClass (2 * i.val) ⟨i, rfl⟩ = v := by
          dsimp only [eClass]
          rw [hv, DirectSum.of_eq_same]
        rw [this, hv]
      rw [hξi]
      induction (a i) using DirectSum.induction_on with
      | zero =>
        simp only [map_zero, mul_zero, DirectSum.zero_apply, dite_eq_ite, ite_self]
      | of q v =>
        rw [bettiPull_of, TopCat.of_mul_of_singularCohomology]
        by_cases hq : 2 * i.val + q = m
        · subst hq
          have hle : 2 * i.val ≤ 2 * i.val + q := by omega
          rw [dite_eq_left_of_eq_true (eq_true hle), TopCat.lerayHirsch_lof]
          have hcup_sub : ∀ (q' : ℕ) (hq' : 2 * i.val + q' = 2 * i.val + q),
              (DirectSum.of (bettiNatPiece P) (2 * i.val + q)
                ((bettiSpace P).singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * i.val) q (2 * i.val + q) rfl
                  (eClass (2 * i.val) ⟨i, rfl⟩)
                  ((TopCat.singularCohomologyMap pTop q).hom v))) (2 * i.val + q) =
              (bettiSpace P).singularCup ℚ (λ_ _).inv (λ_ _).hom q' (2 * i.val) (2 * i.val + q)
                (by omega)
                ((TopCat.singularCohomologyMap pTop q').hom
                  (DirectSum.of (bettiNatPiece X) q v q'))
                (eClass (2 * i.val) ⟨i, rfl⟩) := by
            intro q' hq'
            have hqq' : q' = q := by omega
            subst q'
            rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
            have hc := (bettiSpace P).singularCup_gradedComm_tensorUnit ℚ
              (μ := (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) (by simp [unitors_inv_equal])
              (p := q) (q := 2 * i.val) (n := 2 * i.val + q)
              (by omega) ((TopCat.singularCohomologyMap pTop q).hom v)
              (eClass (2 * i.val) ⟨i, rfl⟩)
            have hsign : (-1 : ℤ) ^ (q * (2 * i.val)) = 1 :=
              Even.neg_one_pow (by rw [mul_comm, mul_assoc]; exact even_two_mul _)
            rw [hsign, one_zsmul] at hc
            exact hc
          exact hcup_sub (2 * i.val + q - 2 * i.val) (by omega)
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hq)]
          split_ifs with hle
          · have hne : q ≠ m - 2 * i.val := by omega
            rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne), map_zero, map_zero]
          · rfl
      | add x y hx hy =>
        simp only [map_add, mul_add, DirectSum.add_apply, hx, hy]
        split_ifs <;> simp
    simp_rw [hterm]
    rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin (r + 1) => 2 * i.val ≤ m) Finset.univ)
      (fun i _ hi => by
        have hnot : ¬ (2 * i.val ≤ m) := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        exact dite_eq_right hnot)]
    refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.1 hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => congrArg Subtype.val h)
      (fun b _ => ⟨b.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, b.2⟩, Subtype.ext rfl⟩)
      (fun i hi => by rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_filter.1 hi).2)])
  have hΦ_bij : Function.Bijective Φ :=
    abstractLerayHirsch_bijective r (bettiNatPiece X) (bettiNatPiece P)
      (fun m => TopCat.lerayHirsch pTop m eClass) hLH Φ hΦ_deg
  obtain ⟨u, hu, hcoord⟩ := tateTwistCoordinates_eq_smul_bettiUntwist
  let eDom : (∀ i : Fin (r + 1), tateTwist ℚ ℚ (bettiCohomology X) (-(i : ℤ))) ≃
      (Fin (r + 1) → bettiCohomology X) :=
    Equiv.piCongrRight fun i =>
      (tateTwistCoordinates (tateLineCoordinate (Module.finrank_self ℚ)) (-(i : ℤ))).toEquiv.trans
        { toFun := fun x => u ^ i.val • x
          invFun := fun x => (u ^ i.val)⁻¹ • x
          left_inv := fun x => by
            dsimp only
            rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero i.val hu), one_smul]
          right_inv := fun x => by
            dsimp only
            rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero i.val hu), one_smul] }
  let eCod : tateTwist ℚ ℚ (bettiCohomology P) 0 ≃ bettiCohomology P :=
    (tateTwistCoordinates (tateLineCoordinate (Module.finrank_self ℚ)) 0).toEquiv
  have hconj : ∀ a, eCod (bettiFirstChernClassData.bundleFormula X E r a) = Φ (eDom a) := by
    intro a
    change tateTwistCoordinates (tateLineCoordinate (Module.finrank_self ℚ)) 0
        (∑ i : Fin (r + 1), tateCup (Module.finrank_self ℚ) (bettiFirstChernClassData.cup P)
          (i : ℕ) (-(i : ℤ)) 0 (by ring)
          (bettiFirstChernClassData.twistPow P (bettiFirstChernClassData.bundleClass X E r) i)
          (bettiFirstChernClassData.pullTw π _ (a i))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have htwPow : ∀ (x : tateTwist ℚ ℚ (bettiCohomology P) 1) (n : ℕ),
        tateTwistCoordinates (tateLineCoordinate (Module.finrank_self ℚ)) (n : ℤ)
          (bettiFirstChernClassData.twistPow P x n) =
        (tateTwistCoordinates (tateLineCoordinate (Module.finrank_self ℚ)) 1 x) ^ n := by
      intro x n
      induction n with
      | zero =>
        dsimp only [FirstChernClassData.twistPow, FirstChernClassData.unitTw]
        push_cast
        rw [tateTwistCoordinates_zero, LinearEquiv.apply_symm_apply, pow_zero]
      | succ n ih =>
        dsimp only [FirstChernClassData.twistPow]
        push_cast
        rw [tateTwistCoordinates_tateCup, ih, pow_succ]
        rfl
    rw [tateTwistCoordinates_tateCup, htwPow, tateTwistCoordinates_map]
    have hc1 : tateTwistCoordinates (tateLineCoordinate (Module.finrank_self ℚ)) 1
        (bettiFirstChernClassData.bundleClass X E r) = u • ξRing := by
      rw [hcoord]
      have h1 : bettiUntwist (bettiCohomology P) 1
          (bettiFirstChernClassData.c₁ P
            (Stacks.WeilCohomology.picardClassOf ((toScheme ℂ).obj P)
              (Stacks.Chow.bundleTwist E) hTw_ag)) = ξRing := by
        rw [bettiUntwist_bettiC1]
        exact congrArg (DirectSum.of (bettiNatPiece P) 2)
          (bettiC1Piece_picardClass P (Stacks.Chow.bundleTwist E) hTw)
      exact congrArg (u • ·) h1
    rw [hc1, smul_pow]
    change (u ^ i.val • ξRing ^ i.val) * bettiPull π
        (tateTwistCoordinates (tateLineCoordinate (Module.finrank_self ℚ)) (-(i : ℤ)) (a i)) =
      ξRing ^ i.val * bettiPull π
        (u ^ i.val • tateTwistCoordinates (tateLineCoordinate (Module.finrank_self ℚ))
          (-(i : ℤ)) (a i))
    rw [smul_mul_assoc, map_smul, mul_smul_comm]
  have hfun : bettiFirstChernClassData.bundleFormula X E r = eCod.symm ∘ Φ ∘ eDom := by
    funext a
    exact eCod.injective (by simp [hconj a])
  rw [hfun]
  exact eCod.symm.bijective.comp (hΦ_bij.comp eDom.bijective)

end HodgeAtoms.BettiWeil
