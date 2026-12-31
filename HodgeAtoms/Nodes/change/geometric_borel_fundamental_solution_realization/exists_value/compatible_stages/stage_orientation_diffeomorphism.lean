/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts.slice.open_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_point_isHomeomorph
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.homogeneous_slices.affine_coordinates
import HodgeAtoms.Nodes.«def».iritani.borel_finrank_le.stage_y
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AnalyticMap
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint Point
open MonoidalCategory CartesianMonoidalCategory HodgeAtoms.Stack
open TauCeti.ComplexProjectiveSpace
open scoped Manifold ContDiff MonObj Topology

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The complex-analytic charts of complex projective space, pulled back along the
homeomorphism from the complex points of the quotient of the standard rank-one stable pair of
stage `s`, belong to the maximal complex-analytic atlas. -/
theorem complexPoint_maximalAtlas_transOpenPartialHomeomorph (v d : ℤ) (s : ℕ)
    (hs : d - v < ((s + 1 : ℕ) : ℤ)) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hs
    let Bq := a.pair.quotient
    letI := a.pair.action
    ∀ [SmoothOfRelativeDimension s Bq.hom]
      (labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (eB : ComplexPoint Bq ≃ₜ borelApproximation PUnit.{1} s)
      (coordinates : ComplexPoint a.pair.torsorObject.E ≃ₜ
        (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)))
      (_ : ∀ (u : ComplexPoint a.pair.torsorObject.E) (j : Fin (s + 1)),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ a.pair.openTorsor.eps).left.appTop
            (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩)))))
      (_ : ∀ u, eB (Point.map a.pair.torsorObject.π u) =
        TauCeti.BalancedProduct.mk ℂˣ (coordinates u) PUnit.unit),
      let h : ComplexPoint Bq ≃ₜ TauCeti.ComplexProjectiveSpace s :=
        eB.trans ((finiteModelProjectiveProjection_point_isHomeomorph s).homeomorph _)
      ∀ φ : OpenPartialHomeomorph (TauCeti.ComplexProjectiveSpace s) (Fin s → ℂ),
        φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin s → ℂ) ω (TauCeti.ComplexProjectiveSpace s) →
        h.transOpenPartialHomeomorph φ
          ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin s → ℂ) ω (ComplexPoint Bq) := by
  intro a Bq
  let _ := a.pair.action
  intro hsmoothBq labels eB coordinates hcoord heB
  let _ := hsmoothBq
  intro h
  classical
  -- The affine `s`-space, where the `i`-th slice lives.
  let A : Over S := Over.mk (complexAffineSpace (Fin s) ↘ S)
  have _ : SmoothOfRelativeDimension s A.hom :=
    AlgebraicGeometry.AffineSpace.smoothOfRelativeDimension_of_card_eq S (Nat.card_fin s)
  -- The slice morphisms and their open immersion properties.
  have hslice : ∀ i : Fin (s + 1), ∃ σ : A ⟶ a.pair.torsorObject.E,
      ∀ j : Fin (s + 1),
        (σ ≫ a.pair.openTorsor.eps).left.appTop
          (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))) =
          i.insertNth (α := fun _ => Γ(A.left, ⊤)) (1 : Γ(A.left, ⊤))
            (AffineSpace.coord S) j :=
    fun i => mkStandardStablePair_rankOne_slice v d s hs i labels
  choose σ hσ using hslice
  have hWopen : ∀ i : Fin (s + 1),
      IsOpenImmersion (σ i ≫ a.pair.torsorObject.π).left :=
    fun i => mkStandardStablePair_rankOne_slice_openImmersion v d s hs i labels (σ i) (hσ i)
  let W : Fin (s + 1) → (A ⟶ Bq) := fun i => σ i ≫ a.pair.torsorObject.π
  let U : Fin (s + 1) → Bq.left.Opens := fun i => (W i).left.opensRange
  -- Each slice is an isomorphism onto the open subscheme `U i`.
  have heo : ∀ i : Fin (s + 1), ∃ eo : A ≅ openScheme Bq (U i),
      eo.hom ≫ openInclusion Bq (U i) = W i := by
    intro i
    have _ := hWopen i
    have hrange : Set.range (W i).left = Set.range (U i).ι := by
      rw [Scheme.Opens.range_ι]
      rfl
    let e := IsOpenImmersion.isoOfRangeEq (W i).left (U i).ι hrange
    have hefac : e.hom ≫ (U i).ι = (W i).left :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    have h₁ : e.hom ≫ (U i).ι ≫ Bq.hom = A.hom := by
      rw [← Category.assoc, hefac]
      exact Over.w (W i)
    refine ⟨Over.isoMk e h₁, ?_⟩
    apply Over.OverMorphism.ext
    simpa [Over.comp_left, Over.isoMk_hom_left, openInclusion] using hefac
  choose eo heoWi using heo
  -- Evaluation of a section along the slice isomorphism.
  have hcoord_map : ∀ (i : Fin (s + 1)) (ã : ComplexPoint A) (j : Fin (s + 1)),
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((Point.map (σ i) ã ≫ a.pair.openTorsor.eps).left.appTop
          (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩)))) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          (ã.left.appTop (i.insertNth (α := fun _ => Γ(A.left, ⊤)) (1 : Γ(A.left, ⊤))
            (AffineSpace.coord S) j)) := by
    intro i ã j
    have hmap : (Point.map (σ i) ã ≫ a.pair.openTorsor.eps).left =
        ã.left ≫ (σ i ≫ a.pair.openTorsor.eps).left := by
      have h1 : Point.map (σ i) ã ≫ a.pair.openTorsor.eps =
          ã ≫ (σ i ≫ a.pair.openTorsor.eps) :=
        Category.assoc ã (σ i) a.pair.openTorsor.eps
      rw [h1]
      exact Over.comp_left ã (σ i ≫ a.pair.openTorsor.eps)
    rw [hmap, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hσ i j]
  -- The coordinate function on `Bq`, via the slice isomorphisms.
  let Φ : Fin (s + 1) → ComplexPoint Bq → (Fin s → ℂ) := fun i z' =>
    if hz : z' ∈ overOpen (U i) then
      affineSpaceEquiv (Fin s)
        (Point.map (eo i).inv (asOpenPoint Bq (U i) z' hz))
    else 0
  have hΦ_spec : ∀ (i : Fin (s + 1)) (z' : ComplexPoint Bq)
      (hz : z' ∈ overOpen (U i)),
      Φ i z' = affineSpaceEquiv (Fin s)
        (Point.map (eo i).inv (asOpenPoint Bq (U i) z' hz)) :=
    fun _ _ hz => dite_eq_left hz
  -- The sections of `Bq` over `U i` whose evaluations are the affine coordinates.
  let sec : ∀ i : Fin (s + 1), Fin s → Γ(Bq.left, (U i).ι ''ᵁ ⊤) := fun i k =>
    ((U i).ι.appIso ⊤).inv ((eo i).inv.left.appTop (AffineSpace.coord S k))
  have hinc : ∀ (i : Fin (s + 1)) (z' : ComplexPoint Bq) (hz : z' ∈ overOpen (U i)),
      Point.map (openInclusion Bq (U i)) (asOpenPoint Bq (U i) z' hz) = z' := by
    intro i z' hz
    apply Over.OverMorphism.ext
    change liftToOpen Bq (U i) z' hz ≫ (U i).ι = z'.left
    exact liftToOpen_fac Bq (U i) z' hz
  have hopen_sub : ∀ (i : Fin (s + 1)) (ã : ComplexPoint A),
      Point.map (W i) ã ∈ overOpen (U i) := by
    intro i ã
    have h1 : Point.map (W i) ã =
        Point.map (openInclusion Bq (U i)) (Point.map (eo i).hom ã) := by
      rw [← map_comp_apply, heoWi i]
    rw [h1]
    change (Point.map (openInclusion Bq (U i)) (Point.map (eo i).hom ã)).underlying ∈ U i
    rw [underlying_map]
    exact (Point.map (eo i).hom ã).underlying.property
  -- Evaluation of the sections at a point of the slice equals the affine coordinates.
  have heval_sec : ∀ (i : Fin (s + 1)) (z' : ComplexPoint Bq)
      (hz : z' ∈ overOpen (U i)) (k : Fin s),
      affineSpaceEquiv (Fin s)
        (Point.map (eo i).inv (asOpenPoint Bq (U i) z' hz)) k =
        evaluate ((U i).ι ''ᵁ ⊤) (sec i k) z' := by
    intro i z' hz k
    set y := asOpenPoint Bq (U i) z' hz
    set t₀ := (eo i).inv.left.appTop (AffineSpace.coord S k)
    rw [affineSpaceEquiv_apply]
    have hmap : (Point.map (eo i).inv y).left = y.left ≫ (eo i).inv.left :=
      Over.comp_left y (eo i).inv
    rw [hmap, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    rw [← evaluate_top_eq_appTop (X := openScheme Bq (U i)) t₀ y,
      ← evaluate_openEquiv Bq (U i) (V := ⊤) t₀ y, hinc i z' hz]
  -- Components of `Φ i` are evaluations of sections, hence holomorphic on `overOpen (U i)`.
  have hcontMDiffOn_Φ : ∀ (i : Fin (s + 1)) (k : Fin s),
      ContMDiffOn 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ) ω (fun z' => Φ i z' k) (overOpen (U i)) := by
    intro i k
    have hraw := contMDiffOn_evaluate (U := Bq) (n := s) ((U i).ι ''ᵁ ⊤) (sec i k)
    have heq : overOpen ((U i).ι ''ᵁ ⊤) = overOpen (U i) := by
      rw [Scheme.Opens.ι_image_top]
    rw [heq] at hraw
    refine hraw.congr ?_
    intro z' hz'
    rw [hΦ_spec i z' hz']
    exact heval_sec i z' hz' k
  have hcontMDiffAt_Φ : ∀ (i : Fin (s + 1)) (z : ComplexPoint Bq)
      (hz : z ∈ overOpen (U i)),
      ContMDiffAt 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin s → ℂ) ω (Φ i) z := by
    intro i z hz
    rw [contMDiffAt_pi_module_iff]
    intro k
    exact (hcontMDiffOn_Φ i k).contMDiffAt ((isOpen_overOpen (U i)).mem_nhds hz)
  -- The coordinates of the slice pull back to the `insertNth` deformation.
  have hval : ∀ (i : Fin (s + 1)) (ã : ComplexPoint A) (j : Fin (s + 1)),
      (coordinates (Point.map (σ i) ã)).val j =
        i.insertNth (α := fun _ => ℂ) (1 : ℂ) (affineSpaceEquiv (Fin s) ã) j := by
    intro i ã j
    have h1 := hcoord (Point.map (σ i) ã) j
    rw [hcoord_map i ã j] at h1
    rw [h1]
    induction j using Fin.succAboveCases i with
    | x =>
        simp only [Fin.insertNth_apply_same, map_one]
    | p k =>
        simp only [Fin.insertNth_apply_succAbove]
        exact (affineSpaceEquiv_apply (Fin s) ã k).symm
  -- The image of a slice point in complex projective space is the affine parametrization.
  have heCp_map : ∀ (i : Fin (s + 1)) (ã : ComplexPoint A),
      h (Point.map (W i) ã) =
        TauCeti.ComplexProjectiveSpace.affineParam i (affineSpaceEquiv (Fin s) ã) := by
    intro i ã
    set g := affineSpaceEquiv (Fin s) ã
    have hval' : ∀ j : Fin (s + 1),
        (coordinates (Point.map (σ i) ã)).val j =
          i.insertNth (α := fun _ => ℂ) (1 : ℂ) g j := hval i ã
    have hw'i : (coordinates (Point.map (σ i) ã)).val i = 1 := by
      rw [hval' i, Fin.insertNth_apply_same]
    have hW_eq : Point.map (W i) ã = Point.map a.pair.torsorObject.π (Point.map (σ i) ã) :=
      (map_comp_apply _ _ _).symm
    have hstep : h (Point.map (W i) ã) =
        finiteModelProjectiveProjection PUnit.{1} s
          (TauCeti.BalancedProduct.mk ℂˣ (coordinates (Point.map (σ i) ã)) PUnit.unit) := by
      dsimp only [h]
      rw [Homeomorph.trans_apply, IsHomeomorph.homeomorph_apply, hW_eq, heB]
    rw [hstep]
    set p₀ := finiteModelProjectiveProjection PUnit.{1} s
      (TauCeti.BalancedProduct.mk ℂˣ (coordinates (Point.map (σ i) ã)) PUnit.unit)
    have hp₀mem : p₀ ∈ TauCeti.ComplexProjectiveSpace.affineOpen i := by
      rw [TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff,
        ratio_finiteModelProjectiveProjection_mk, hw'i, div_one]
      exact one_ne_zero
    rw [← TauCeti.ComplexProjectiveSpace.affineParam_ratio i hp₀mem]
    congr 1
    funext j
    rw [ratio_finiteModelProjectiveProjection_mk, hval' (i.succAbove j),
      Fin.insertNth_apply_succAbove, hw'i, div_one]
  -- Every complex point lies on some slice.
  have hcover : ∀ z : ComplexPoint Bq, ∃ i : Fin (s + 1), z ∈ overOpen (U i) := by
    intro z
    obtain ⟨⟨w, p⟩, hp⟩ := Quotient.exists_rep (eB z)
    obtain rfl : p = PUnit.unit := Subsingleton.elim _ _
    obtain ⟨i, hi⟩ : ∃ i, w.val i ≠ 0 := by
      by_contra hAll
      push Not at hAll
      exact w.property (funext hAll)
    -- Scale `w` so its `i`-th coordinate is `1`, then read off the affine coordinates.
    set g : ℂˣ := Units.mk0 (w.val i)⁻¹ (inv_ne_zero hi)
    set w2 : ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) := g • w with hw2
    have hw2val : ∀ j, w2.val j = (w.val i)⁻¹ * w.val j := fun j => rfl
    have hw2i : w2.val i = 1 := by rw [hw2val]; exact inv_mul_cancel₀ hi
    let ã2 : ComplexPoint A := (affineSpaceEquiv (Fin s)).symm
      (fun k : Fin s => w2.val (i.succAbove k))
    have hww2 : coordinates (Point.map (σ i) ã2) = w2 := by
      apply Subtype.ext
      funext j
      rw [hval i ã2 j]
      induction j using Fin.succAboveCases i with
      | x =>
          simp only [Fin.insertNth_apply_same, hw2i]
      | p k =>
          simp only [Fin.insertNth_apply_succAbove]
          have h2 : affineSpaceEquiv (Fin s) ã2 = fun k : Fin s => w2.val (i.succAbove k) :=
            Equiv.apply_symm_apply _ _
          exact congrFun h2 k
    refine ⟨i, ?_⟩
    have hetz : eB (Point.map (W i) ã2) = eB z := by
      rw [show Point.map (W i) ã2 =
          Point.map a.pair.torsorObject.π (Point.map (σ i) ã2) from
        (map_comp_apply _ _ _).symm]
      rw [heB, hww2, hw2, TauCeti.BalancedProduct.mk_smul_left,
        show g⁻¹ • PUnit.unit = PUnit.unit from Subsingleton.elim _ _]
      exact hp
    have hz : z = Point.map (W i) ã2 := (eB.injective hetz).symm
    rw [hz]
    exact hopen_sub i ã2
  -- Each morphism `W i : A ⟶ Bq` of smooth schemes over `Spec ℂ` is holomorphic on complex points.
  have hcontMDiff_W : ∀ i : Fin (s + 1),
      ContMDiff 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin s → ℂ) ω (Point.map (W i)) := by
    intro i z
    refine (contMDiffAt_iff (I := 𝓘(ℂ, Fin s → ℂ)) (I' := 𝓘(ℂ, Fin s → ℂ))).2
      ⟨(continuous_map (W i)).continuousAt, ?_⟩
    have hz : z ∈ (localChart A s z).source := mem_localChart_source A s z
    have ha := analyticAt_localChart_symm_map A Bq (W i) s s z
      ((localChart A s z).map_source hz)
      (by rw [(localChart A s z).left_inv hz]
          exact mem_localChart_source Bq s (Point.map (W i) z))
    have hX : chartAt (Fin s → ℂ) z = localChart A s z := rfl
    have hY : chartAt (Fin s → ℂ) (Point.map (W i) z) = localChart Bq s (Point.map (W i) z) := rfl
    convert ha.contDiffAt.contDiffWithinAt
    · rw [extChartAt_coe, extChartAt_coe_symm, hX, hY]
      simp [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
    · rw [extChartAt_coe, hX]
      simp [modelWithCornersSelf_coe]
  -- Forward holomorphy at each point.
  have hforward : ContMDiff 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin s → ℂ) ω (fun z : ComplexPoint Bq => h z) := by
    intro z
    obtain ⟨i, hz⟩ := hcover z
    have hf := (contMDiff_affineChart_symm i ω).contMDiffAt (x := Φ i z)
    have hcomp := hf.comp z (hcontMDiffAt_Φ i z hz)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_overOpen (U i)).mem_nhds hz] with z' hz'
    show h z' = (affineChart i).symm (Φ i z')
    rw [hΦ_spec i z' hz']
    have hmap : z' = Point.map (W i)
        (Point.map (eo i).inv (asOpenPoint Bq (U i) z' hz')) := by
      have heo_inv : (eo i).inv ≫ W i = openInclusion Bq (U i) := by
        have h1 := heoWi i
        rw [← h1, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      calc z' = Point.map (openInclusion Bq (U i)) (asOpenPoint Bq (U i) z' hz') :=
            (hinc i z' hz').symm
        _ = Point.map (W i) (Point.map (eo i).inv (asOpenPoint Bq (U i) z' hz')) := by
            rw [← map_comp_apply, heo_inv]
    exact (congrArg h hmap).trans ((heCp_map i _).trans (affineChart_symm_apply i _).symm)
  -- Backward holomorphy at each point.
  have hbackward : ContMDiff 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin s → ℂ) ω
      (fun p : TauCeti.ComplexProjectiveSpace s => h.symm p) := by
    intro p
    obtain ⟨i, hp⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen p
    have hpNhds : TauCeti.ComplexProjectiveSpace.affineOpen i ∈ 𝓝 p :=
      (isOpen_affineOpen i).mem_nhds hp
    have hf₁ : ContMDiffAt 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin s → ℂ) ω
        (TauCeti.ComplexProjectiveSpace.affineChart i) p :=
      (contMDiffOn_affineChart i ω).contMDiffAt hpNhds
    have hf₂ : ContMDiffAt 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin s → ℂ) ω
        (fun v => (affineSpaceEquiv (Fin s)).symm v)
        ((TauCeti.ComplexProjectiveSpace.affineChart i) p) :=
      (affineSpaceHomeomorph_symm_contMDiff s).contMDiffAt
        (x := (TauCeti.ComplexProjectiveSpace.affineChart i) p)
    have hf₃ : ContMDiffAt 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin s → ℂ) ω
        (Point.map (W i))
        ((affineSpaceEquiv (Fin s)).symm
          ((TauCeti.ComplexProjectiveSpace.affineChart i) p)) :=
      (hcontMDiff_W i).contMDiffAt
    have hg' : ContMDiffAt 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin s → ℂ) ω
        (fun p' : TauCeti.ComplexProjectiveSpace s =>
          Point.map (W i) ((affineSpaceEquiv (Fin s)).symm
            ((TauCeti.ComplexProjectiveSpace.affineChart i) p'))) p :=
      hf₃.comp p (hf₂.comp p hf₁)
    refine hg'.congr_of_eventuallyEq ?_
    filter_upwards [hpNhds] with p' hp'
    show h.symm p' = Point.map (W i) ((affineSpaceEquiv (Fin s)).symm
      ((TauCeti.ComplexProjectiveSpace.affineChart i) p'))
    have hback : h (Point.map (W i) ((affineSpaceEquiv (Fin s)).symm
        ((TauCeti.ComplexProjectiveSpace.affineChart i) p'))) = p' := by
      rw [heCp_map i, Equiv.apply_symm_apply, ← affineChart_symm_apply]
      exact (affineChart i).left_inv (by rw [affineChart_source]; exact hp')
    exact h.injective ((h.apply_symm_apply p').trans hback.symm)
  -- The pulled-back charts lie in the maximal atlas by holomorphy of both maps.
  intro φ hφ
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  constructor
  · show ContMDiffOn 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin s → ℂ) ω
        (fun x => φ (h x)) (h ⁻¹' φ.source)
    exact (contMDiffOn_of_mem_maximalAtlas hφ).comp hforward.contMDiffOn (fun x hx => hx)
  · show ContMDiffOn 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin s → ℂ) ω
        (fun y => h.symm (φ.symm y)) φ.target
    exact (hbackward.contMDiffOn (s := Set.univ)).comp (contMDiffOn_symm_of_mem_maximalAtlas hφ)
      (fun _ _ => Set.mem_univ _)

end HodgeAtoms
