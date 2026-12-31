module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
public import HodgeAtoms.Nodes.«def».iritani.equivariant_quantum_cohomology_public.equivariantTargetPoincarePairing
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.three_point_component.api
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.three_point_cycle.api
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.homogeneous_slices.api
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.homogeneous_slices.affine_coordinates
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts.slice.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.cap_localization_analytic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Diffeomorph
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.integral_coefficients.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_quantum_cohomology_public.equivariantTargetPoincarePairing.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_quantum_cohomology_public.equivariantTarget_borelStage
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_fibre_integration.pairing_component.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.stage_unit
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.complex_point_pair_holomorphic
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular HodgeAtoms.Stack
open scoped MonObj Manifold ContDiff

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
/-- The equivariant target Poincaré pairing is the restriction of the diagonal descendant
integral to the rank-one torsor slices: the diagonal case of
`equivariantTargetPoincarePairing_eq_of_diagonal`, where the standard slices are open immersions
at the level of the schemes. -/
theorem equivariantTargetPoincarePairing_eq_of_open_slices
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (hopen : ∀ (v d : ℤ) (s : ℕ) (hc : d - v < ((s + 1 : ℕ) : ℤ)) (i : Fin (s + 1)),
      let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
      let A : Over S := Over.mk (ComplexPoint.complexAffineSpace (Fin s) ↘ S)
      letI := a.pair.action
      ∀ (labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
        (σ : A ⟶ a.pair.torsorObject.E),
        (∀ j : Fin (s + 1),
          (σ ≫ a.pair.openTorsor.eps).left.appTop
            (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))) =
            i.insertNth (α := fun _ => Γ(A.left, ⊤)) (1 : Γ(A.left, ⊤))
              (AffineSpace.coord S) j) →
        IsOpenImmersion (σ ≫ a.pair.torsorObject.π).left)
    (a b : BorelCohomologyRing (ComplexPoint Y.over) ℂ) :
    letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    Polynomial.aeval (borelLambda PUnit.{1} ℂ)
        ((geometricBorelFundamentalSolutionRealization Y action).2.choose a b) =
      equivariantTargetPoincarePairing Y action a b := by
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  have inputs := (geometricBorelFundamentalSolutionRealization Y action).2.choose_spec
  obtain ⟨⟨stages, mark, compat, hvalue⟩, _⟩ := inputs.choose_spec.1 a b
  refine hvalue.trans ?_
  rw [equivariantTargetPoincarePairing_eq_borel, EquivariantLoop.borelPoincarePairing_apply]
  apply DirectSum.ext
  intro q
  let m := TopologicalSpace.dim Y.over.left
  let s := q + 2 * m
  let t := m + s
  let : SmoothOfRelativeDimension m Y.over.hom := inferInstance
  let hY := equivariantTarget_borelStage Y action
  obtain ⟨st, h, he⟩ := geometricBorelDescendantIntegral_threePoint_component Y ![a,b,1]
    stages mark compat q s (by dsimp [s]; omega)
  let := st.hausdorff
  let := st.charts
  let := st.compact
  refine he.trans (Eq.trans ?_
    (borelPushforwardToPoint_component_virtual m hY q (a * b) st.orientation h.complexOrientation).symm)
  apply congrArg (borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} q s (by dsimp [s]; omega))
  apply congrArg (fun w : DirectSum ℕ (fun j => ↥(Cohomology ℂ (borelApproximation PUnit s) j)) =>
    (HomologicalComplex.homologyMap
      ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit s)).inv q).hom (w q))
  let := (hY s).choose
  let := (hY s).choose_spec.choose
  let := (hY s).choose_spec.choose_spec.choose
  let := (hY s).choose_spec.choose_spec.choose_spec.1
  obtain ⟨v₀, d₀, hc, W, eB, coordinates, labels, cover, eY, hI, hS, hP, δ, hcoord, hchart, hAlg,
    hz, hp, hpr⟩ := h.threePoint_cycle h.threePoint_dimension.symm
  let a₀ := mkStandardStablePair (k := ℂ) (r := 1) v₀ d₀ (s + 1) hc
  let _ := a₀.pair.action
  let U := a₀.pair.torsorObject.E
  let B := a₀.pair.quotient
  let A : Over S := Over.mk (ComplexPoint.complexAffineSpace (Fin s) ↘ S)
  have hAstr : SmoothOfRelativeDimension s A.hom :=
    AlgebraicGeometry.AffineSpace.smoothOfRelativeDimension_of_card_eq
      (Spec (CommRingCat.of ℂ)) (Nat.card_fin s)
  haveI hAΥ : SmoothOfRelativeDimension (m + s) (A ⊗ Y.over).hom := by
    rw [Over.tensorObj_hom]
    exact inferInstance
  -- Step 3: the map `(w, x) ↦ lift (affineSpaceHomeomorph.symm w) x` is a diffeomorphism onto
  -- the complex points of the tensor product.
  let f : (Fin s → ℂ) × ComplexPoint Y.over → ComplexPoint (A ⊗ Y.over) :=
    fun p => CartesianMonoidalCategory.lift
      ((ComplexPoint.affineSpaceHomeomorph (Fin s)).symm p.1) p.2
  let gFun : ComplexPoint (A ⊗ Y.over) → (Fin s → ℂ) × ComplexPoint Y.over :=
    fun p => (ComplexPoint.affineSpaceHomeomorph (Fin s) (Point.map (fst A Y.over) p),
      Point.map (snd A Y.over) p)
  have hf : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin m → ℂ)) (𝓘(ℂ, Fin (m + s) → ℂ)) ω f := by
    have hpair := complex_point_pair_holomorphic (X := A) (Y := Y.over) (d := s) (e := m)
    have h1 : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin m → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin m → ℂ)) ω
        (fun p : (Fin s → ℂ) × ComplexPoint Y.over =>
          ((ComplexPoint.affineSpaceHomeomorph (Fin s)).symm p.1, p.2)) :=
      ((HodgeAtoms.affineSpaceHomeomorph_symm_contMDiff s).comp contMDiff_fst).prodMk
        contMDiff_snd
    have hfeq : (fun z : ComplexPoint A × ComplexPoint Y.over =>
          show Point ℂ (A ⊗ Y.over) from CartesianMonoidalCategory.lift z.1 z.2) ∘
        (fun p : (Fin s → ℂ) × ComplexPoint Y.over =>
          ((ComplexPoint.affineSpaceHomeomorph (Fin s)).symm p.1, p.2)) = f := rfl
    rw [← hfeq]
    exact hpair.comp h1
  have hg : ContMDiff (𝓘(ℂ, Fin (m + s) → ℂ)) (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin m → ℂ)) ω gFun := by
    have hfst : ContMDiff (𝓘(ℂ, Fin (m + s) → ℂ)) (𝓘(ℂ, Fin s → ℂ)) ω
        (fun p => ComplexPoint.affineSpaceHomeomorph (Fin s) (Point.map (fst A Y.over) p)) :=
      (HodgeAtoms.affineSpaceHomeomorph_contMDiff s).comp
        (HodgeAtoms.complexPoint_map_contMDiff (A ⊗ Y.over) A (fst A Y.over) (m + s) s)
    have hsnd : ContMDiff (𝓘(ℂ, Fin (m + s) → ℂ)) (𝓘(ℂ, Fin m → ℂ)) ω
        (fun p => Point.map (snd A Y.over) p) :=
      HodgeAtoms.complexPoint_map_contMDiff (A ⊗ Y.over) Y.over (snd A Y.over) (m + s) m
    exact hfst.prodMk hsnd
  have hgf : ∀ x : (Fin s → ℂ) × ComplexPoint Y.over, gFun (f x) = x := by
    intro ⟨w, x⟩
    show (ComplexPoint.affineSpaceHomeomorph (Fin s)
        ((CartesianMonoidalCategory.lift ((ComplexPoint.affineSpaceHomeomorph (Fin s)).symm w) x)
          ≫ fst A Y.over),
      (CartesianMonoidalCategory.lift ((ComplexPoint.affineSpaceHomeomorph (Fin s)).symm w) x)
        ≫ snd A Y.over) = (w, x)
    apply Prod.ext_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [CartesianMonoidalCategory.lift_fst]
      exact Homeomorph.apply_symm_apply _ _
    · exact CartesianMonoidalCategory.lift_snd _ _
  have hfg : ∀ y : ComplexPoint (A ⊗ Y.over), f (gFun y) = y := by
    intro y
    show CartesianMonoidalCategory.lift ((ComplexPoint.affineSpaceHomeomorph (Fin s)).symm _) _ = y
    rw [Homeomorph.symm_apply_apply]
    exact CartesianMonoidalCategory.lift_comp_fst_snd y
  let fEquiv : (Fin s → ℂ) × ComplexPoint Y.over ≃ ComplexPoint (A ⊗ Y.over) :=
    ⟨f, gFun, hgf, hfg⟩
  let d_f : Diffeomorph (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin m → ℂ)) (𝓘(ℂ, Fin (m + s) → ℂ))
      ((Fin s → ℂ) × ComplexPoint Y.over) (ComplexPoint (A ⊗ Y.over)) ω :=
    ⟨fEquiv, hf, hg⟩
  -- Steps 1, 2, 4 per slice index, then Step 5: the comparison of `eY` with `τ`.
  have hCE : ContMDiff (𝓘(ℂ, Fin (m + s) → ℂ)) (𝓘(ℂ, Fin (m + s) → ℂ)) ω eY ∧
      ContMDiff (𝓘(ℂ, Fin (m + s) → ℂ)) (𝓘(ℂ, Fin (m + s) → ℂ)) ω eY.symm := by
    let τfun : Fin (s + 1) → (Fin s → ℂ) × ComplexPoint Y.over →
        borelApproximation (ComplexPoint Y.over) s := fun i p =>
      let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
      (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0}) ⟨v, by
        intro hv
        have h := congrFun hv i
        simp [v] at h⟩ p.2 : borelApproximation (ComplexPoint Y.over) s)
    have hslices : ∀ i, IsLocalDiffeomorph (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin m → ℂ))
        𝓘(ℂ, Fin (m + s) → ℂ) ω (eY.symm ∘ τfun i) := by
      intro i
      obtain ⟨σ, hft⟩ := mkStandardStablePair_rankOne_slice v₀ d₀ s hc i labels
      let Φ : A ⊗ Y.over ⟶ (Over.map B.hom).obj W := (σ ▷ Y.over) ≫ cover
      -- Step 1: `Φ` is an open immersion at the level of the schemes.
      have hpb1 : IsPullback (σ ▷ Y.over) (fst A Y.over) (fst U Y.over) σ := by
        refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk
          (CartesianMonoidalCategory.whiskerRight_fst σ Y.over) ?_ ?_ ?_ ?_)
        · intro s'
          exact CartesianMonoidalCategory.lift s'.snd (s'.fst ≫ snd U Y.over)
        · intro s'
          apply CartesianMonoidalCategory.hom_ext
          · rw [CartesianMonoidalCategory.lift_whiskerRight, CartesianMonoidalCategory.lift_fst]
            exact s'.condition.symm
          · rw [CartesianMonoidalCategory.lift_whiskerRight, CartesianMonoidalCategory.lift_snd]
        · intro s'
          rw [CartesianMonoidalCategory.lift_fst]
        · intro s' m' hm hm'
          apply CartesianMonoidalCategory.hom_ext
          · rw [CartesianMonoidalCategory.lift_fst]
            exact hm'
          · rw [CartesianMonoidalCategory.lift_snd]
            rw [← CartesianMonoidalCategory.whiskerRight_snd σ Y.over, ← Category.assoc, hm]
      have hpb2 := ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hAlg).1
      have hpb1q := hpb1.map (Over.forget S)
      have hpb2q := hpb2.map (Over.forget S)
      have hpb := hpb1q.paste_horiz hpb2q
      have hΦ_open : IsOpenImmersion Φ.left := by
        show IsOpenImmersion ((Over.forget S).map (σ ▷ Y.over) ≫ (Over.forget S).map cover)
        rw [← hpb.isoPullback_hom_fst]
        have hσopen := hopen v₀ d₀ s hc i labels σ hft
        have hσopen' : IsOpenImmersion ((Over.forget S).map σ ≫
            (Over.forget S).map a₀.pair.torsorObject.π) := by
          rw [← Functor.map_comp]
          exact hσopen
        haveI := hσopen'
        infer_instance
      -- Step 4: `Point.map Φ` is a local diffeomorphism.
      have hΦ_loc : IsLocalDiffeomorph (𝓘(ℂ, Fin (m + s) → ℂ)) (𝓘(ℂ, Fin (m + s) → ℂ)) ω
          (Point.map Φ) := by
        intro p
        haveI := hS
        haveI := hΦ_open
        let e0 := chartAt (Fin (m + s) → ℂ) p
        have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, Fin (m + s) → ℂ)) (n := ω) p
        have heOn := contMDiffOn_of_mem_maximalAtlas he
        have heOn' := contMDiffOn_symm_of_mem_maximalAtlas he
        obtain ⟨φ, hφ, h1, h2, h3, h4⟩ := capLocalization_chartPush (A ⊗ Y.over)
          ((Over.map B.hom).obj W) (m + s) Φ e0 heOn heOn' p (ChartedSpace.mem_chart_source p)
        have he0local : IsLocalDiffeomorphAt 𝓘(ℂ, Fin (m + s) → ℂ) 𝓘(ℂ, Fin (m + s) → ℂ) ω
            e0 p :=
          OpenPartialHomeomorph.isLocalDiffeomorphAt_of_mem_maximalAtlas e0 he
            (ChartedSpace.mem_chart_source p)
        have hφlocal : IsLocalDiffeomorphAt 𝓘(ℂ, Fin (m + s) → ℂ) 𝓘(ℂ, Fin (m + s) → ℂ) ω
            φ.symm (e0 p) := by
          apply OpenPartialHomeomorph.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas φ hφ
          rw [← h2]
          exact φ.mapsTo h1
        have hcomp : IsLocalDiffeomorphAt 𝓘(ℂ, Fin (m + s) → ℂ) 𝓘(ℂ, Fin (m + s) → ℂ) ω
            (φ.symm ∘ e0) p :=
          IsLocalDiffeomorphAt.comp (K := 𝓘(ℂ, Fin (m + s) → ℂ))
            (P := ComplexPoint ((Over.map B.hom).obj W)) he0local hφlocal
        have hEqNear : Point.map Φ =ᶠ[nhds p] (φ.symm ∘ e0) := by
          apply Filter.eventuallyEq_of_mem
            (e0.open_source.mem_nhds (ChartedSpace.mem_chart_source p))
          intro v hv
          have h4v := h4 (e0 v)
          rw [e0.left_inv hv] at h4v
          exact h4v.symm
        exact IsLocalDiffeomorphAt.congr_of_eventuallyEq hcomp hEqNear
      -- Step 2: the pointwise computation of `eY (Point.map Φ (f p))`.
      have hEq : eY.symm ∘ τfun i = Point.map Φ ∘ f := by
        funext p
        simp only [Function.comp_apply]
        obtain ⟨w, x⟩ := p
        let vsp := (ComplexPoint.affineSpaceHomeomorph (Fin s)).symm w
        let u' : ComplexPoint U := Point.map σ vsp
        have hStepA : Point.map Φ (f (w, x)) =
            Point.map cover (CartesianMonoidalCategory.lift u' x) := by
          show CartesianMonoidalCategory.lift vsp x ≫ ((σ ▷ Y.over) ≫ cover)
            = Point.map cover (CartesianMonoidalCategory.lift u' x)
          rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight]
          rfl
        have hval : ∀ j : Fin (s + 1),
            (coordinates u').val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
              (vsp.left.appTop (i.insertNth (α := fun _ => Γ(A.left, ⊤)) (1 : Γ(A.left, ⊤))
                (AffineSpace.coord S) j)) := by
          intro j
          have h1 := hcoord u' j
          have assoc : u' ≫ a₀.pair.openTorsor.eps = vsp ≫ (σ ≫ a₀.pair.openTorsor.eps) :=
            Category.assoc vsp σ a₀.pair.openTorsor.eps
          rw [assoc] at h1
          have hcomp : (vsp ≫ (σ ≫ a₀.pair.openTorsor.eps)).left.appTop
              (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))) =
              vsp.left.appTop ((σ ≫ a₀.pair.openTorsor.eps).left.appTop
                (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩)))) := by
            generalize hgen : σ ≫ a₀.pair.openTorsor.eps = g
            rw [Over.comp_left, Scheme.Hom.comp_appTop]
            rfl
          rw [hcomp, hft j] at h1
          exact h1
        have h1 : (coordinates u').val i = 1 := by
          have h := hval i
          rw [Fin.insertNth_apply_same] at h
          simp only [map_one] at h
          exact h
        have h2 : i.removeNth (coordinates u').val = w := by
          funext k
          rw [Fin.removeNth_apply]
          have h := hval (i.succAbove k)
          rw [Fin.insertNth_apply_succAbove] at h
          rw [h]
          have hmem : ComplexPoint.affineSpaceHomeomorph (Fin s)
              ((ComplexPoint.affineSpaceHomeomorph (Fin s)).symm w) = w :=
            Homeomorph.apply_symm_apply _ w
          exact congrFun hmem k
        have hcoordEq : coordinates u' = (⟨i.insertNth 1 w, by
            intro hnez
            have h0 := congrFun hnez i
            rw [Fin.insertNth_apply_same, Pi.zero_apply] at h0
            exact one_ne_zero h0⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) := by
          apply Subtype.ext
          exact Fin.eq_insertNth_iff.mpr ⟨h1, h2⟩
        have hfin : eY (Point.map Φ (f (w, x))) =
            TauCeti.BalancedProduct.mk ℂˣ (⟨i.insertNth 1 w, by
              intro hnez
              have h0 := congrFun hnez i
              rw [Fin.insertNth_apply_same, Pi.zero_apply] at h0
              exact one_ne_zero h0⟩ :
              Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) x := by
          rw [hStepA]
          obtain ⟨-, hchart2⟩ := (borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp hchart
          have h2e := (hchart2 u').2 x
          rw [hcoordEq] at h2e
          exact h2e
        have hτeq : τfun i (w, x) = eY (Point.map Φ (f (w, x))) := by
          rw [hfin]
          rfl
        rw [hτeq, eY.symm_apply_apply]
      rw [hEq]
      intro p'
      exact IsLocalDiffeomorphAt.comp (K := 𝓘(ℂ, Fin (m + s) → ℂ))
        (P := ComplexPoint ((Over.map B.hom).obj W))
        (Diffeomorph.isLocalDiffeomorph d_f p') (hΦ_loc (f p'))
    exact borelApproximation_biholomorphic_of_slices m s hY (e := eY) hslices
  -- Step 5: build the diffeomorphism from `eY` and close with the directed diagonal tail.
  let dE : Diffeomorph (𝓘(ℂ, Fin t → ℂ)) (𝓘(ℂ, Fin t → ℂ))
      (ComplexPoint ((Over.map B.hom).obj W)) (borelApproximation (ComplexPoint Y.over) s) ω :=
    ⟨eY.toEquiv, hCE.1, hCE.2⟩
  have hdhomeo : dE.toHomeomorph = eY := by
    apply Homeomorph.ext
    intro _
    rfl
  rw [← hdhomeo] at hp hpr
  let π := borelApproximationMap (ContinuousMap.const (ComplexPoint Y.over) PUnit.unit)
    (fun _ _ => rfl) s
  let vVec : Fin 3 → OrdinaryCohomologyRing (borelApproximation (ComplexPoint Y.over) s) ℂ :=
    fun i => borelStageRestriction (ComplexPoint Y.over) s (![a,b,1] i)
  have hu : vVec 2 = 1 := by
    change borelStageRestriction (ComplexPoint Y.over) s 1 = 1
    rw [← atStageMap_eq_borelStageRestriction, ← atStage_eq_atStageMap]
    exact borelStageRestriction_one _ s
  refine (congrArg (fun w => virtualBorelPushforward ℂ (2 * s) (2 * t) st.orientation st.p
    (qToCHomology _ (2 * t) w) (externalCupProduct ℂ 3 st.pr vVec)) hz).trans ?_
  refine (virtualBorelPushforward_threePoint_diagonal (2 * s) (2 * t) st.orientation st.p
    st.pr π δ (TopCat.ofHom dE.toHomeomorph.toContinuousMap) hp hpr
    (rationalFundamentalClass t ((Over.map B.hom).obj W)) vVec hu).trans ?_
  exact congrArg₂ (virtualBorelPushforward ℂ (2 * s) (2 * t) st.orientation π)
    (rationalFundamentalClass_complex_diffeomorph t ((Over.map B.hom).obj W) dE)
    (borelStageRestriction_mul (ComplexPoint Y.over) s a b).symm

end HodgeAtoms
