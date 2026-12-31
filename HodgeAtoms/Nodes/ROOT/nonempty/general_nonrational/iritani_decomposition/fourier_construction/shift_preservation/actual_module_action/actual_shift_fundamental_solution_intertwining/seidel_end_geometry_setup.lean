module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.structural_ends
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.stage_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.action_holomorphic
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.smooth_center_uniform_codimension_dimensions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

public section
open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

lemma isManifold_homeomorph_chartedSpace
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [IsManifold I ω M]
    (e : M ≃ₜ N) :
    letI : ChartedSpace H N := e.chartedSpace
    IsManifold I ω N := by
  letI : ChartedSpace H N := e.chartedSpace
  let hsurj : Function.Surjective (e : M → N) := e.surjective
  have hdeck : ∀ z w : M, (e : M → N) z = e w →
      ∃ φ : M → M, ContMDiffAt I I ω φ z ∧ φ z = w ∧
        (e : M → N) ∘ φ =ᶠ[nhds z] (e : M → N) := by
    intro z w hzw
    have hzw' : z = w := e.injective hzw
    subst hzw'
    exact ⟨id, contMDiffAt_id, rfl, Filter.EventuallyEq.rfl⟩
  exact e.isLocalHomeomorph.isManifold_chartedSpaceOfRightInverse
    (f := (e : M → N)) (g := hsurj.hasRightInverse.choose)
    hsurj.hasRightInverse.choose_spec hdeck

lemma contMDiff_homeomorph_chartedSpace
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [IsManifold I ω M]
    (e : M ≃ₜ N) :
    letI : ChartedSpace H N := e.chartedSpace
    ContMDiff I I ω (e : M → N) := by
  letI : ChartedSpace H N := e.chartedSpace
  let hsurj : Function.Surjective (e : M → N) := e.surjective
  have hdeck : ∀ z w : M, (e : M → N) z = e w →
      ∃ φ : M → M, ContMDiffAt I I ω φ z ∧ φ z = w ∧
        (e : M → N) ∘ φ =ᶠ[nhds z] (e : M → N) := by
    intro z w hzw
    have hzw' : z = w := e.injective hzw
    subst hzw'
    exact ⟨id, contMDiffAt_id, rfl, Filter.EventuallyEq.rfl⟩
  exact e.isLocalHomeomorph.contMDiff_chartedSpaceOfRightInverse
    (f := (e : M → N)) (g := hsurj.hasRightInverse.choose)
    hsurj.hasRightInverse.choose_spec hdeck

lemma contMDiff_homeomorph_symm_chartedSpace
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [IsManifold I ω M]
    (e : M ≃ₜ N) :
    letI : ChartedSpace H N := e.chartedSpace
    ContMDiff I I ω (e.symm : N → M) := by
  letI : ChartedSpace H N := e.chartedSpace
  let hsurj : Function.Surjective (e : M → N) := e.surjective
  have hdeck : ∀ z w : M, (e : M → N) z = e w →
      ∃ φ : M → M, ContMDiffAt I I ω φ z ∧ φ z = w ∧
        (e : M → N) ∘ φ =ᶠ[nhds z] (e : M → N) := by
    intro z w hzw
    have hzw' : z = w := e.injective hzw
    subst hzw'
    exact ⟨id, contMDiffAt_id, rfl, Filter.EventuallyEq.rfl⟩
  have hld : IsLocalDiffeomorph I I ω (e : M → N) :=
    e.isLocalHomeomorph.isLocalDiffeomorph_chartedSpaceOfRightInverse
      (f := (e : M → N)) (g := hsurj.hasRightInverse.choose)
      hsurj.hasRightInverse.choose_spec hdeck
  let d : Diffeomorph I I M N ω := hld.diffeomorphOfBijective e.bijective
  have hcoe : (⇑d : M → N) = (e : M → N) :=
    IsLocalDiffeomorph.coe_diffeomorphOfBijective hld e.bijective
  have hfun : (⇑d.toEquiv.symm : N → M) = (e.symm : N → M) := by
    funext x
    apply e.injective
    have hd : e (d.toEquiv.symm x) = x := by
      rw [← hcoe]
      exact d.toEquiv.apply_symm_apply x
    exact hd.trans (e.apply_symm_apply x).symm
  rw [← hfun]
  exact d.contMDiff_invFun

end HodgeAtoms

namespace HodgeAtoms

set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Torus(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))
local notation "Space(" V ")" => (Over.post AlgSpace.ofScheme).obj V
local notation "An(" V ")" => complexAlgebraicSpaceRealization.obj (Space(V))

theorem seidelEndGeometrySetup
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ n : ℕ,
      (n : ℕ∞) = Order.coheight z ∧
      ((n + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (Fname : MasterFixedComponent) (_properComponent : Fname ≠ .whole) :
    let Y := masterEquivariantTarget X I
    let F := (seidelMasterComponent g Fname).1
    let i : F ⟶ Y.over := (seidelMasterComponent g Fname).2
    let D := effectiveNumericalCurveClasses Y.structureMap
    letI : ModObj (T).X Y.over := g.action
    letI : ModObj (Torus(1)).X Y.over := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (An(F)) := Action.instMulAction (Action.trivial (V := Type) ℂˣ (An(F)))
    letI : ContinuousSMul ℂˣ (An(F)) := ⟨continuous_snd⟩
    let f := (complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map i)).hom
    let points (V : Over S) := (complexAlgebraicSpaceSchemeMap V (𝟙 (Space(V)))).hom
    let cmp (V : Over S) :=
      IsHomeomorph.homeomorph (points V) (isHomeomorph_complexAlgebraicSpaceSchemeMap_id V)
    let HT := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) HT := Module.compHom HT
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∃ realizedAction : MulAction ℂˣ (An(Y.over)),
    letI := realizedAction
    ∃ continuousAction : ContinuousSMul ℂˣ (An(Y.over)),
    letI := continuousAction
    ∃ (action : ∀ (t : ℂˣ) (x : An(Y.over)),
        (cmp Y.over).symm (t • x) = t • (cmp Y.over).symm x)
      (fixed : ∀ (t : ℂˣ) (x : An(F)), t • f x = f x),
    ∃ (b e : ℕ) (hle : b ≤ e)
      (smoothF : SmoothOfRelativeDimension b F.hom)
      (smoothY : SmoothOfRelativeDimension e Y.over.hom)
      (hausdorffF : T2Space (An(F))) (hausdorffY : T2Space (An(Y.over)))
      (compactF : CompactSpace (An(F))) (compactY : CompactSpace (An(Y.over)))
      (finiteBettiF : ∀ q : ℕ, Module.Finite ℚ (Cohomology ℚ (An(F)) q : Type))
      (finiteBettiY : ∀ q : ℕ, Module.Finite ℚ (Cohomology ℚ (An(Y.over)) q : Type)),
    letI := smoothF
    letI := smoothY
    letI := hausdorffF
    letI := hausdorffY
    letI := compactF
    letI := compactY
    letI := finiteBettiF
    letI := finiteBettiY
    letI : ChartedSpace (Fin b → ℂ) (An(F)) := (cmp F).chartedSpace
    letI : ChartedSpace (Fin e → ℂ) (An(Y.over)) := (cmp Y.over).chartedSpace
    IsManifold 𝓘(ℂ, Fin b → ℂ) ω (An(F)) ∧
      IsManifold 𝓘(ℂ, Fin e → ℂ) ω (An(Y.over)) ∧
      BorelStageComplexManifolds (An(F)) b ∧
      BorelStageComplexManifolds (An(Y.over)) e := by
  classical
  let Y := masterEquivariantTarget X I
  let points (V : Over S) := (complexAlgebraicSpaceSchemeMap V (𝟙 (Space(V)))).hom
  let cmp (V : Over S) :=
    IsHomeomorph.homeomorph (points V) (isHomeomorph_complexAlgebraicSpaceSchemeMap_id V)
  letI : ModObj (T).X Y.over := g.action
  letI : ModObj (Torus(1)).X Y.over := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  obtain ⟨realizedAction, continuousAction, action, fixed3, dim3, smooth3,
    haus3, comp3, finBetti3, hdim3⟩ :=
    seidelPairingLocalizationFormulaEnds X I g
  letI := realizedAction
  letI := continuousAction
  let lbl : Fin 3 → MasterFixedComponent :=
    ![MasterFixedComponent.X, MasterFixedComponent.Z, MasterFixedComponent.Xt]
  have hj_exists : ∃ j : Fin 3, lbl j = Fname := by
    cases Fname with
    | X => exact ⟨0, rfl⟩
    | Z => exact ⟨1, rfl⟩
    | Xt => exact ⟨2, rfl⟩
    | whole => exact (_properComponent rfl).elim
  obtain ⟨j, hlbl⟩ := hj_exists
  subst Fname
  let F := (seidelMasterComponent g (lbl j)).1
  let i : F ⟶ Y.over := (seidelMasterComponent g (lbl j)).2
  let f := (complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map i)).hom
  letI : MulAction ℂˣ (An(F)) := Action.instMulAction (Action.trivial (V := Type) ℂˣ (An(F)))
  letI : ContinuousSMul ℂˣ (An(F)) := ⟨continuous_snd⟩
  -- structural dimensions from masterBorelSupportCharts and smoothCenter
  letI : IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective X.over.hom := X.projective
  obtain ⟨d, hC, hiw, _hi, _hpr, smoothX, smoothXt, smoothZP, smoothW, _hstageX, _hstageXt, _hstageZP, _hstageW⟩ :=
    masterBorelSupportCharts X.over I r hr hcodim g
  have hpoint : ∀ z : I.subscheme, ∃ m rr : ℕ, 2 ≤ rr ∧
      (m : ℕ∞) = Order.coheight z ∧
      ((m + rr : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z) := by
    intro z
    obtain ⟨m, hm, hmi⟩ := hcodim z
    exact ⟨m, r, hr, hm, hmi⟩
  obtain ⟨n, rr, hrr2, hrn, hnX, hnZ, hcodim'⟩ :=
    smoothCenter_uniformCodimension_dimensions X.over I 2 hpoint
  have hrr_eq : rr = r := by
    have hz0 : Nonempty I.subscheme := inferInstance
    obtain ⟨z0⟩ := hz0
    obtain ⟨m, hm, hmi⟩ := hcodim z0
    obtain ⟨m', hm', hmi'⟩ := hcodim' z0
    have hmm : m = m' := by exact_mod_cast hm.trans hm'.symm
    have hsum : m + r = m' + rr := by
      exact_mod_cast hmi.trans hmi'.symm
    omega
  have hn_eq : n = d + r := by
    have h1 : TopologicalSpace.dim X.over.left = n := by
      letI := hnX
      exact AlgebraicGeometry.SmoothOfRelativeDimension.dim_eq X.over.hom n
    have h2 : TopologicalSpace.dim X.over.left = d + r := by
      letI := smoothX
      exact AlgebraicGeometry.SmoothOfRelativeDimension.dim_eq X.over.hom (d + r)
    omega
  have hnZ_d : SmoothOfRelativeDimension d (I.subschemeι ≫ X.over.hom) := by
    have hd : d = n - rr := by omega
    rw [hd]
    exact hnZ
  have hdimX : TopologicalSpace.dim X.scheme = d + r := by
    have h1 : TopologicalSpace.dim X.over.left = d + r := by
      letI := smoothX
      exact AlgebraicGeometry.SmoothOfRelativeDimension.dim_eq X.over.hom (d + r)
    exact h1
  have hdimZ : TopologicalSpace.dim I.subscheme = d := by
    have h1 : TopologicalSpace.dim I.subscheme = d := by
      letI := hnZ_d
      exact AlgebraicGeometry.SmoothOfRelativeDimension.dim_eq (I.subschemeι ≫ X.over.hom) d
    exact h1
  let e := d + r + 1
  have hle : dim3 j ≤ e := by
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl
    · have h := congrFun hdim3 0
      simp at h
      rw [h, hdimX]
      omega
    · have h := congrFun hdim3 1
      simp at h
      rw [h, hdimZ]
      omega
    · have h := congrFun hdim3 2
      simp at h
      rw [h, hdimX]
      omega
  letI : SmoothOfRelativeDimension (dim3 j) F.hom := smooth3 j
  letI : SmoothOfRelativeDimension e Y.over.hom := smoothW
  letI : ChartedSpace (Fin (dim3 j) → ℂ) (An(F)) := (cmp F).chartedSpace
  letI : ChartedSpace (Fin e → ℂ) (An(Y.over)) := (cmp Y.over).chartedSpace
  -- topology and finite Betti of Y.over
  letI : IsIntegral Y.over.left := Y.isIntegral
  letI : Smooth Y.over.hom := Y.smooth
  letI : IsProjective Y.over.hom := Y.projective
  have hausdorffY : T2Space (An(Y.over)) := Homeomorph.t2Space (cmp Y.over)
  have compactY : CompactSpace (An(Y.over)) := Homeomorph.compactSpace (cmp Y.over)
  have finiteBettiY : ∀ q : ℕ, Module.Finite ℚ (Cohomology ℚ (An(Y.over)) q : Type) := by
    intro q
    have hfin := finiteDimensional_singularHomology_smoothProjectiveComplexPoint_rawQ Y.over q
    have hfin' : Module.Finite ℚ (Homology ℚ (TopCat.of (ComplexPoint Y.over)) q) := hfin
    haveI := hfin'
    haveI hdual := (Module.finite_dual_iff (K := ℚ)
      (V := Homology ℚ (TopCat.of (ComplexPoint Y.over)) q)).mpr hfin'
    haveI hcoh := Module.Finite.equiv
      (cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint Y.over)) q).symm
    let eeq : TopCat.of (ComplexPoint Y.over) ≃ₜ An(Y.over) := cmp Y.over
    let ei := TopCat.isoOfHomeo eeq
    have h : Cohomology ℚ (An(Y.over)) q ≃ₗ[ℚ] Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) q :=
      LinearEquiv.ofLinearMap (cohomologyMap ℚ q ei.hom) (cohomologyMap ℚ q ei.inv)
        (by rw [← cohomologyMap_comp, ei.hom_inv_id, cohomologyMap_id])
        (by rw [← cohomologyMap_comp, ei.inv_hom_id, cohomologyMap_id])
    exact Module.Finite.equiv h.symm
  -- manifold structures on An(F) and An(Y.over)
  have hmanF : IsManifold 𝓘(ℂ, Fin (dim3 j) → ℂ) ω (An(F)) :=
    isManifold_homeomorph_chartedSpace (cmp F)
  have hmanY : IsManifold 𝓘(ℂ, Fin e → ℂ) ω (An(Y.over)) :=
    isManifold_homeomorph_chartedSpace (cmp Y.over)
  -- Borel stage structures
  have hFstage : BorelStageComplexManifolds (An(F)) (dim3 j) := by
    letI := haus3 j
    letI := comp3 j
    letI := hmanF
    refine finiteBorelAtlasOfHolomorphicAction (An(F)) (dim3 j) ?_
    exact ContMDiffOn.congr contMDiffOn_snd (by intro p hp; rfl)
  have hYstage : BorelStageComplexManifolds (An(Y.over)) e := by
    letI := hausdorffY
    letI := compactY
    letI := hmanY
    let act : ℂ × ComplexPoint Y.over → ComplexPoint Y.over :=
      fun p => borelUnit p.1 • p.2
    have hholCp : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin e → ℂ) ω
        act {p | p.1 ≠ 0} :=
      rankOneTorusComplexPointActionHolomorphic Y.over e
    let cmpY := cmp Y.over
    have hcmp_md : ContMDiff 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin e → ℂ) ω
        (cmpY : ComplexPoint Y.over → An(Y.over)) :=
      contMDiff_homeomorph_chartedSpace cmpY
    have hcmp_symm_md : ContMDiff 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin e → ℂ) ω
        (cmpY.symm : An(Y.over) → ComplexPoint Y.over) :=
      contMDiff_homeomorph_symm_chartedSpace cmpY
    have hactEq : (fun p : ℂ × An(Y.over) => borelUnit p.1 • p.2) =
        fun p : ℂ × An(Y.over) => cmpY (borelUnit p.1 • (cmpY.symm p.2)) := by
      funext p
      have h1 := congrArg (⇑cmpY) (action (borelUnit p.1) p.2)
      have h2 : cmpY (cmpY.symm (borelUnit p.1 • p.2)) = borelUnit p.1 • p.2 :=
        cmpY.apply_symm_apply _
      exact h2.symm.trans h1
    have hΦ : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        (𝓘(ℂ).prod 𝓘(ℂ, Fin e → ℂ)) ω
        (fun p : ℂ × An(Y.over) => (p.1, cmpY.symm p.2)) {p | p.1 ≠ 0} :=
      (contMDiff_fst.contMDiffOn).prodMk ((hcmp_symm_md.comp contMDiff_snd).contMDiffOn)
    let σ : ℂ × An(Y.over) → ℂ × ComplexPoint Y.over :=
      fun p => (p.1, cmpY.symm p.2)
    have hΦ' : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        (𝓘(ℂ).prod 𝓘(ℂ, Fin e → ℂ)) ω σ {p | p.1 ≠ 0} := hΦ
    have hin : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin e → ℂ) ω
        (act ∘ σ) {p | p.1 ≠ 0} := by
      exact hholCp.comp hΦ' (by intro p hp; exact hp)
    have hpost : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin e → ℂ) ω
        ((cmpY : ComplexPoint Y.over → An(Y.over)) ∘ (act ∘ σ))
        {p | p.1 ≠ 0} := by
      exact (hcmp_md.contMDiffOn (s := Set.univ)).comp hin (by intro p hp; trivial)
    refine finiteBorelAtlasOfHolomorphicAction (An(Y.over)) e ?_
    refine ContMDiffOn.congr hpost ?_
    intro p hp
    exact congrFun hactEq p
  refine ⟨realizedAction, continuousAction, action, ?_, dim3 j, e, hle, smooth3 j, smoothW,
    haus3 j, hausdorffY, comp3 j, compactY, finBetti3 j, finiteBettiY, ?_⟩
  · intro t x
    exact fixed3 j t x
  · exact ⟨hmanF, hmanY, hFstage, hYstage⟩

end HodgeAtoms

