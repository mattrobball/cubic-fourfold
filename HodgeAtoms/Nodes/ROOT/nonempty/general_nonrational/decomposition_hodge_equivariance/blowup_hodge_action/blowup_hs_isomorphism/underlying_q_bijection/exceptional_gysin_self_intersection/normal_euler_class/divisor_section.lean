module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.section_index.effective_cartier_dual_section_frame_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.transition_class_injective.analytic_bundle_iso_evaluation_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.dual_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.evaluate_derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.divisor_equation

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace Opposite
open TopologicalSpace.Opens Filter Topology
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The dual of the invertible sheaf of an effective Cartier divisor is the dual of its ideal
sheaf. -/
private theorem toInvertibleSheaf_dual_obj_eq {X : Scheme} {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) : hI.toInvertibleSheaf.dual.obj = I.sheaf.dual := by
  rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj,
    Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj]

/-- The global section of `O(D)` given by the inclusion of the ideal sheaf `I` of `D` in the
structure sheaf is, as a morphism from the structure sheaf to the dual of `I`, the transpose of
this inclusion. -/
private theorem unitHomEquivTop_symm_inclusion {X : Scheme} (I : X.IdealSheafData)
    (M N : X.Modules) (hM : M = I.sheaf) (hN : N = I.sheaf.dual)
    (hNM : N = (ihom M).obj (𝟙_ X.Modules)) :
    (Scheme.Modules.unitHomEquivTop N).symm (hN.symm ▸
        ((I.sheaf.ihomObjEquiv (SheafOfModules.unit X.ringCatSheaf) ⊤).symm
          (SheafOfModules.Hom.over I.sheafι ⊤) : Γ(I.sheaf.dual, ⊤))) ≫ eqToHom hNM =
      MonoidalClosed.curry ((ρ_ M).hom ≫ eqToHom hM ≫ I.sheafι) := by
  subst hM
  subst hNM
  exact (Category.comp_id _).trans
    ((curry_rightUnitor_eq_unitHomEquivTop_symm I.sheaf I.sheafι).symm.trans
      (congrArg (fun k : I.sheaf ⟶ 𝟙_ X.Modules ↦ MonoidalClosed.curry ((ρ_ I.sheaf).hom ≫ k))
        (Category.id_comp I.sheafι).symm))

/-- **The section of `O(D)` in local coordinates.** For an effective Cartier divisor `D` in a smooth
complex scheme `Y`, the inclusion of the ideal sheaf of `D` in the structure sheaf is a global
section `σ` of `O(D)`. Its evaluation `s` is a holomorphic section of the analytic line bundle of
`O(D)`: in every frame the coordinate of `s` is the evaluation of that of `σ`. The coordinate of
`s` in the preferred trivialization at a point `p` is, near `p`, the value of a regular function
which is a unit times a local equation of `D`. -/
theorem exists_divisorSection_local (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] (I : Y.left.IdealSheafData) (hI : I.IsEffectiveCartier) :
    ∃ (σ : Γ(hI.toInvertibleSheaf.dual.obj, ⊤))
      (s : ∀ x, (generalAnalyticLineBundle Y hI.toInvertibleSheaf.dual).Fiber x),
      (Scheme.Modules.unitHomEquivTop hI.toInvertibleSheaf.dual.obj).symm σ ≫
          eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj hI.toInvertibleSheaf) =
        MonoidalClosed.curry ((ρ_ hI.toInvertibleSheaf.obj).hom ≫
          eqToHom hI.toInvertibleSheaf_obj ≫ I.sheafι) ∧
      ContMDiff 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
        (fun x ↦ Bundle.TotalSpace.mk' ℂ x (s x)) ∧
      (∀ (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
          hI.toInvertibleSheaf.dual.obj).I) (y : ComplexPoint Y),
        y ∈ (generalAnalyticLineBundle Y hI.toInvertibleSheaf.dual).baseSet i →
        (((generalAnalyticLineBundle Y hI.toInvertibleSheaf.dual).localTriv i) ⟨y, s y⟩).2 =
          Point.evaluate ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
              hI.toInvertibleSheaf.dual.obj).X i)
            (Scheme.Modules.trivializationCoordinate hI.toInvertibleSheaf.dual.obj
              ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj).iso i) (𝟙 _)
              (hI.toInvertibleSheaf.dual.obj.presheaf.map (homOfLE le_top).op σ)) y) ∧
      ∀ p : ComplexPoint Y, ∃ (U : Y.left.affineOpens) (g : Γ(Y.left, U)) (W : Y.left.Opens)
        (hWU : W ≤ U.1) (u : Γ(Y.left, W)),
        I.ideal U = Ideal.span {g} ∧ p.underlying ∈ W ∧ IsUnit u ∧
        ∀ y ∈ Point.overOpen W,
          (((generalAnalyticLineBundle Y hI.toInvertibleSheaf.dual).localTrivAt p) ⟨y, s y⟩).2 =
            Point.evaluate W (u * Y.left.presheaf.map (homOfLE hWU).op g) y := by
  let N := hI.toInvertibleSheaf.dual
  let Z := generalAnalyticLineBundle Y N
  have hN : N.obj = I.sheaf.dual := toInvertibleSheaf_dual_obj_eq hI
  let σterm : Γ(I.sheaf.dual, ⊤) :=
    (I.sheaf.ihomObjEquiv (SheafOfModules.unit Y.left.ringCatSheaf) ⊤).symm
      (SheafOfModules.Hom.over I.sheafι ⊤)
  let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
  have ha : ∀ z, a z = Point.underlying (Point.map (𝟙 Y) z) := by
    intro z
    simp [a, Point.map_id]
  have : (Opens.map a).IsContinuous (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y)) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map a
    · exact coverPreserving_opens_map a
  obtain ⟨φ_eval, hφ_eval⟩ := exists_pointwiseEvaluationSheafMorphism Y d
  let φ_ring : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))) :=
    (sheafCompose (Opens.grothendieckTopology Y.left)
      (forget₂ CommRingCat RingCat)).map φ_eval
  have hφ_ring : ∀ (Uo : Y.left.Opens) (s : Γ(Y.left, Uo))
      (z : ComplexPoint Y) (hz : a z ∈ Uo),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _ (op ((Opens.map a).obj Uo))
        (φ_ring.hom.app (op Uo) s) ⟨z, hz⟩ = Point.evaluate Uo s (Point.map (𝟙 Y) z) := by
    intro Uo s z hz
    change TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _
      (op ((Opens.map a).obj Uo)) (φ_eval.hom.app (op Uo) s) ⟨z, hz⟩ =
        Point.evaluate Uo s (Point.map (𝟙 Y) z)
    rw [Point.map_id]
    exact hφ_eval Uo s z hz
  obtain ⟨τ, hτ, hτcoord⟩ :=
    generalAnalyticLineBundle_evaluateSection Y d N a ha φ_ring hφ_ring ⊤ (hN.symm ▸ σterm)
  let j : ComplexPoint Y → ((Opens.map a).obj ⊤) := fun x ↦ ⟨x, trivial⟩
  have hj : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω j := fun x ↦ by
    have h : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
        (fun y : ((Opens.map a).obj ⊤ : Opens (ComplexPoint Y)) ↦ j y.1) ⟨x, trivial⟩ :=
      contMDiffAt_id
    exact contMDiffAt_subtype_iff.mp h
  refine ⟨hN.symm ▸ σterm, fun x ↦ τ (j x), unitHomEquivTop_symm_inclusion I _ _
    hI.toInvertibleSheaf_obj hN _, hτ.comp hj, fun i y hy ↦ ?_, fun p ↦ ?_⟩
  · -- The coordinate in every frame.
    let V : Y.left.Opens := (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i
    let e := (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i
    have hyV : y ∈ Point.overOpen V := by
      have h2 : y ∈ (generalAnalyticLineBundle Y N).baseSet i := hy
      rw [generalAnalyticLineBundle_baseSet] at h2
      exact h2
    have hcoord := hτcoord i (j y) hy
    simp only [Point.map_id] at hcoord
    refine hcoord.trans ?_
    refine (Point.evaluate_res (le_inf le_top le_rfl : V ≤ ⊤ ⊓ V) _ _ hyV).trans ?_
    refine congrArg (fun sec ↦ Point.evaluate V sec y) ?_
    have hm := Scheme.Modules.trivializationCoordinate_map N.obj e (infLERight ⊤ V)
      (homOfLE (le_inf le_top le_rfl : V ≤ ⊤ ⊓ V))
      (N.obj.presheaf.map (infLELeft ⊤ V).op (hN.symm ▸ σterm))
    rw [← Functor.map_comp_apply, ← op_comp] at hm
    exact hm.symm
  obtain ⟨U, hpU, g, hg, hIg⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI p.underlying
  let V0 : Y.left.Opens :=
    (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X (Z.indexAt p)
  let W : Y.left.Opens := U.1 ⊓ V0
  have hpV : p.underlying ∈ V0 := by
    have h2 : p ∈ (generalAnalyticLineBundle Y N).baseSet (Z.indexAt p) := Z.mem_baseSet_at p
    rw [generalAnalyticLineBundle_baseSet] at h2
    exact h2
  let e' : SheafOfModules.free (R := Y.left.ringCatSheaf.over V0) PUnit.{1} ≅
      I.sheaf.dual.over V0 :=
    hN ▸ ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso (Z.indexAt p))
  obtain ⟨u, hu, heq⟩ := effectiveCartierDualSectionFrameCoordinate I hg hIg e'
  have htransport : ∀ (M : Y.left.Modules) (hM : M = I.sheaf.dual) (s : Γ(I.sheaf.dual, ⊤))
      (eM : SheafOfModules.free (R := Y.left.ringCatSheaf.over V0) PUnit.{1} ≅ M.over V0),
      Y.left.presheaf.map (homOfLE (le_inf le_top inf_le_right : W ≤ ⊤ ⊓ V0)).op
          (Scheme.Modules.trivializationCoordinate M eM (infLERight ⊤ V0)
            (M.presheaf.map (infLELeft ⊤ V0).op (hM.symm ▸ s))) =
      Y.left.presheaf.map (homOfLE (le_inf le_top inf_le_right : W ≤ ⊤ ⊓ V0)).op
          (Scheme.Modules.trivializationCoordinate I.sheaf.dual (hM ▸ eM) (infLERight ⊤ V0)
            ((Scheme.Modules.presheaf I.sheaf.dual).map (infLELeft ⊤ V0).op s)) := by
    intro M hM s eM
    subst hM
    rfl
  have hAW := htransport N.obj hN σterm
    ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso (Z.indexAt p))
  refine ⟨U, g, W, inf_le_left, u, hIg, TopologicalSpace.Opens.mem_inf.mpr ⟨hpU, hpV⟩, hu,
    fun y hy ↦ ?_⟩
  have hyV : y ∈ Z.baseSet (Z.indexAt p) := by
    have h2 : y ∈ (generalAnalyticLineBundle Y N).baseSet (Z.indexAt p) := by
      rw [generalAnalyticLineBundle_baseSet]
      exact (TopologicalSpace.Opens.mem_inf.mp hy).2
    exact h2
  have hcoord := hτcoord (Z.indexAt p) (j y) hyV
  simp only [Point.map_id] at hcoord
  have hcoord' : ((Z.localTrivAt p) ⟨y, τ (j y)⟩).2 =
      Point.evaluate (⊤ ⊓ V0)
        (Scheme.Modules.trivializationCoordinate N.obj
          ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso (Z.indexAt p))
          (infLERight ⊤ V0) (N.obj.presheaf.map (infLELeft ⊤ V0).op (hN.symm ▸ σterm))) y := by
    rw [← VectorBundleCore.localTrivAt_def]
    exact hcoord
  refine hcoord'.trans ?_
  refine (Point.evaluate_res (le_inf le_top inf_le_right : W ≤ ⊤ ⊓ V0) _ _ hy).trans ?_
  exact congrArg (fun sec ↦ Point.evaluate W sec y) (hAW.trans heq)

/-- **The canonical section of `O(D)` for a smooth divisor.** It is the evaluation of the global
section `σ` of `O(D)` given by the inclusion of the ideal sheaf of `D`. It is holomorphic, vanishes
exactly on the complex points of `D`, and its coordinate in the preferred trivialization has nonzero
derivative at each zero. -/
theorem exists_divisorSection (Y : Over (Spec (CommRingCat.of ℂ))) (d e : ℕ)
    [SmoothOfRelativeDimension d Y.hom] (I : Y.left.IdealSheafData) (hI : I.IsEffectiveCartier)
    [SmoothOfRelativeDimension e (I.subschemeι ≫ Y.hom)] :
    ∃ (σ : Γ(hI.toInvertibleSheaf.dual.obj, ⊤))
      (s : ∀ x, (generalAnalyticLineBundle Y hI.toInvertibleSheaf.dual).Fiber x),
      (Scheme.Modules.unitHomEquivTop hI.toInvertibleSheaf.dual.obj).symm σ ≫
          eqToHom (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj hI.toInvertibleSheaf) =
        MonoidalClosed.curry ((ρ_ hI.toInvertibleSheaf.obj).hom ≫
          eqToHom hI.toInvertibleSheaf_obj ≫ I.sheafι) ∧
      ContMDiff 𝓘(ℂ, Fin d → ℂ) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) ω
        (fun x ↦ Bundle.TotalSpace.mk' ℂ x (s x)) ∧
      (∀ (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
          hI.toInvertibleSheaf.dual.obj).I) (y : ComplexPoint Y),
        y ∈ (generalAnalyticLineBundle Y hI.toInvertibleSheaf.dual).baseSet i →
        (((generalAnalyticLineBundle Y hI.toInvertibleSheaf.dual).localTriv i) ⟨y, s y⟩).2 =
          Point.evaluate ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
              hI.toInvertibleSheaf.dual.obj).X i)
            (Scheme.Modules.trivializationCoordinate hI.toInvertibleSheaf.dual.obj
              ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible
                hI.toInvertibleSheaf.dual.obj).iso i) (𝟙 _)
              (hI.toInvertibleSheaf.dual.obj.presheaf.map (homOfLE le_top).op σ)) y) ∧
      (∀ x, s x = 0 ↔ x ∈ Set.range (Point.map
        (Over.homMk I.subschemeι rfl : Over.mk (I.subschemeι ≫ Y.hom) ⟶ Y))) ∧
      ∀ x, s x = 0 → mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ)
        (fun y ↦ (trivializationAt ℂ
          (generalAnalyticLineBundle Y hI.toInvertibleSheaf.dual).Fiber x ⟨y, s y⟩).2) x ≠ 0 := by
  obtain ⟨σ, s, hσ, hs, hframe, hloc⟩ := exists_divisorSection_local Y d I hI
  let Z := generalAnalyticLineBundle Y hI.toInvertibleSheaf.dual
  have hsupp (p : ComplexPoint Y) : p ∈ Set.range (Point.map
      (Over.homMk I.subschemeι rfl : Over.mk (I.subschemeι ≫ Y.hom) ⟶ Y)) ↔
      p.underlying ∈ I.support := by
    have : IsClosedImmersion (Over.homMk I.subschemeι rfl :
        Over.mk (I.subschemeι ≫ Y.hom) ⟶ Y).left := inferInstanceAs (IsClosedImmersion I.subschemeι)
    rw [ComplexPoint.range_map_of_closedImmersion]
    show p.underlying ∈ Set.range I.subschemeι ↔ _
    rw [Scheme.IdealSheafData.range_subschemeι]
    rfl
  have key (p : ComplexPoint Y) : ∃ (W : Y.left.Opens) (hpW : p.underlying ∈ W) (c : Γ(Y.left, W)),
      (∀ y ∈ Point.overOpen W, ((Z.localTrivAt p) ⟨y, s y⟩).2 = Point.evaluate W c y) ∧
      (Point.evaluate W c p = 0 ↔ p.underlying ∈ I.support) ∧
      (p.underlying ∈ I.support → Y.left.presheaf.germ W p.underlying hpW c ∉
        (IsLocalRing.maximalIdeal (Y.left.presheaf.stalk p.underlying)) ^ 2) := by
    obtain ⟨U, g, W, hWU, u, hIg, hpW, hu, hval⟩ := hloc p
    have hgerm : Y.left.presheaf.germ W p.underlying hpW
        (u * Y.left.presheaf.map (homOfLE hWU).op g) =
        Y.left.presheaf.germ W p.underlying hpW u *
          Y.left.presheaf.germ U.1 p.underlying (hWU hpW) g := by
      rw [map_mul]
      exact congrArg _ (Y.left.presheaf.germ_res_apply (homOfLE hWU) p.underlying hpW g)
    have huu : IsUnit (Y.left.presheaf.germ W p.underlying hpW u) :=
      hu.map (Y.left.presheaf.germ W p.underlying hpW).hom
    refine ⟨W, hpW, _, hval, ?_, fun hp hmem ↦ ?_⟩
    · have h1 := Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero
        (u * Y.left.presheaf.map (homOfLE hWU).op g) p hpW
      have h2 := Y.left.mem_basicOpen (u * Y.left.presheaf.map (homOfLE hWU).op g) p.underlying hpW
      rw [hgerm, huu.mul_left_iff] at h2
      rw [← isUnit_germ_divisorEquation_iff I U g hIg p.underlying (hWU hpW)]
      exact ((not_congr h1).trans not_not).symm.trans (not_congr h2)
    · rw [hgerm] at hmem
      exact divisorEquation_germ_notMem_maximalIdeal_sq Y.hom d e I hI U g hIg p.underlying
        (hWU hpW) hp ((Ideal.unit_mul_mem_iff_mem _ huu).mp hmem)
  have hzero (p : ComplexPoint Y) : s p = 0 ↔ p.underlying ∈ I.support := by
    obtain ⟨W, hpW, c, hval, h0, -⟩ := key p
    rw [← h0, ← hval p hpW]
    exact Eq.congr_left (congrArg Prod.snd (Z.localTrivAt_apply (⟨p, s p⟩ : Z.TotalSpace))).symm
  refine ⟨σ, s, hσ, hs, hframe, fun x ↦ (hzero x).trans (hsupp x).symm, fun p hp ↦ ?_⟩
  obtain ⟨W, hpW, c, hval, h0, hsq⟩ := key p
  have hp' := (hzero p).mp hp
  have hne := mfderiv_evaluate_ne_zero_of_germ_notMem_sq (n := d) p W hpW c (h0.mpr hp') (hsq hp')
  have hev : (fun y ↦ (trivializationAt ℂ Z.Fiber p ⟨y, s y⟩).2) =ᶠ[𝓝 p]
      fun y ↦ Point.evaluate W c y := by
    filter_upwards [(Point.isOpen_overOpen W).mem_nhds hpW] with y hy
    exact hval y hy
  intro h
  exact hne (hev.mfderiv_eq.symm.trans h)

end HodgeAtoms
