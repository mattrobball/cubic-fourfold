module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.line_bundle_section_divisor
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Local.LocalHomology
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.section_chern_normal_slice.prime_section_normal_image.fderiv_not_mem_sq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.section_chern_normal_slice.prime_section_normal_image.germ_not_mem_sq
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.NormalCoordinates
import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.AnalyticLeftInverse
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.AlgebraicGeometry.Scheme.Regular

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

namespace HodgeAtoms

/-- For a simple prime section `t` vanishing to order one along `E₀`, the local chart coordinate
of `t` restricted to the complex normal line in the smooth closed-support restriction chart at
`z` vanishes at `0` and has a nonzero complex derivative at `0`. -/
@[blueprint "prime_section_normal_slice_simple_zero"]
theorem prime_section_normal_slice_simple_zero
    (k : ℕ) (X : Over (Spec ↧ℂ))
    [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension (k + 1) X.hom]
    [IsProjective X.hom] [ConnectedSpace X.left]
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
    (t : Γ(M.obj, ⊤)) (ht : t ≠ 0)
    (E₀ : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left)
    (hself : TauCeti.AlgebraicGeometry.WeilDivisor.coeff
      (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) M.obj t ht) E₀ = 1)
    (hother : ∀ E' : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left, E' ≠ E₀ →
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff
        (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) M.obj t ht) E' = 0)
    (V : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral V.left] (i : V ⟶ X) [IsClosedImmersion i.left]
    (hsupport : Set.range i.left = closure ({(E₀ : X.left)} : Set X.left))
    (U Z : Over (Spec ↧ℂ)) (j : U ⟶ X) [IsOpenImmersion j.left]
    (q : Z ⟶ U) [IsClosedImmersion q.left]
    [SmoothOfRelativeDimension (k + 1) U.hom] [SmoothOfRelativeDimension k Z.hom]
    (z : ComplexPoint Z)
    (hpreimage : ∀ x : ComplexPoint U,
      Point.map j x ∈ Set.range (Point.map i) ↔ x ∈ Set.range (Point.map q)) :
    let L := generalAnalyticLineBundle X M
    let triv := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M.obj
    let b := Point.map j (Point.map q z)
    let α := L.indexAt b
    let cα := Scheme.Modules.trivializationCoordinate M.obj (triv.iso α) (𝟙 (triv.X α))
      (M.obj.presheaf.map (homOfLE le_top).op t)
    let e := smoothClosedSupportRestrictionChart U Z q k (k + 1) z ⊤
    let g : ℂ → ℂ := fun u =>
      Point.evaluate (triv.X α) cα
        (Point.map j (e.symm (localChart Z k z z, fun _ => u)))
    g 0 = 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt g c 0 := by
  intro L triv b α cα e g
  let : AlgebraicGeometry.IsNoetherian X.left := AlgebraicGeometry.isNoetherian_of_isProjective X
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := k + 1) (f := X.hom)
  let : ∀ y : X.left, IsRegularLocalRing (X.left.presheaf.stalk y) :=
    fun y => TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth X.hom y
  -- Step 1: `cα` evaluates to `0` at every complex point of `triv.X α` lying in `i(V(ℂ))`.
  have hvanish_of_mem_i : ∀ y : ComplexPoint X,
      y ∈ Point.overOpen (triv.X α) → y ∈ Set.range (Point.map i) →
        Point.evaluate (triv.X α) cα y = 0 := by
    intro y hyα hyi
    have hy_cl : y.underlying ∈ closure ({(E₀ : X.left)} : Set X.left) := by
      rw [← hsupport]
      rw [ComplexPoint.range_map_of_closedImmersion i] at hyi
      exact hyi
    have hspec : (E₀ : X.left) ⤳ y.underlying := specializes_iff_mem_closure.mpr hy_cl
    have hE₀α : (E₀ : X.left) ∈ triv.X α := hspec.mem_open (triv.X α).isOpen hyα
    have : Nonempty (triv.X α) := ⟨⟨y.underlying, hyα⟩⟩
    have hord1 : X.left.ord (X.left.germToFunctionField (triv.X α) cα) E₀ = 1 := by
      have hcf := (OfflineLineSectionDivisor.lineBundleSectionDivisor_coeff
        (k := k) M.obj t ht (triv.X α) (triv.iso α) (triv.X α) (triv.iso α) E₀ hE₀α hE₀α).1
      rw [← hcf, hself]
    have hgerm_not_unit : ¬ IsUnit (X.left.presheaf.germ (triv.X α) y.underlying hyα cα) := by
      intro hu
      have hgerm_ne : X.left.presheaf.germ (triv.X α) y.underlying hyα cα ≠ 0 := hu.ne_zero
      have hord0 : X.left.ord (X.left.germToFunctionField (triv.X α) cα) E₀ = 0 := by
        rw [← X.left.algebraMap_germ_eq_germToFunctionField hyα cα,
          TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff
            E₀.property hspec hgerm_ne]
        intro hmem
        rw [Ideal.mem_comap] at hmem
        have hspec_u : IsUnit ((X.left.presheaf.stalkSpecializes hspec).hom
            (X.left.presheaf.germ (triv.X α) y.underlying hyα cα)) :=
          hu.map (X.left.presheaf.stalkSpecializes hspec).hom
        exact (IsLocalRing.mem_maximalIdeal _).mp hmem hspec_u
      omega
    by_contra hne
    have hmemBasic : y ∈ Point.overOpen (X.left.basicOpen cα) :=
      (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero (X := X) (U := triv.X α) cα y hyα).mpr hne
    exact hgerm_not_unit ((X.left.mem_basicOpen' cα ⟨y.underlying, hyα⟩).mp hmemBasic)
  have he_zero : e.symm (localChart Z k z z, (0 : Fin (k + 1 - k) → ℂ)) = Point.map q z := by
    have hsrc := smoothClosedSupportRestrictionChart_mem_source U Z q k (k + 1) z ⊤ (by trivial)
    have hctr := smoothClosedSupportRestrictionChart_center U Z q k (k + 1) z ⊤
    rw [← hctr, e.left_inv hsrc]
  have hb_base : b ∈ Point.overOpen (triv.X α) :=
    (generalAnalyticLineBundle_baseSet X M α) ▸ L.mem_baseSet_at b
  have hb_mem_i : b ∈ Set.range (Point.map i) := (hpreimage (Point.map q z)).mpr ⟨z, rfl⟩
  have hg0 : g 0 = 0 := by
    change Point.evaluate (triv.X α) cα
      (Point.map j (e.symm (localChart Z k z z, (0 : Fin (k + 1 - k) → ℂ)))) = 0
    rw [he_zero]
    exact hvanish_of_mem_i b hb_base hb_mem_i
  -- Step 2: Identify `g` near `0` with `u ↦ F (p₀ + u • v₀)` in `localChart U (k + 1) (Point.map q z)`.
  let qz : ComplexPoint U := Point.map q z
  let eU := localChart U (k + 1) qz
  let p₀ : Fin (k + 1) → ℂ := eU qz
  let v₀ : Fin (k + 1) → ℂ :=
    ((closedImmersionNormalKernelEquiv U Z q k (k + 1) z).symm (fun _ => 1)).1
  let cU : Γ(U.left, j.left ⁻¹ᵁ triv.X α) := j.left.app (triv.X α) cα
  let F : (Fin (k + 1) → ℂ) → ℂ := fun y =>
    Point.evaluate (j.left ⁻¹ᵁ triv.X α) cU (eU.symm y)
  have hF_eq : ∀ y : Fin (k + 1) → ℂ,
      F y = Point.evaluate (triv.X α) cα (Point.map j (eU.symm y)) := fun y =>
    (Point.evaluate_map j (triv.X α) cα (eU.symm y)).symm
  have hp₀_target : p₀ ∈ eU.target := eU.map_source (mem_localChart_source U (k + 1) qz)
  have hqz_over : qz ∈ Point.overOpen (j.left ⁻¹ᵁ triv.X α) :=
    (Point.mem_overOpen_map_iff j qz (triv.X α)).mp hb_base
  have hF_analytic : AnalyticAt ℂ F p₀ := by
    apply analyticAt_localChart_symm_evaluate U (k + 1) qz hp₀_target (j.left ⁻¹ᵁ triv.X α) cU
    change eU.symm (eU qz) ∈ Point.overOpen (j.left ⁻¹ᵁ triv.X α)
    rw [eU.left_inv (mem_localChart_source U (k + 1) qz)]
    exact hqz_over
  have hg_ev : g =ᶠ[nhds 0] fun u : ℂ => F (p₀ + u • v₀) := by
    have htarget : (localChart Z k z z, (0 : Fin (k + 1 - k) → ℂ)) ∈ e.target := by
      have hsrc := smoothClosedSupportRestrictionChart_mem_source U Z q k (k + 1) z ⊤ (by trivial)
      have hmap := e.map_source hsrc
      have hctr : e qz = (localChart Z k z z, (0 : Fin (k + 1 - k) → ℂ)) :=
        smoothClosedSupportRestrictionChart_center U Z q k (k + 1) z ⊤
      rwa [hctr] at hmap
    have hpair_cont : ContinuousAt (fun u : ℂ => (localChart Z k z z, fun _ : Fin (k + 1 - k) => u)) 0 :=
      continuousAt_const.prodMk (continuous_pi fun _ => continuous_id).continuousAt
    filter_upwards [hpair_cont (e.open_target.mem_nhds htarget)] with u _
    rw [hF_eq]
    refine congrArg (fun w : ComplexPoint U => Point.evaluate (triv.X α) cα (Point.map j w)) ?_
    change e.symm (localChart Z k z z, fun _ => u) = eU.symm (p₀ + u • v₀)
    have hv_eq : ((closedImmersionNormalKernelEquiv U Z q k (k + 1) z).symm
        (fun _ : Fin (k + 1 - k) => u)).1 = u • v₀ := by
      have hsmul : (fun _ : Fin (k + 1 - k) => u) = u • (fun _ : Fin (k + 1 - k) => (1 : ℂ)) := by
        ext _; simp
      rw [hsmul, map_smul]
      rfl
    have hnorm_apply : closedImmersionNormalChart U Z q k (k + 1) z
        (localChart Z k z z,
          (closedImmersionNormalKernelEquiv U Z q k (k + 1) z).symm (fun _ => u)) =
        p₀ + u • v₀ := by
      rw [closedImmersionNormalChart_apply, inclusionInComplexCharts_at_center, hv_eq]
    exact congrArg eU.symm hnorm_apply
  have hg_deriv : HasDerivAt g (fderiv ℂ F p₀ v₀) 0 := by
    have hline : HasDerivAt (fun u : ℂ => p₀ + u • v₀) v₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₀).const_add p₀
    have hcomp : HasDerivAt (fun u : ℂ => F (p₀ + u • v₀)) (fderiv ℂ F p₀ v₀) 0 := by
      have hF0 : HasFDerivAt F (fderiv ℂ F p₀) (p₀ + (0 : ℂ) • v₀) := by
        simpa using hF_analytic.differentiableAt.hasFDerivAt
      exact hF0.comp_hasDerivAt 0 hline
    exact hcomp.congr_of_eventuallyEq hg_ev
  refine ⟨hg0, fderiv ℂ F p₀ v₀, ?_, hg_deriv⟩
  -- Step 3: Show `fderiv ℂ F p₀ v₀ ≠ 0`.
  let eZ := localChart Z k z
  let incl := inclusionInComplexCharts U Z q k (k + 1) z
  have hF_incl_zero : (fun w => F (incl w)) =ᶠ[nhds (eZ z)] fun _ => (0 : ℂ) := by
    have hzZ : z ∈ eZ.source := mem_localChart_source Z k z
    have hzZt : eZ z ∈ eZ.target := eZ.map_source hzZ
    have hcont_q : ContinuousAt (fun w => Point.map q (eZ.symm w)) (eZ z) :=
      (Point.continuous_map q).continuousAt.comp (eZ.continuousAt_symm hzZt)
    have hq0 : Point.map q (eZ.symm (eZ z)) = qz := by rw [eZ.left_inv hzZ]
    have hsrcU : ∀ᶠ w in nhds (eZ z), Point.map q (eZ.symm w) ∈ eU.source :=
      hcont_q (eU.open_source.mem_nhds
        (by dsimp only; rw [hq0]; exact mem_localChart_source U (k + 1) qz))
    have hoverX : ∀ᶠ w in nhds (eZ z),
        Point.map j (Point.map q (eZ.symm w)) ∈ Point.overOpen (triv.X α) :=
      ((Point.continuous_map j).continuousAt.comp hcont_q)
        ((Point.isOpen_overOpen (triv.X α)).mem_nhds
          (by dsimp only [Function.comp_apply]; rw [hq0]; exact hb_base))
    filter_upwards [hsrcU, hoverX] with w hwU hwX
    rw [hF_eq]
    have hincl_symm : eU.symm (incl w) = Point.map q (eZ.symm w) := eU.left_inv hwU
    rw [hincl_symm]
    exact hvanish_of_mem_i _ hwX ((hpreimage _).mpr ⟨eZ.symm w, rfl⟩)
  have hcomp_zero : (fderiv ℂ F p₀).comp (fderiv ℂ incl (eZ z)) = 0 := by
    have hincl_an : AnalyticAt ℂ incl (eZ z) := analyticAt_inclusionInComplexCharts U Z q k (k + 1) z
    have hincl0 : incl (eZ z) = p₀ := inclusionInComplexCharts_at_center U Z q k (k + 1) z
    have hF_at : HasFDerivAt F (fderiv ℂ F p₀) (incl (eZ z)) := by
      rw [hincl0]
      exact hF_analytic.differentiableAt.hasFDerivAt
    have hc := hF_at.comp (eZ z) hincl_an.differentiableAt.hasFDerivAt
    exact (hc.congr_of_eventuallyEq hF_incl_zero.symm).unique (hasFDerivAt_const (0 : ℂ) (eZ z))
  intro hv₀_zero
  have hfderiv_zero : fderiv ℂ F p₀ = 0 := by
    let P := closedImmersionDerivativeProjection U Z q k (k + 1) z
    let A := fderiv ℂ incl (eZ z)
    have hPA : P.comp A = ContinuousLinearMap.id ℂ (Fin k → ℂ) :=
      closedImmersionDerivativeProjection_leftInverse U Z q k (k + 1) z
    ext w
    have hker : w - A (P w) ∈ P.ker := by
      rw [LinearMap.mem_ker, map_sub]
      change P w - (P.comp A) (P w) = 0
      rw [hPA, ContinuousLinearMap.id_apply, sub_self]
    let coeff : ℂ :=
      (closedImmersionNormalKernelEquiv U Z q k (k + 1) z ⟨w - A (P w), hker⟩) ⟨0, by omega⟩
    have hker_eq : w - A (P w) = coeff • v₀ := by
      have heq_vec : closedImmersionNormalKernelEquiv U Z q k (k + 1) z ⟨w - A (P w), hker⟩ =
          coeff • (fun _ : Fin (k + 1 - k) => (1 : ℂ)) := by
        ext idx
        have hidx : idx = ⟨0, by omega⟩ := by ext; omega
        rw [hidx]
        simp [coeff]
      have hsymm := congrArg
        (fun u => ((closedImmersionNormalKernelEquiv U Z q k (k + 1) z).symm u).1) heq_vec
      rw [ContinuousLinearEquiv.symm_apply_apply, map_smul, Submodule.coe_smul] at hsymm
      exact hsymm
    have hw_split : w = A (P w) + coeff • v₀ := by rw [← hker_eq]; abel
    rw [hw_split, map_add, map_smul, hv₀_zero, smul_zero, add_zero]
    exact congrArg (fun L => L (P w)) hcomp_zero
  have hcU_zero : Point.evaluate (j.left ⁻¹ᵁ triv.X α) cU qz = 0 := by
    rw [← Point.evaluate_map j (triv.X α) cα qz]
    exact hvanish_of_mem_i b hb_base hb_mem_i
  have hcU_mem_sq := smooth_evaluate_fderiv_zero_mem_maximalIdeal_sq (k + 1) U qz
    (j.left ⁻¹ᵁ triv.X α) hqz_over cU hcU_zero hfderiv_zero
  exact prime_section_germ_not_mem_maximalIdeal_sq k X M t ht E₀ hself hother V i hsupport
    U Z j q z hpreimage (triv.X α) (triv.iso α) hb_base hcU_mem_sq

end HodgeAtoms
