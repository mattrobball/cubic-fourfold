module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Length
import TauCeti.AlgebraicGeometry.IdealSheaf.Rank
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Analysis.Analytic.Order
import Hironaka.Manifold.AdaptedChart
import Hironaka.Manifold.BlowUp.Atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_cartier_order_independent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_cartier_stalk_ideal_span_germ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_cartier_stalk_analytic_representative
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothStalk
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization
import TauCeti.RingTheory.DiscreteValuationRing.Length

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

/-- At a complex point on a smooth projective curve, the vanishing order in any
holomorphic local coordinate centred at the point, of a regular equation for an
effective Cartier ideal, is the length of the algebraic local-ring quotient by
that ideal. -/
@[blueprint "analytic_cartier_local_stalk_length"]
theorem analyticCartierLocalStalkLength
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left]
    (I : C.left.IdealSheafData) (hI : I.IsEffectiveCartierIdeal)
    (p : ComplexPoint C) (U : C.left.affineOpens) (g : Γ(C.left, U))
    (hpU : p.underlying ∈ U.1)
    (hg : g ∈ nonZeroDivisors Γ(C.left, U))
    (hIg : I.ideal U = Ideal.span {g})
    (c : OpenPartialHomeomorph (ComplexPoint C) (Fin 1 → ℂ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C))
    (hpc : p ∈ c.source) (hcp : c p = 0) :
    (analyticOrderNatAt
      (fun z : ℂ => Point.evaluate U.1 g (c.symm (fun _ => z))) 0 : ℤ) =
      ((Module.length (C.left.presheaf.stalk p.underlying)
        (C.left.presheaf.stalk p.underlying ⧸
          (Scheme.IdealSheafData.stalkIdeal I.subschemeι.ker) p.underlying)).toNat : ℤ) := by
  set e := ComplexPoint.localChart C 1 p with he_def
  set a := e p 0 with ha_def
  set D := ComplexPoint.localEtaleCoordinates C 1 p with hD_def
  have hpe : p ∈ e.source := ComplexPoint.mem_localChart_source C 1 p
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) :=
    IsManifold.chart_mem_maximalAtlas p
  obtain ⟨L, hL, rep⟩ := analyticCartierStalkAnalyticRepresentative C p
  have hmem : p.underlying ∈ D.neighborhood :=
    ComplexPoint.mem_coordinateNeighborhood_of_mem_localChart_source C 1 p p hpe
  have hm : p.underlying ∈ D.ambientCoordinateOpen := by
    have hAmb : D.ambientCoordinateOpen = D.neighborhood :=
      Scheme.Opens.ι_image_top D.neighborhood
    rw [hAmb]
    exact hmem
  let sconst : Γ(C.left, ⊤) := C.hom.appTop ((Scheme.ΓSpecIso ↧ℂ).inv a)
  let t : C.left.presheaf.stalk p.underlying :=
    C.left.presheaf.germ D.ambientCoordinateOpen p.underlying hm
        (D.ambientCoordinateSection 0) -
      C.left.presheaf.germ ⊤ p.underlying trivial sconst
  have hconst_eval : ∀ q : ComplexPoint C, Point.evaluate ⊤ sconst q = a := by
    intro q
    rw [ComplexPoint.evaluate_top_eq_appTop]
    have hcat : C.hom.appTop ≫ q.left.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, Over.w q]
      exact Scheme.Hom.id_appTop
    have happ : q.left.appTop sconst = (Scheme.ΓSpecIso ↧ℂ).inv a := by
      have h := DFunLike.congr_fun (congrArg ConcreteCategory.hom hcat)
        ((Scheme.ΓSpecIso ↧ℂ).inv a)
      simpa [sconst] using h
    rw [happ]
    have h := DFunLike.congr_fun
      (congrArg ConcreteCategory.hom (Scheme.ΓSpecIso ↧ℂ).inv_hom_id) a
    simpa using h
  have hcoord_ev : (fun z : ℂ => Point.evaluate D.ambientCoordinateOpen
        (D.ambientCoordinateSection 0) (e.symm (fun _ => z))) =ᶠ[𝓝 a] (fun z : ℂ => z) := by
    have hconstE : (fun _ : Fin 1 => e p 0) = e p := by
      simpa only [Function.const_def] using (eq_const_of_subsingleton (e p) 0).symm
    have hc0 : ContinuousAt (fun z : ℂ => fun _ : Fin 1 => z) (e p 0) :=
      continuousAt_pi.mpr fun _ => continuousAt_id
    have htarget : ∀ᶠ z in 𝓝 (e p 0),
        z ∈ (fun z : ℂ => fun _ : Fin 1 => z) ⁻¹' e.target :=
      hc0 (by simpa only [hconstE] using e.open_target.mem_nhds (e.map_source hpe))
    filter_upwards [htarget] with z hz
    have hq : e.symm (fun _ : Fin 1 => z) ∈ e.source := e.symm.map_source hz
    have heq := ComplexPoint.localChart_apply_component_eq_evaluate C 1 p
      (e.symm (fun _ => z)) hq 0
    rw [e.right_inv hz] at heq
    exact heq.symm
  have htL : L t = ↑(fun z : ℂ => z - a) := by
    have hconstfun : (fun z : ℂ => Point.evaluate ⊤ sconst (e.symm (fun _ => z))) =
        fun _ => a := funext fun z => hconst_eval _
    show L (C.left.presheaf.germ D.ambientCoordinateOpen p.underlying hm
        (D.ambientCoordinateSection 0) -
      C.left.presheaf.germ ⊤ p.underlying trivial sconst) = _
    rw [map_sub, hL _ hm _, hL ⊤ trivial sconst, hconstfun, ← Filter.Germ.coe_sub]
    apply Filter.EventuallyEq.germ_eq
    filter_upwards [hcoord_ev] with z hz
    simp only [Pi.sub_apply]
    exact congrArg (· - a) hz
  have han_sub : AnalyticAt ℂ (fun z : ℂ => z - a) a :=
    analyticAt_id.sub analyticAt_const
  have hord_tfun : analyticOrderAt (fun z : ℂ => z - a) a = 1 :=
    analyticOrderAt_id_sub_const_self
  have hunit_iff_order : ∀ (b : C.left.presheaf.stalk p.underlying) (u : ℂ → ℂ),
      AnalyticAt ℂ u a → ↑u = L b → (analyticOrderAt u a = 0 ↔ IsUnit b) := by
    intro b u hau hu
    obtain ⟨u', hau', hu', hb'⟩ := rep b
    have hev : u =ᶠ[𝓝 a] u' := Filter.Germ.coe_eq.mp (by rw [hu, hu'])
    rw [analyticOrderAt_congr hev, hau'.analyticOrderAt_eq_zero]
    exact hb'
  have ht_not_unit : ¬ IsUnit t := by
    intro htu
    obtain ⟨u, hau, hu, -⟩ := rep t
    have hord0 := (hunit_iff_order t u hau hu).mpr htu
    have hev : u =ᶠ[𝓝 a] (fun z : ℂ => z - a) :=
      Filter.Germ.coe_eq.mp (by rw [hu, htL])
    rw [analyticOrderAt_congr hev, hord_tfun] at hord0
    simp at hord0
  have ht_irred : Irreducible t := by
    refine ⟨ht_not_unit, fun x y hxy => ?_⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨ux, haux, hux, -⟩ := rep x
    obtain ⟨uy, hauy, huy, -⟩ := rep y
    have hx1 : (1 : ℕ∞) ≤ analyticOrderAt ux a := by
      rw [ENat.one_le_iff_ne_zero]
      intro h0
      exact hcon.1 ((hunit_iff_order x ux haux hux).mp h0)
    have hy1 : (1 : ℕ∞) ≤ analyticOrderAt uy a := by
      rw [ENat.one_le_iff_ne_zero]
      intro h0
      exact hcon.2 ((hunit_iff_order y uy hauy huy).mp h0)
    have hev_prod : (ux * uy) =ᶠ[𝓝 a] (fun z : ℂ => z - a) := by
      apply Filter.Germ.coe_eq.mp
      rw [Filter.Germ.coe_mul, hux, huy, ← map_mul, ← hxy, htL]
    have hsum : analyticOrderAt ux a + analyticOrderAt uy a = 1 := by
      rw [← analyticOrderAt_mul haux hauy, analyticOrderAt_congr hev_prod, hord_tfun]
    have hle : (1 : ℕ∞) + 1 ≤ analyticOrderAt ux a + analyticOrderAt uy a :=
      add_le_add hx1 hy1
    rw [hsum] at hle
    norm_num at hle
  haveI hSmooth : AlgebraicGeometry.Smooth C.hom :=
    SmoothOfRelativeDimension.smooth 1 C.hom
  haveI hInt : AlgebraicGeometry.IsIntegral C.left :=
    Stacks.AlgebraicGeometry.isIntegral_of_smooth_of_connectedSpace C.hom
  haveI hNonempty : Nonempty C.left := ConnectedSpace.toNonempty
  haveI hCurve : Stacks.AlgebraicGeometry.IsCurve ℂ C.hom := by
    rw [Stacks.AlgebraicGeometry.isCurve_iff]
    refine ⟨{ toIsIntegral := hInt }, ?_⟩
    exact_mod_cast Stacks.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 C.hom
  have hclosed : IsClosed ({p.underlying} : Set C.left) := by
    have h := (pointEquivClosedPoint C.hom ⟨p.left, Over.w p⟩).property
    rw [pointEquivClosedPoint_apply_coe] at h
    have hfst : p.left (IsLocalRing.closedPoint ℂ) = p.underlying := by
      rw [← SpecToEquivOfLocalRing_apply_fst]
      rfl
    rwa [hfst] at h
  haveI hDVR : IsDiscreteValuationRing (C.left.presheaf.stalk p.underlying) :=
    Stacks.AlgebraicGeometry.IsCurve.isDiscreteValuationRing_stalk_of_isClosed ℂ C.hom hclosed
  obtain ⟨hspan, hbne⟩ :=
    analyticCartierStalkIdealSpanGerm I U p.underlying g hpU hg hIg
  obtain ⟨n, u0, hbfact⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hbne ht_irred
  obtain ⟨uu, hau, huu, huunit⟩ := rep (u0 : C.left.presheaf.stalk p.underlying)
  have huu_ne : uu a ≠ 0 := huunit.mpr (Units.isUnit u0)
  have hord_uu : analyticOrderAt uu a = 0 := hau.analyticOrderAt_eq_zero.mpr huu_ne
  have hord_prod : analyticOrderAt (uu * (fun z : ℂ => z - a) ^ n) a = (n : ℕ∞) := by
    rw [analyticOrderAt_mul hau (han_sub.pow n), analyticOrderAt_pow han_sub,
      hord_uu, hord_tfun]
    simp
  have hLg : L (C.left.presheaf.germ U.1 p.underlying hpU g) =
      ↑(fun z : ℂ => Point.evaluate U.1 g (e.symm (fun _ => z))) := hL U.1 hpU g
  have hprod_germ : L (C.left.presheaf.germ U.1 p.underlying hpU g) =
      ↑(uu * (fun z : ℂ => z - a) ^ n) := by
    rw [hbfact, map_mul, map_pow, htL, ← huu]
    simp only [Filter.Germ.coe_mul, Filter.Germ.coe_pow]
  have hev_g : (fun z : ℂ => Point.evaluate U.1 g (e.symm (fun _ => z))) =ᶠ[𝓝 a]
      (uu * (fun z : ℂ => z - a) ^ n) :=
    Filter.Germ.coe_eq.mp (hLg.symm.trans hprod_germ)
  have hord_e : analyticOrderAt
      (fun z : ℂ => Point.evaluate U.1 g (e.symm (fun _ => z))) a = (n : ℕ∞) := by
    rw [analyticOrderAt_congr hev_g]
    exact hord_prod
  have hlen : Module.length (C.left.presheaf.stalk p.underlying)
      (C.left.presheaf.stalk p.underlying ⧸
        (Scheme.IdealSheafData.stalkIdeal I.subschemeι.ker) p.underlying) = (n : ℕ∞) := by
    rw [hspan, IsDiscreteValuationRing.length_quotient_span_singleton_eq_addVal,
      hbfact, IsDiscreteValuationRing.addVal_def' u0 ht_irred n]
  have htransfer := analyticCartierOrderIndependent C I p U U hpU hpU g g hg hg hIg hIg
    e c he hc hpe hpc
  have hc0 : c p 0 = 0 := by rw [hcp]; rfl
  have hord_c : analyticOrderAt
      (fun z : ℂ => Point.evaluate U.1 g (c.symm (fun _ => z))) 0 = (n : ℕ∞) := by
    rw [← hc0, ← htransfer]
    exact hord_e
  have hnat_c : analyticOrderNatAt
      (fun z : ℂ => Point.evaluate U.1 g (c.symm (fun _ => z))) 0 = n := by
    unfold analyticOrderNatAt
    rw [hord_c]
    simp
  rw [hnat_c, hlen]
  simp

/-- The chosen-chart form of `analyticCartierLocalStalkLength`: the vanishing
order in the library chart at `p`, taken at the coordinate of `p`. -/
theorem analyticCartierLocalStalkLength_localChart
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left]
    (I : C.left.IdealSheafData) (hI : I.IsEffectiveCartierIdeal)
    (p : ComplexPoint C) (U : C.left.affineOpens) (g : Γ(C.left, U))
    (hpU : p.underlying ∈ U.1)
    (hg : g ∈ nonZeroDivisors Γ(C.left, U))
    (hIg : I.ideal U = Ideal.span {g}) :
    (analyticOrderNatAt
      (fun z : ℂ => Point.evaluate U.1 g
        ((ComplexPoint.localChart C 1 p).symm (fun _ => z)))
      (ComplexPoint.localChart C 1 p p 0) : ℤ) =
      ((Module.length (C.left.presheaf.stalk p.underlying)
        (C.left.presheaf.stalk p.underlying ⧸
          (Scheme.IdealSheafData.stalkIdeal I.subschemeι.ker) p.underlying)).toNat : ℤ) := by
  set e := ComplexPoint.localChart C 1 p with he_def
  have hpe : p ∈ e.source := ComplexPoint.mem_localChart_source C 1 p
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) :=
    IsManifold.chart_mem_maximalAtlas p
  let c := e.trans (Homeomorph.addRight (-(e p))).toOpenPartialHomeomorph
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) :=
    Manifold.trans_mem_maximalAtlas he (Manifold.addRight_mem_contDiffGroupoid _)
  have hpc : p ∈ c.source := ⟨hpe, Set.mem_univ _⟩
  have hcp : c p = 0 := by simp [c]
  have hmain := analyticCartierLocalStalkLength C I hI p U g hpU hg hIg c hc hpc hcp
  have hord := analyticCartierOrderIndependent C I p U U hpU hpU g g hg hg hIg hIg
    e c he hc hpe hpc
  have hnat : analyticOrderNatAt
        (fun z : ℂ => Point.evaluate U.1 g (e.symm (fun _ => z))) (e p 0) =
      analyticOrderNatAt
        (fun z : ℂ => Point.evaluate U.1 g (c.symm (fun _ => z))) 0 := by
    have h0 : c p 0 = 0 := by rw [hcp]; rfl
    unfold analyticOrderNatAt
    rw [hord, h0]
  rw [hnat]
  exact hmain

end HodgeAtoms
