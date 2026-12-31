module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.degreewise_completion_continuity.stationary_substitution_finiteness.active_degree_bound
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.degree

public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.center_series_facts
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_data_facts
import HodgeAtoms.Nodes.«def».iritani.center_substitution.lattice_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_supercomm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.center_coordinate_pushforward
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.restricted_series_shift
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.cone_family_substitution
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.master_big_j.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.weights.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twisted_cone_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.psi_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant

public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry DirectSum BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false
local notation "Master[" X "," I "]" => masterBlowup (SmoothProjectiveComplexVariety.over X) I
local notation "Center[" X "," I "," r "," hr "," hc "]" => (masterCenterNormalData X I r hr hc).1

open scoped Classical in
/-- The coefficients of the restricted master J-function are finite sums of coefficients of the twisted big
J-function of the center, with the substitution of the nonnegative part of the restricted series. -/
theorem masterCenterExpansion_eq_substitution
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) {K : ℕ}
    (frame : MasterEquivariantFrame X I g K)
    {J : Type} [Fintype J] [LinearOrder J]
    (φ : Module.Basis J ℂ (⨁ n : ℕ, Singular.Cohomology ℂ
      (TopCat.of (ComplexPoint (Center[X,I,r,hr,codimension]).over)) n))
    (degree : J → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (degree i) a) :
    letI : IsProjective (Master[X,I]).hom :=
      (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X Master[X,I] := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint Master[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint Master[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Master[X,I]) := complexPoint_continuousSMul Master[X,I]
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    let DW := effectiveNumericalCurveClasses (Master[X,I]).hom
    let DZ := effectiveNumericalCurveClasses (Center[X,I,r,hr,codimension]).structureMap
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let coord (d : DW) := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let φZ := φ.map (complexBettiToTauCeti (TopCat.of FZ))
    let bulkWeight (b : Fin K ×ₗ ℕ) : ℤ :=
      2 - (frame.degree (ofLex b).1 : ℤ) - 2 * ((ofLex b).2 : ℤ)
    ∀ (f : DW → ((Fin K ×ₗ ℕ) →₀ ℕ) →
        LocalizedBorelLoopCohomology (ComplexPoint Master[X,I]) ℂ)
      (e : DW → ((Fin K ×ₗ ℕ) →₀ ℕ) →
        LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ))),
      MasterEquivariantJFunction X I g frame f →
      (∀ d m, CenterInverseLambdaExpansion FZ
        (masterBorelRestrictionHom X.over I g (f d m)).2.1 (e d m)) →
    ∀ (hEff : ∀ x ∈ effMonomialCone (BW := Fin K ×ₗ ℕ) lat.2.1.1,
        {fs : List (_ × ((Fin K ×ₗ ℕ) →₀ ℕ)) |
          (∀ y ∈ fs, y ∈ effMonomialCone (BW := Fin K ×ₗ ℕ) lat.2.1.1 ∧ y ≠ 0) ∧
            fs.sum = x}.Finite)
      (hfib : ∀ l, {d | coord d = l}.Finite)
      (α : J ×ₗ (ℕ ×ₗ ℤ) → TwistSeries (familyTwist bulkWeight (effMonomialCone lat.2.1.1) hEff))
      (u : DZ → TwistSeries (familyTwist bulkWeight (effMonomialCone lat.2.1.1) hEff)),
      (∀ b s, (α b).coeff s = if s ∈ (familyTwist bulkWeight (effMonomialCone lat.2.1.1) hEff).K ∧
          (familyTwist bulkWeight (effMonomialCone lat.2.1.1) hEff).good s then
        ∑ d ∈ (hfib s.1).toFinset, centerDescendantInputCoefficient φZ e (ofLex b).1
          (ofLex (ofLex b).2).1 (ofLex (ofLex b).2).2 d s.2 else 0) →
      (∀ b, (α b).coeff 0 = 0) →
      (∀ d s, (u d).coeff s =
        if s = (((masterFourierNovikovExponents X I r hr codimension g).2.2 d).1, 0)
          then 1 else 0) →
    ∀ s, (s ∈ (familyTwist bulkWeight (effMonomialCone lat.2.1.1) hEff).K ∧
        (familyTwist bulkWeight (effMonomialCone lat.2.1.1) hEff).good s) → ∀ p a : ℤ,
      ∑ d ∈ (hfib s.1).toFinset, ((e d s.2).coeff (-a)).coeff (p - 1) =
        ∑ᶠ x : DZ × ((J ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ), (u x.1 * superMonomial α x.2).coeff s •
          (masterCenterTwistedBigJ X I r hr codimension g φ degree hφ x.1 x.2 p).coeff a := by
  classical
  intro FZ DW DZ lat coord φZ bulkWeight f e hf he hEff hfib α u hα hα0 hu s hs p a
  let W := masterEquivariantTarget X I
  let Z := Center[X,I,r,hr,codimension]
  let _ : IsProjective (Master[X,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let _ : ModObj (Torus).X W.over := g.action
  let _ : MulAction (𝟙_ (Over Base) ⟶ (Torus).X) (ComplexPoint W.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  let _ : MulAction ℂˣ (ComplexPoint W.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : ContinuousSMul ℂˣ (ComplexPoint W.over) := complexPoint_continuousSMul W.over
  have hW : (0 : ℤ) ∉ ({-1, 1} : Finset ℤ) := by decide
  obtain ⟨A, hA⟩ := exists_isAmple_of_smoothProjectiveComplexVariety W
  obtain ⟨hX, hZ, hXt, hall⟩ := fixedLocusTwistedRestriction.2 X I r hr codimension g
  have iX := ((isTorusFixedComponent_iff W X _).mp hX.1).1
  have iZ := ((isTorusFixedComponent_iff W Z _).mp hZ.1).1
  have iXt := ((isTorusFixedComponent_iff W (smoothCenterBlowupVariety X I r hr codimension) _).mp
    hXt.1).1
  have iZ' : IsClosedImmersion ((masterCenterNormalData X I r hr codimension).2.1.hom ≫
      g.centerComponent).left := iZ
  have hposfin : ∀ n : ℕ, {b : Fin K ×ₗ ℕ | (ofLex b).2 ≤ n}.Finite := fun n => by
    refine ((Set.finite_univ (α := Fin K)).prod (Set.finite_Iic n)).preimage
      (f := fun b : Fin K ×ₗ ℕ => ofLex b) ofLex.injective.injOn |>.subset fun b hb => ?_
    exact ⟨Set.mem_univ _, hb⟩
  have hφhom : ∀ i, ∃ a, φZ i = DirectSum.of (QRR.cohomologyPart Z) (degree i) a := fun i => by
    obtain ⟨c, hc⟩ := hφ i
    refine ⟨(complexBettiCompare (TopCat.of FZ) (degree i)).symm c, ?_⟩
    rw [show φZ i = complexBettiToTauCeti (TopCat.of FZ) (φ i) from
      Module.Basis.map_apply _ _ _, hc]
    rw [complexBettiToTauCeti, DirectSum.coe_congrLinearEquiv]
    exact DirectSum.lmap_of _ _ _
  have hφmem : ∀ i, φZ i ∈ DirectSum.summand ℂ (QRR.cohomologyPart Z) (degree i) := fun i => by
    obtain ⟨c, hc⟩ := hφhom i
    rw [hc]
    exact DirectSum.of_mem_summand _ _
  have hcone := (hall A hA frame (fun b => (ofLex b).2) hposfin f hf).2.1 φZ degree hφmem
  obtain ⟨hi, e', F, he', hF, hpt⟩ :=
    (restrictsToInverseEulerTwistedCone_iff W Z _ _ _ _ _ _ _ _ _).mp hcone
  -- the data on curve classes
  have hfac := master_curve_coordinate_mem_and_injective X I r hr codimension g
  let coordH : DW →+ _ := (AddMonoidHom.ofClass lat.1.2.1).comp
    ((AddMonoidHom.ofClass (masterBlowupCurveEquiv X.over I)).comp
      (AddSubmonoid.subtype DW))
  have hcoordH : ∀ d, coordH d = coord d := fun _ => rfl
  have hcoord0 : ∀ d, coordH d = 0 → d = 0 := fun d hd =>
    hfac.2 (hd.trans (map_zero coordH).symm)
  have hemb := master_coordinate_numericalInclusionPushforward X I r hr codimension g
  obtain ⟨-, -, -, -, -, hexfin, -⟩ := exists_center_integral_rank X I r hr codimension g
  -- the expansion shifted by one power of `z`
  have hshift : ∀ d m k p, ((e' d m).coeff k).coeff p = ((e d m).coeff k).coeff (p - 1) :=
    fun d m => centerInverseLambdaExpansion_localizedZ_mul_coeff X I r hr codimension g hi (f d m)
      (e' d m) (e d m) (he' d m) (he d m)
  have hdegev : ∀ d : DW, Even (lat.1.2.2.2
      (masterEffectiveOrdinaryCoordinate X I r hr codimension g d).val) := fun d => by
    rw [← masterEffectiveOrdinaryCoordinate_degree X I r hr codimension g d]
    exact HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.actualNovikovGrading_even
      W.over (TopologicalSpace.dim W.over.left) d
  have hrepr : ∀ d m c k i, φZ.repr (((e' d m).coeff c).coeff k) i ≠ 0 →
      (degree i : ℤ) + 2 * (k - 1) - 2 * c = -lat.1.2.2.2
        (masterEffectiveOrdinaryCoordinate X I r hr codimension g d).val -
          m.sum (fun j n => (n : ℤ) * bulkWeight j) := by
    intro d m c k i h
    rw [hshift] at h
    exact masterCenterExpansion_coeff_degree X I r hr codimension g frame f e hf he d m c (k - 1)
      (degree i) (homogeneous_basis_repr_ne_zero_component φ degree hφ _ i h)
  -- the two families of normal weight bundles are isomorphic
  have hiso := masterCenterNormalWeightFamily_iso_normal_and_trivial X I r hr codimension g
  have hV : ∀ α : ({-1, 1} : Finset ℤ), Nonempty
      ((masterCenterNormalWeightFamily X I r hr codimension g α).obj ≅
        (if α.1 = -1 then (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1.1 else
          FiniteLocallyFreeSheaf.free (masterCenterNormalData X I r hr codimension).1.scheme
            PUnit).obj) := by
    rintro ⟨α, hα⟩
    rcases Finset.mem_insert.mp hα with rfl | hα'
    · rw [ite_eq_left rfl]
      exact hiso.1
    · obtain rfl := Finset.mem_singleton.mp hα'
      rw [ite_eq_right (show ¬ (1 : ℤ) = -1 by decide)]
      exact hiso.2
  have hunit : ∀ i, φZ.repr 1 i ≠ 0 → Even (degree i) := by
    intro i h
    have h1 := homogeneous_basis_repr_ne_zero_component φ degree hφ 1 i h
    by_contra h2
    refine h1 ?_
    rw [DirectSum.one_def]
    exact DirectSum.of_eq_of_ne _ _ _ fun h0 => h2 (by rw [h0]; exact Even.zero)
  let emb := @numericalInclusionPushforward Z W _ iZ (Over.w
    ((masterCenterNormalData X I r hr codimension).2.1.hom ≫ g.centerComponent))
  have hu' : ∀ d s, (u d).coeff s = if s = (coordH (emb d), 0) then 1 else 0 := by
    intro d s
    rw [hu]
    exact if_congr (Iff.of_eq (congrArg (fun l => s = (l, 0)) (hemb d).symm)) rfl rfl
  have hmain := twistedConePoint_coeff_eq_substitution W Z hW
    (masterCenterNormalWeightFamily X I r hr codimension g) _ hV A hA bulkWeight
    (fun b => (ofLex b).2) hposfin lat.2.1.1 hEff coordH hfac.1 hfib hcoord0
    emb
    (fun l => (hexfin l).subset fun d hd => (hemb d).symm.trans hd) φZ degree hunit e'
    (fun d => lat.1.2.2.2 (masterEffectiveOrdinaryCoordinate X I r hr codimension g d).val)
    hdegev hrepr F hF hpt α ?_ hα0 u
    (fun d s => by convert hu' d s) s hs p a
  rotate_left
  · intro i k c s
    rw [hα]
    refine if_congr Iff.rfl (Finset.sum_congr rfl fun d _ => ?_) rfl
    refine (centerDescendantInputCoefficient_apply φZ e i k c d s.2).trans ?_
    refine congrArg (fun y : QRR.CohomologyRing Z => φZ.repr y i)
      (congrArg₂ (· - ·) (hshift d s.2 (-c) k).symm ?_)
    split_ifs <;> first | rfl | (exfalso; tauto)
  rw [masterCenterTwistedBigJ_eq X I r hr codimension g φ degree hφ hW]
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) hmain
  exact (hshift d s.2 (-a) p).symm

end HodgeAtoms
