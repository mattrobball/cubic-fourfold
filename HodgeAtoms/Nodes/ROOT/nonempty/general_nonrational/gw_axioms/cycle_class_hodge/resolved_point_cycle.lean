module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cycle.FundamentalClass
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.projective_resolution_of_integral_variety
import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_closed_immersion_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
import TauCeti.Algebra.Homology.Bifunctor.Basic
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.Topology.Sheaves.Flasque.Basic
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension

/-! # The cycle class of a subvariety is the push-forward of the class of a resolution -/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open Classical in
/-- The homological cycle class of the subvariety with generic point `x`, of dimension `k`, is the
push-forward of the rational fundamental class of a smooth projective resolution. -/
theorem projectiveCycleClass_single_eq_resolved_pushforward
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))] (k : ℕ) (x : X.left)
    (hxdim : x ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension X.left (k : ℤ)) :
    ∃ (Y : Over (Spec (CommRingCat.of ℂ)))
      (_ : AlgebraicGeometry.IsIntegral Y.left) (_ : SmoothOfRelativeDimension k Y.hom)
      (_ : IsProjective Y.hom) (f : Y ⟶ X),
      let sourceSpace : TopCat.{0} := TopCat.of (ComplexPoint Y)
      let cZ : AlgebraicTopology.Singular.Homology ℤ sourceSpace (2 * k) :=
        Classical.choose (ExistsUnique.exists
          (analytic_manifold_orientation_fundamental_class k Y).2.2.2)
      let cQ : AlgebraicTopology.Singular.Homology ℚ sourceSpace (2 * k) :=
        (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 sourceSpace (2 * k) cZ
      (projectiveCycleClass X (k : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        ⟨Function.locallyFinsuppWithin.single x 1,
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hxdim⟩) :
          AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint X)) (2 * k)) =
        AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
          (TopCat.ofHom (Point.continuousMap f)) cQ := by
  let : AlgebraicGeometry.IsNoetherian X.left := @isNoetherian_of_isProjective X inferInstance
  have hheight : Order.height x = (k : ℕ∞) := by
    obtain ⟨r, hr, hcast⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp hxdim
    have : r = k := by exact_mod_cast hcast
    rw [hr, this]
  let Z : Over (Spec (CommRingCat.of ℂ)) := Over.mk (cycleComponentι X.left x ≫ X.hom)
  let i : Z ⟶ X := Over.homMk (cycleComponentι X.left x) rfl
  let : AlgebraicGeometry.IsIntegral Z.left := inferInstanceAs (AlgebraicGeometry.IsIntegral (cycleComponent X.left x))
  let : IsProjective Z.hom := projective_closedImmersion_comp (cycleComponentι X.left x) X.hom inferInstance inferInstance
  let : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion (cycleComponentι X.left x))
  have hZdim : topologicalKrullDim Z.left = (k : WithBot ℕ∞) := by
    change topologicalKrullDim (cycleComponent X.left x) = _
    rw [topologicalKrullDim_cycleComponent X.left x, hheight]
    rfl
  obtain ⟨Ytilde, r, ⟨hYInt, hYProj⟩, hYSmooth, _, _, hRProj, ⟨pIso, hpIso⟩, _⟩ :=
    projective_resolution_of_integral_variety Z.left Z.hom ⟨inferInstance, inferInstance⟩ k hZdim
  let Y : Over (Spec (CommRingCat.of ℂ)) := Over.mk (r ≫ Z.hom)
  let rOver : Y ⟶ Z := Over.homMk r rfl
  let : AlgebraicGeometry.IsIntegral Y.left := hYInt
  let : IsProjective Y.hom := hYProj
  let : SmoothOfRelativeDimension k Y.hom := hYSmooth
  let : IsProjective rOver.left := hRProj
  let : AlgebraicGeometry.IsNoetherian Y.left := @isNoetherian_of_isProjective Y hYProj
  let : IsLocallyNoetherian Y.left := inferInstance
  let : AlgebraicGeometry.IsNoetherian Z.left := @isNoetherian_of_isProjective Z inferInstance
  let : IsLocallyNoetherian Z.left := inferInstance
  have hBir : Scheme.BirationalOver rOver.left (𝟙 Z.left) := by
    refine ⟨pIso, ?_⟩
    change pIso.iso.hom ≫ pIso.target.ι ≫ 𝟙 Z.left = pIso.source.ι ≫ r
    rw [Category.comp_id]
    exact hpIso
  have hspec := Classical.choose_spec rationalEquivalenceAndProperPushforward
  have hres := (hspec X X k (𝟙 X) 1 0).2 X Z k i hZdim
  have hgZ_dim : genericPoint Z.left ∈
      TauCeti.AlgebraicGeometry.Chow.pointsOfDimension Z.left (k : ℤ) := by
    refine TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨k, ?_, rfl⟩
    have h1 : (Order.height (genericPoint Z.left) : WithBot ℕ∞) = Order.krullDim Z.left := by
      rw [Order.height_eq_krullDim_Iic]
      let eIic : Set.Iic (genericPoint Z.left) ≃o Z.left :=
        { toFun := Subtype.val
          invFun := fun z => ⟨z, Set.mem_Iic.mpr (Scheme.le_iff_specializes.mpr (genericPoint_specializes z))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact Order.krullDim_eq_of_orderIso eIic
    rw [← Scheme.topologicalKrullDim_eq_orderKrullDim, hZdim] at h1
    exact_mod_cast h1
  let αZ : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z.left (k : ℤ) :=
    ⟨Function.locallyFinsuppWithin.single (genericPoint Z.left) 1,
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hgZ_dim⟩
  have hres_eq := hres αZ rfl Y rOver hBir
  have hi_gen : i.left (genericPoint Z.left) = x := by
    have hle : i.left (genericPoint Z.left) ≤ x :=
      (cycleComponentOrderIsoIic X.left x (genericPoint Z.left)).2
    have hge : x ≤ i.left (genericPoint Z.left) := by
      let xZ : Z.left := (cycleComponentOrderIsoIic X.left x).symm ⟨x, Set.mem_Iic.mpr le_rfl⟩
      have hspecZ : genericPoint Z.left ⤳ xZ := genericPoint_specializes xZ
      have hspecX : i.left (genericPoint Z.left) ⤳ i.left xZ :=
        hspecZ.map i.left.continuous
      have hxZ : i.left xZ = x :=
        cycleComponentOrderIsoIic_symm_apply_coe X.left x ⟨x, Set.mem_Iic.mpr le_rfl⟩
      rw [hxZ] at hspecX
      exact Scheme.le_iff_specializes.mpr hspecX
    exact ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle)).eq
  have hpush_eq : TauCeti.AlgebraicGeometry.Chow.cyclesPushforward i.left αZ =
      ⟨Function.locallyFinsuppWithin.single x 1,
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hxdim⟩ := by
    apply Subtype.ext
    apply Function.locallyFinsuppWithin.ext
    intro z
    rw [TauCeti.AlgebraicGeometry.Chow.coe_cyclesPushforward]
    by_cases hz : z ∈ Set.range i.left
    · obtain ⟨w, rfl⟩ := hz
      rw [← TauCeti.AlgebraicGeometry.Chow.coe_cyclesPushforward,
        TauCeti.AlgebraicGeometry.Chow.cyclesPushforward_apply]
      simp only [αZ, Function.locallyFinsuppWithin.single_apply]
      by_cases hw : w = genericPoint Z.left
      · subst hw; simp [hi_gen]
      · have hne : i.left w ≠ x := by
          intro heq; apply hw
          exact i.left.isClosedEmbedding.injective (heq.trans hi_gen.symm)
        simp [hw, hne]
    · have hne : z ≠ x := by
        rintro rfl; exact hz ⟨genericPoint Z.left, hi_gen⟩
      have hnotmem : z ∉ (TauCeti.AlgebraicGeometry.Chow.cyclesPushforward i.left αZ :
          AlgebraicCycle X.left ℤ).support := by
        intro hmem
        exact hz ((TauCeti.AlgebraicGeometry.Chow.mem_range_cyclesPushforward_iff.mp
          ⟨αZ, rfl⟩) hmem)
      have hzero : (TauCeti.AlgebraicGeometry.Chow.cyclesPushforward i.left αZ :
          AlgebraicCycle X.left ℤ) z = 0 := by
        by_contra h; exact hnotmem h
      rw [← TauCeti.AlgebraicGeometry.Chow.coe_cyclesPushforward, hzero,
        Function.locallyFinsuppWithin.single_apply]
      simp [hne]
  rw [hpush_eq] at hres_eq
  refine ⟨Y, inferInstance, inferInstance, inferInstance, rOver ≫ i, ?_⟩
  rw [projectiveCycleClass_ofNat, hres_eq]
  simp [resolvedCycleCandidate]

end HodgeAtoms
