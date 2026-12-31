module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child3
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.complement_homeomorphism.off_center_homeomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.hc_projective_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import Hironaka.Scheme.BlowUp.Glue.Trivial
import Hironaka.Scheme.Resolution.Basic
import Hironaka.Scheme.FiniteType
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.JacobsonSpace
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalTails.DualizingSheafDegree
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Fundamental-class comparison for the blow-up map with complex coefficients:
for the given homological orientation `oB` of the blow-up complex points, there
is a real chart structure, Hausdorff and compactness instances, and a homological
orientation of the base complex points such that pushforward along the blow-up
map sends the complex fundamental class of the blow-up to that of the base. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child6.fundamental_comparison"]
theorem candidatePullbackFundamentalComparison
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [ConnectedSpace X] [AlgebraicGeometry.SmoothOfRelativeDimension n fX]
    [IsGrothendieckProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n) (hI : I ≠ ⊥)
    [hT2B : T2Space (ComplexPoint (Over.mk (I.blowUpπ ≫ fX)))]
    [hCompactB : CompactSpace (ComplexPoint (Over.mk (I.blowUpπ ≫ fX)))]
    [chartB : ChartedSpace (Fin (2 * (n - 1 + 1)) → ℝ)
      (ComplexPoint (Over.mk (I.blowUpπ ≫ fX)))]
    (oB : TauCeti.HomologicalOrientation (ComplexPoint (Over.mk (I.blowUpπ ≫ fX)))
      (Fin (2 * (n - 1 + 1)) → ℝ) (2 * (n - 1 + 1))) :
    ∃ (chartX : ChartedSpace (Fin (2 * (n - 1 + 1)) → ℝ) (ComplexPoint (Over.mk fX))),
    ∃ (hT2X : T2Space (ComplexPoint (Over.mk fX))),
    ∃ (hCompactX : CompactSpace (ComplexPoint (Over.mk fX))),
    ∃ (oX : @TauCeti.HomologicalOrientation (ComplexPoint (Over.mk fX))
        (Fin (2 * (n - 1 + 1)) → ℝ)
        inferInstance hT2X inferInstance inferInstance inferInstance chartX
        (2 * (n - 1 + 1))),
      (((singularHomologyFunctor (ModuleCat ℂ) (2 * (n - 1 + 1))).obj
          (𝟙_ (ModuleCat ℂ))).map
        (TopCat.ofHom (Point.continuousMap
          (Over.homMk I.blowUpπ rfl :
            Over.mk (I.blowUpπ ≫ fX) ⟶ Over.mk fX)))).hom
          (oB.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℂ) =
        oX.fundamentalClassOver (Module.finrank_fin_fun ℝ) ℂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  set f : C(ComplexPoint (Over.mk (I.blowUpπ ≫ fX)), ComplexPoint (Over.mk fX)) :=
    Point.continuousMap
      (Over.homMk I.blowUpπ rfl :
        Over.mk (I.blowUpπ ≫ fX) ⟶ Over.mk fX) with hf
  -- HodgeConjecture projectivity of `fX`, from Grothendieck projectivity over `Spec ℂ`.
  let hSpecAlg : AlgebraicGeometry.AlgScheme ℂ :=
    AlgebraicGeometry.AlgScheme.ofHom (𝟙 (Spec (CommRingCat.of ℂ))) inferInstance inferInstance
  haveI : IsProjective hSpecAlg.hom :=
    complexSpecIdentity_isProjective
  haveI hProjX : IsProjective fX :=
    hironakaGrothendieckProjectiveToHC hSpecAlg fX
  haveI : IsProjective (Over.mk fX).hom := hProjX
  haveI hT2X : T2Space (ComplexPoint (Over.mk fX)) :=
    AlgebraicGeometry.IsProjective.complexPoint_t2Space
  haveI hCompactX : CompactSpace (ComplexPoint (Over.mk fX)) :=
    AlgebraicGeometry.IsProjective.complexPoint_compactSpace
  haveI hConnX : ConnectedSpace (ComplexPoint (Over.mk fX)) := by
    have hNoeth : AlgebraicGeometry.IsNoetherian X :=
      AlgebraicGeometry.isNoetherian_of_isProjective (Over.mk fX)
    have hQS : QuasiSeparatedSpace X :=
      @AlgebraicGeometry.IsLocallyNoetherian.quasiSeparatedSpace X
        hNoeth.toIsLocallyNoetherian
    have := hQS
    haveI : AlgebraicGeometry.IsIntegral (Over.mk fX).left :=
      inferInstanceAs (AlgebraicGeometry.IsIntegral X)
    haveI : AlgebraicGeometry.Smooth (Over.mk fX).hom :=
      AlgebraicGeometry.SmoothOfRelativeDimension.smooth (k + 2) fX
    haveI : QuasiSeparatedSpace (Over.mk fX).left := hQS
    exact AlgebraicGeometry.ComplexPoint.connectedSpace (Over.mk fX)
  haveI : AlgebraicGeometry.SmoothOfRelativeDimension (k + 2) (Over.mk fX).hom :=
    inferInstanceAs (AlgebraicGeometry.SmoothOfRelativeDimension (k + 2) fX)
  obtain ⟨chartX, oX0, -⟩ :=
    complexChartTauOrientation (k + 2) (ComplexPoint (Over.mk fX))
  letI := chartX
  -- A complex point of `X` outside the centre.
  have hsupp_ne : (I.support : Set X) ≠ Set.univ :=
    Stacks.AlgebraicGeometry.IdealSheafData.support_ne_univ_of_ne_bot I hI
  have hcompl_nonempty : ((I.support : Set X)ᶜ).Nonempty :=
    Set.nonempty_compl.mpr hsupp_ne
  haveI : JacobsonSpace X := AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace fX
  obtain ⟨x0, hx0_compl, hx0_closed⟩ := nonempty_inter_closedPoints hcompl_nonempty
    I.support.isClosed.isOpen_compl.isLocallyClosed
  let p := (AlgebraicGeometry.pointEquivClosedPoint fX).symm ⟨x0, hx0_closed⟩
  let y : ComplexPoint (Over.mk fX) := Over.homMk p.1 p.2
  have hy_und : y.underlying = x0 := by
    change p.1 (IsLocalRing.closedPoint ℂ) = x0
    have hp := AlgebraicGeometry.pointEquivClosedPoint_apply_coe fX p
    simpa [p] using hp.symm
  have hy_not : y.underlying ∉ (I.support : Set X) := by
    rw [hy_und]; exact hx0_compl
  let U : X.Opens := I.support.compl
  have hyU : y ∈ AlgebraicGeometry.Point.overOpen U := hy_not
  let iOver : Over.mk (I.subschemeι ≫ fX) ⟶ Over.mk fX :=
    Over.homMk I.subschemeι rfl
  have hmem_support_of_range : ∀ z : ComplexPoint (Over.mk fX),
      z ∈ Set.range (AlgebraicGeometry.Point.map iOver) →
        z.underlying ∈ (I.support : Set X) := by
    rintro z ⟨w, rfl⟩
    rw [AlgebraicGeometry.Point.underlying_map]
    change I.subschemeι w.underlying ∈ (I.support : Set X)
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
    exact ⟨w.underlying, rfl⟩
  have hy_zc : y ∉ Set.range (AlgebraicGeometry.Point.map iOver) :=
    fun hy => hy_not (hmem_support_of_range y hy)
  -- The blow-up is a homeomorphism off the centre on complex points.
  obtain ⟨e, he⟩ := relative_pair_cohomology_complement_homeomorphism_off_center
    (Over.homMk I.blowUpπ rfl :
      Over.mk (I.blowUpπ ≫ fX) ⟶ Over.mk fX) I
    (AlgebraicGeometry.Scheme.IdealSheafData.blowUp.isBlowUp I)
  let xB : ComplexPoint (Over.mk (I.blowUpπ ≫ fX)) :=
    ((e.symm ⟨y, hy_zc⟩ : _) : ComplexPoint (Over.mk (I.blowUpπ ≫ fX)))
  have hfxB : f xB = y := by
    have h := he (e.symm ⟨y, hy_zc⟩)
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm
  have hfib : f ⁻¹' {y} = {xB} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hz
      have hzy : AlgebraicGeometry.Point.map
          (Over.homMk I.blowUpπ rfl :
            Over.mk (I.blowUpπ ≫ fX) ⟶ Over.mk fX) z = y := hz
      have hz_dc : z ∉ (AlgebraicGeometry.Point.map
          (Over.homMk I.blowUpπ rfl :
            Over.mk (I.blowUpπ ≫ fX) ⟶ Over.mk fX)) ⁻¹'
          Set.range (AlgebraicGeometry.Point.map iOver) := by
        intro hz_d
        have hmem := hmem_support_of_range _ hz_d
        rw [hzy] at hmem
        exact hy_not hmem
      have hsub : e ⟨z, hz_dc⟩ = e (e.symm ⟨y, hy_zc⟩) := by
        apply Subtype.ext
        rw [he ⟨z, hz_dc⟩, Homeomorph.apply_symm_apply]
        exact hzy
      have hz_sub := e.injective hsub
      exact congrArg Subtype.val hz_sub
    · intro hz
      rw [hz]; exact hfxB
  -- The blow-up is a local homeomorphism at `xB`, via the open restriction iso.
  let V : (Over.mk (I.blowUpπ ≫ fX)).left.Opens :=
    (TopologicalSpace.Opens.map I.blowUpπ.base).obj U
  have hπ_iso : IsIso (AlgebraicGeometry.morphismRestrict I.blowUpπ U) :=
    AlgebraicGeometry.Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
  let ψ : ComplexPoint.openScheme (Over.mk (I.blowUpπ ≫ fX)) V ≅
      ComplexPoint.openScheme (Over.mk fX) U :=
    Over.isoMk (asIso (AlgebraicGeometry.morphismRestrict I.blowUpπ U)) (by
      change AlgebraicGeometry.morphismRestrict I.blowUpπ U ≫ (U.ι ≫ fX) =
        V.ι ≫ (I.blowUpπ ≫ fX)
      rw [← Category.assoc, AlgebraicGeometry.morphismRestrict_ι, Category.assoc])
  have hsq : ψ.hom ≫ ComplexPoint.openInclusion (Over.mk fX) U =
      ComplexPoint.openInclusion (Over.mk (I.blowUpπ ≫ fX)) V ≫
        (Over.homMk I.blowUpπ rfl :
          Over.mk (I.blowUpπ ≫ fX) ⟶ Over.mk fX) := by
    apply Over.OverMorphism.ext
    exact AlgebraicGeometry.morphismRestrict_ι I.blowUpπ U
  have hs_open : IsOpen (AlgebraicGeometry.Point.overOpen V) :=
    AlgebraicGeometry.Point.isOpen_overOpen (X := Over.mk (I.blowUpπ ≫ fX)) V
  have hloc : IsLocalHomeomorphOn f (AlgebraicGeometry.Point.overOpen V) := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro z hz
    refine ⟨AlgebraicGeometry.Point.overOpen V, hs_open.mem_nhds hz, ?_⟩
    have hcomp : (AlgebraicGeometry.Point.overOpen V).domRestrict f =
        (AlgebraicGeometry.Point.map (ComplexPoint.openInclusion (Over.mk fX) U)) ∘
          (AlgebraicGeometry.Point.isoMapHomeomorph ψ) ∘
          (ComplexPoint.openHomeomorph (Over.mk (I.blowUpπ ≫ fX)) V).symm := by
      funext w
      change AlgebraicGeometry.Point.map
          (Over.homMk I.blowUpπ rfl :
            Over.mk (I.blowUpπ ≫ fX) ⟶ Over.mk fX) w.1 =
        AlgebraicGeometry.Point.map (ComplexPoint.openInclusion (Over.mk fX) U)
          (AlgebraicGeometry.Point.map ψ.hom
            ((ComplexPoint.openHomeomorph (Over.mk (I.blowUpπ ≫ fX)) V).symm w))
      rw [← AlgebraicGeometry.Point.map_comp_apply, hsq,
        AlgebraicGeometry.Point.map_comp_apply]
      congr 1
      exact (congrArg Subtype.val
        ((ComplexPoint.openHomeomorph (Over.mk (I.blowUpπ ≫ fX)) V).apply_symm_apply
          w)).symm
    rw [hcomp]
    exact (ComplexPoint.isOpenEmbedding_map_open (Over.mk fX) U).comp
      ((AlgebraicGeometry.Point.isoMapHomeomorph ψ).isOpenEmbedding.comp
        (ComplexPoint.openHomeomorph (Over.mk (I.blowUpπ ≫ fX)) V).symm.isOpenEmbedding)
  have hxB_V : xB ∈ AlgebraicGeometry.Point.overOpen V := by
    have hmapxB : AlgebraicGeometry.Point.map
        (Over.homMk I.blowUpπ rfl :
          Over.mk (I.blowUpπ ≫ fX) ⟶ Over.mk fX) xB = y := hfxB
    have hunder : (Over.homMk I.blowUpπ rfl :
        Over.mk (I.blowUpπ ≫ fX) ⟶ Over.mk fX).left xB.underlying = y.underlying := by
      rw [← AlgebraicGeometry.Point.underlying_map, hmapxB]
    have hmem : (Over.homMk I.blowUpπ rfl :
        Over.mk (I.blowUpπ ≫ fX) ⟶ Over.mk fX).left xB.underlying ∈ U :=
      hunder.symm ▸ hyU
    exact (AlgebraicGeometry.Point.mem_overOpen_map_iff
      (Over.homMk I.blowUpπ rfl :
        Over.mk (I.blowUpπ ≫ fX) ⟶ Over.mk fX) xB U).mp hmem
  have hfib' : f ⁻¹' {f xB} = {xB} := by rw [hfxB]; exact hfib
  have hproper : IsProperMap f := f.continuous.isProperMap
  have hdeg : oB.degree oX0 (Module.finrank_fin_fun ℝ) f = 1 ∨
      oB.degree oX0 (Module.finrank_fin_fun ℝ) f = -1 :=
    oB.degree_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn oX0
      (Module.finrank_fin_fun ℝ) (Module.finrank_fin_fun ℝ) hproper hfib' hloc hxB_V
  have hpush := oB.map_fundamentalClassOver_eq_degree_smul oX0
    (Module.finrank_fin_fun ℝ) (Module.finrank_fin_fun ℝ) ℂ f
  rcases hdeg with h1 | hm1
  · refine ⟨chartX, hT2X, hCompactX, oX0, ?_⟩
    rw [hpush, h1, one_zsmul]
  · refine ⟨chartX, hT2X, hCompactX, -oX0, ?_⟩
    rw [hpush, hm1, neg_one_zsmul]
    exact (oX0.fundamentalClassOver_neg (Module.finrank_fin_fun ℝ) ℂ).symm

end HodgeAtoms
