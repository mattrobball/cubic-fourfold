module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import HodgeConjecture.Mathlib.AlgebraicTopology.StdSimplex
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.center_dimensions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_identification.normal_rank
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.local_generators_restrict_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_analytic_point_homeomorph.projective_space_complex_points_homeomorph
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj.masterExceptionalProj_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.local_products.analytic_charts.free_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.local_products.analytic_charts.product_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.local_products.analytic_charts.open_restrict
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.GDelta.MetrizableSpace
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The analytic exceptional divisor is locally a product with the standard complex projective
space fiber. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.local_products.analytic_charts"]
theorem exceptional_power_basis_hyperplane_comparison_analytic_charts
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX]
    [IsProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (hcodim : topologicalKrullDim X = topologicalKrullDim I.subscheme + r)
    (hT2D : T2Space (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (hSCD : SecondCountableTopology (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))) :
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YD : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
    let πOver : YD ⟶ YZ := masterExceptionalProj YX I
    let TZ := TopCat.of (ComplexPoint YZ)
    let TD := TopCat.of (ComplexPoint YD)
    let πTop := TopCat.ofHom (Point.continuousMap πOver)
    let F : TopCat := TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))
    ∃ (m : ℕ) (U : Fin m → Set TZ),
      (∀ i, IsOpen (U i)) ∧
      (⋃ i, U i) = Set.univ ∧
      ∀ i, ∃ e : TopCat.of (πTop.hom ⁻¹' U i) ≅ TopCat.of (U i × F),
        ∀ x, ((e.hom x).1 : TZ) = πTop.hom x.val := by
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩
  intro YX YZ YD πOver TZ TD πTop F
  haveI : Smooth fX := SmoothOfRelativeDimension.smooth n fX
  haveI : Smooth (I.subschemeι ≫ fX) := SmoothOfRelativeDimension.smooth (n - (d + 1)) _
  have hproj : IsProjective (I.subschemeι ≫ fX) := by
    obtain ⟨P⟩ := (inferInstance : AlgebraicGeometry.IsProjective fX).nonempty_presentation
    haveI : IsClosedImmersion P.immersion := P.isClosedImmersion
    exact ⟨⟨P.ambientDimension, I.subschemeι ≫ P.immersion, by
      rw [Category.assoc, P.immersion_toBase]⟩⟩
  haveI := hproj
  haveI : IsProjective YZ.hom := hproj
  haveI : CompactSpace (ComplexPoint YZ) :=
    AlgebraicGeometry.IsProjective.complexPoint_compactSpace
  obtain ⟨hXpure, hZpure, hcodim'⟩ :=
    HodgeAtoms.smooth_center_pure_dimensions_and_codimension fX n (d + 1) I hrn
  obtain ⟨hCfin, qC, hqC, hqCrank, -, -, -, -, -⟩ := HodgeAtoms.normal_rank X I.subscheme
    I.subschemeι (n - (d + 1)) (d + 1) fX (I.subschemeι ≫ fX) rfl hr hXpure hZpure
  obtain ⟨hC, eD, heD⟩ := HodgeAtoms.exceptional_divisor_bundle I fX (I.subschemeι ≫ fX) rfl
    (d + 1) hr hcodim'
  have hπleft : πOver.left = eD.hom ≫ @Scheme.Modules.projectiveBundleπ I.subscheme
      (Scheme.Hom.conormal I.subschemeι).obj hC := by
    show (masterExceptionalProj YX I).left = _
    rw [masterExceptionalProj_left, ← heD]
  have hπw : πOver.left ≫ (I.subschemeι ≫ fX) =
      I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX :=
    Over.w πOver
  have key : ∀ z : I.subscheme, ∃ (U : I.subscheme.Opens)
      (e : (Scheme.Modules.restrictFunctor U.ι).obj
        (Scheme.Hom.conormal I.subschemeι).obj ≅ SheafOfModules.free (Fin (d + 1))), z ∈ U := by
    intro z
    obtain ⟨U, hzU, ⟨e⟩⟩ := @HodgeAtoms.localGeneratorsData_restrict_free I.subscheme
      (Scheme.Hom.conormal I.subschemeι).obj (Fin (d + 1)) qC hqC hqCrank z
    exact ⟨U, e, hzU⟩
  choose U φ hUmem using key
  obtain ⟨t, ht⟩ := IsCompact.elim_finite_subcover
    (U := fun z : I.subscheme => Point.overOpen (X := YZ) (U z))
    isCompact_univ (fun z => Point.isOpen_overOpen (X := YZ) (U z)) (by
      intro x _
      exact Set.mem_iUnion_of_mem x.underlying (hUmem x.underlying))
  have perU : ∀ z : I.subscheme, ∃ e : TopCat.of (πTop.hom ⁻¹' Point.overOpen (X := YZ) (U z)) ≅
      TopCat.of (Point.overOpen (X := YZ) (U z) × F),
      ∀ x, ((e.hom x).1 : TZ) = πTop.hom x.val := by
    intro z
    obtain ⟨pr₁, hpr₁⟩ := @HodgeAtoms.exceptionalAnalyticCharts_freeProduct I.subscheme
      (I.subschemeι ≫ fX) (Scheme.Hom.conormal I.subschemeι).obj hC d (U z) (φ z)
    have h4 : IsPullback (πOver.left ∣_ U z) ((πOver.left ⁻¹ᵁ U z).ι ≫ eD.hom) (U z).ι
        (@Scheme.Modules.projectiveBundleπ I.subscheme
          (Scheme.Hom.conormal I.subschemeι).obj hC) :=
      (isPullback_morphismRestrict πOver.left (U z)).of_iso (Iso.refl _) (Iso.refl _) eD
        (Iso.refl _) (by simp) (by simp) (by simp) (by simpa using hπleft)
    let eU := h4.isoPullback ≪≫ pullbackSymmetry (U z).ι
      (@Scheme.Modules.projectiveBundleπ I.subscheme (Scheme.Hom.conormal I.subschemeι).obj hC)
    have heU : eU.hom ≫ pullback.snd (@Scheme.Modules.projectiveBundleπ I.subscheme
          (Scheme.Hom.conormal I.subschemeι).obj hC) (U z).ι = πOver.left ∣_ U z := by
      simp only [eU, Iso.trans_hom, Category.assoc, Limits.pullbackSymmetry_hom_comp_snd,
        h4.isoPullback_hom_fst]
    have hQ : IsPullback (eU.hom ≫ pr₁) (πOver.left ∣_ U z)
        (ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ)))
        ((U z).ι ≫ (I.subschemeι ≫ fX)) :=
      hpr₁.of_iso eU.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [Category.assoc])
        (by
          simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
          rw [← heU, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
        (by simp) (by simp)
    have hp : (eU.hom ≫ pr₁) ≫ ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ)) =
        (πOver.left ⁻¹ᵁ U z).ι ≫ (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) := by
      calc (eU.hom ≫ pr₁) ≫ ProjectiveSpace.toBase (Fin (d + 1)) (Spec (CommRingCat.of ℂ))
          = ((πOver.left ∣_ U z) ≫ (U z).ι) ≫ (I.subschemeι ≫ fX) := by
            rw [Category.assoc, hpr₁.w, ← Category.assoc, heU, ← Category.assoc]
        _ = (πOver.left ⁻¹ᵁ U z).ι ≫ (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) := by
            rw [(isPullback_morphismRestrict πOver.left (U z)).w, Category.assoc, hπw]
    obtain ⟨eProd, -, heProd2⟩ := HodgeAtoms.exceptionalAnalyticCharts_productPoints hQ hp
    obtain ⟨eOpen, heOpen⟩ := HodgeAtoms.exceptionalAnalyticCharts_openRestrict
      πOver.left hπw (U z)
    let eUopen := ComplexPoint.openHomeomorph YZ (U z)
    obtain ⟨eℙ⟩ := HodgeAtoms.projectiveSpaceComplexPointsHomeomorph d
    have hπovEq : (Over.homMk πOver.left hπw :
        Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) ⟶
          Over.mk (I.subschemeι ≫ fX)) = πOver :=
      Over.OverMorphism.ext rfl
    let s1 : {x : ComplexPoint YD // x ∈ πTop.hom ⁻¹' Point.overOpen (X := YZ) (U z)} ≃ₜ
        {x : ComplexPoint (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)) //
          Point.map (Over.homMk πOver.left hπw :
            Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) ⟶
              Over.mk (I.subschemeι ≫ fX)) x ∈
            Point.overOpen (X := Over.mk (I.subschemeι ≫ fX)) (U z)} :=
      { toEquiv := Equiv.subtypeEquiv (Equiv.refl _) (fun x => by
          simp only [Set.mem_preimage, hπovEq]
          exact Iff.rfl)
        continuous_toFun := Continuous.subtype_mk continuous_subtypeVal _
        continuous_invFun := Continuous.subtype_mk continuous_subtypeVal _ }
    set H := s1.trans (eOpen.symm.trans (eProd.trans
      ((eℙ.prodCongr eUopen).trans (Homeomorph.prodComm _ _)))) with hHdef
    refine ⟨TopCat.isoOfHomeo H, fun x => ?_⟩
    show ((H x).1 : TZ) = πTop.hom x.val
    have step1 : ((H x).1 : TZ) =
        Point.map (ComplexPoint.openInclusion YZ (U z)) ((eProd (eOpen.symm (s1 x))).2) := by
      simp only [hHdef, Homeomorph.trans_apply]
      exact ComplexPoint.openEquiv_coe YZ (U z) _
    rw [step1, heProd2, ← Point.map_comp_apply]
    have hFG : (Over.homMk (πOver.left ∣_ U z) (hQ.w.symm.trans hp)) ≫
          ComplexPoint.openInclusion YZ (U z) =
        (Over.homMk ((πOver.left ∣_ U z) ≫ (U z).ι)
          (U := ComplexPoint.openScheme
            (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))
            (πOver.left ⁻¹ᵁ U z))
          (V := Over.mk (I.subschemeι ≫ fX))
          (by
            show ((πOver.left ∣_ U z) ≫ (U z).ι) ≫ (I.subschemeι ≫ fX) =
              (πOver.left ⁻¹ᵁ U z).ι ≫ (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
            rw [(isPullback_morphismRestrict πOver.left (U z)).w, Category.assoc, hπw])) :=
      Over.OverMorphism.ext rfl
    have hFGapply : Point.map ((Over.homMk (πOver.left ∣_ U z) (hQ.w.symm.trans hp)) ≫
          ComplexPoint.openInclusion YZ (U z)) (eOpen.symm (s1 x)) =
        Point.map (Over.homMk ((πOver.left ∣_ U z) ≫ (U z).ι)
          (U := ComplexPoint.openScheme
            (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))
            (πOver.left ⁻¹ᵁ U z))
          (V := Over.mk (I.subschemeι ≫ fX))
          (by
            show ((πOver.left ∣_ U z) ≫ (U z).ι) ≫ (I.subschemeι ≫ fX) =
              (πOver.left ⁻¹ᵁ U z).ι ≫ (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
            rw [(isPullback_morphismRestrict πOver.left (U z)).w, Category.assoc, hπw]))
          (eOpen.symm (s1 x)) :=
      congrArg (fun F => Point.map F (eOpen.symm (s1 x))) hFG
    show Point.map ((Over.homMk (πOver.left ∣_ U z) (hQ.w.symm.trans hp)) ≫
        ComplexPoint.openInclusion YZ (U z)) (eOpen.symm (s1 x)) = πTop.hom x.val
    rw [hFGapply, ← heOpen (eOpen.symm (s1 x)), Homeomorph.apply_symm_apply]
    show Point.map (Over.homMk πOver.left hπw :
        Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) ⟶
          Over.mk (I.subschemeι ≫ fX)) x.val = πTop.hom x.val
    have hmapπ : Point.map πOver x.val = πTop.hom x.val := rfl
    rw [← hmapπ]
    exact congrArg (fun F => Point.map F x.val) hπovEq
  refine ⟨t.card, fun i => Point.overOpen (X := YZ) (U (t.equivFin.symm i).1),
    fun i => Point.isOpen_overOpen _, ?_, fun i => perU (t.equivFin.symm i).1⟩
  apply Set.eq_univ_of_forall
  intro x
  have hx := ht (Set.mem_univ x)
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion_of_mem (t.equivFin ⟨z, hz⟩) (by
    rw [Equiv.symm_apply_apply]
    exact hxz)

end HodgeAtoms
