module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.borel_finrank_le
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_finrank_trivial
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.ordinary_finite
import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.blowup_betti
import HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_analytic_point_homeomorph.projective_space_complex_points_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.smooth_center_uniform_codimension_dimensions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_space_base_projective
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.LeftInvariantModel
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange
import Hironaka.Scheme.Smooth.BlowUpSmooth
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.line_bundle_pullback.standard_cocycle.projective_space_is_projective_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.hc_projective_composite

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj DirectSum

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- A homeomorphism of topological spaces induces equality of complex singular
cohomology finranks in every degree. -/
theorem finrank_singularCohomology_homeomorph {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) (j : ℕ) :
    Module.finrank ℂ ((TopCat.of B).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) =
      Module.finrank ℂ ((TopCat.of A).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) := by
  have hcomp1 : TopCat.ofHom e.symm.toContinuousMap ≫ TopCat.ofHom e.toContinuousMap =
      𝟙 (TopCat.of B) := by
    ext b
    simp
  have hcomp2 : TopCat.ofHom e.toContinuousMap ≫ TopCat.ofHom e.symm.toContinuousMap =
      𝟙 (TopCat.of A) := by
    ext a
    simp
  exact LinearEquiv.finrank_eq
    ⟨(TopCat.singularCohomologyMap (TopCat.ofHom e.toContinuousMap) j).hom,
      (TopCat.singularCohomologyMap (TopCat.ofHom e.symm.toContinuousMap) j).hom,
      fun x => ConcreteCategory.congr_hom
        (show (TopCat.singularCohomologyMap (TopCat.ofHom e.toContinuousMap) j) ≫
            (TopCat.singularCohomologyMap (TopCat.ofHom e.symm.toContinuousMap) j) = 𝟙 _
          by rw [← TopCat.singularCohomologyMap_comp, hcomp1,
            TopCat.singularCohomologyMap_id]) x,
      fun x => ConcreteCategory.congr_hom
        (show (TopCat.singularCohomologyMap (TopCat.ofHom e.symm.toContinuousMap) j) ≫
            (TopCat.singularCohomologyMap (TopCat.ofHom e.toContinuousMap) j) = 𝟙 _
          by rw [← TopCat.singularCohomologyMap_comp, hcomp2,
            TopCat.singularCohomologyMap_id]) x⟩

/-- The complex singular cohomology finranks of the master blowup centre
`Z × {0}` (as a subscheme of `X × ℙ¹`) agree with those of `Z`. -/
theorem finrank_singularCohomology_masterCentre (X : Over S)
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (j : ℕ) :
    Module.finrank ℂ ((TopCat.of (ComplexPoint
        (Over.mk ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom)))).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) =
      Module.finrank ℂ ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) := by
  have hs_slice : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left ≫
        (X ⊗ Pline).hom = X.hom := by
    have hs0 : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left ≫
        (fst X Pline).left = 𝟙 X.left := by
      have h := congrArg Over.Hom.left (lift_fst (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)))
      simpa [Over.comp_left] using h
    rw [← (fst X Pline).w, ← Category.assoc, hs0, Category.id_comp]
  have hcomm : (C[X,I]).subschemeι ≫ (X ⊗ Pline).hom =
      g.centerIso.hom ≫ (I.subschemeι ≫ X.hom) := by
    calc (C[X,I]).subschemeι ≫ (X ⊗ Pline).hom
        = (g.centerIso.hom ≫ I.subschemeι ≫
            (CartesianMonoidalCategory.lift (𝟙 X)
              (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left) ≫
            (X ⊗ Pline).hom := by rw [← g.centerIso_over]
      _ = g.centerIso.hom ≫ (I.subschemeι ≫ X.hom) := by
          simp only [Category.assoc, hs_slice]
  have hcommInv : g.centerIso.inv ≫ ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom) =
      I.subschemeι ≫ X.hom := by
    rw [hcomm, ← Category.assoc, CategoryTheory.Iso.inv_hom_id, Category.id_comp]
  let eOver : Over.mk ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom) ⟶ Z[X,I] :=
    Over.homMk g.centerIso.hom hcomm.symm
  let eOverInv : Z[X,I] ⟶ Over.mk ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom) :=
    Over.homMk g.centerIso.inv hcommInv
  have hcomp1 : eOver ≫ eOverInv =
      𝟙 (Over.mk ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom)) := by
    apply Over.OverMorphism.ext
    simp [eOver, eOverInv, Over.comp_left]
  have hcomp2 : eOverInv ≫ eOver = 𝟙 Z[X,I] := by
    apply Over.OverMorphism.ext
    simp [eOver, eOverInv, Over.comp_left]
  let eHomeo : ComplexPoint (Over.mk ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom)) ≃ₜ
      ComplexPoint Z[X,I] :=
    { toFun := Point.map eOver
      invFun := Point.map eOverInv
      left_inv := fun z => by
        rw [← Point.map_comp_apply, hcomp1]
        simp
      right_inv := fun z => by
        rw [← Point.map_comp_apply, hcomp2]
        simp
      continuous_toFun := (Point.continuousMap eOver).continuous_toFun
      continuous_invFun := (Point.continuousMap eOverInv).continuous_toFun }
  exact finrank_singularCohomology_homeomorph eHomeo.symm j

/-- The complex singular cohomology finranks of `X × ℙ¹` in degree `j` are
those of `X` in degree `j` plus, when `2 ≤ j`, those of `X` in degree `j - 2`. -/
theorem finrank_singularCohomology_tensor_projectiveLine (X : Over S)
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (j : ℕ) :
    Module.finrank ℂ ((TopCat.of (ComplexPoint (X ⊗ Pline))).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) =
      Module.finrank ℂ ((TopCat.of (ComplexPoint X)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) +
        (if 2 ≤ j then Module.finrank ℂ ((TopCat.of (ComplexPoint X)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j - 2)) else 0) := by
  have eProd : ComplexPoint (X ⊗ Pline) ≃ₜ ComplexPoint X × ComplexPoint Pline :=
    analyticProductCompatibility X Pline
  have eP1 : ComplexPoint Pline ≃ₜ TauCeti.ComplexProjectiveSpace 1 :=
    (projectiveSpaceComplexPointsHomeomorph 1).some
  have eAll : ComplexPoint (X ⊗ Pline) ≃ₜ
      TauCeti.ComplexProjectiveSpace 1 × ComplexPoint X :=
    (eProd.trans (Homeomorph.prodCongr (Homeomorph.refl _) eP1)).trans
      (Homeomorph.prodComm _ _)
  have hfinX : ∀ t, Module.Finite ℂ ((TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) t) :=
    fun t => moduleFinite_singularCohomology_complexPoint X t
  obtain ⟨eK, -⟩ := finiteProjectiveCohomologyKunneth 1 j (ComplexPoint X)
  by_cases hj : 2 ≤ j
  · let eJ : {j' : ℕ // j' ≤ 1 ∧ 2 * j' ≤ j} ≃ Fin 2 :=
      { toFun j' := ⟨j'.1, by have h1 := j'.2.1; omega⟩
        invFun i := ⟨i.1, by have hi := i.2; constructor <;> omega⟩
        left_inv j' := Subtype.ext rfl
        right_inv i := Fin.ext rfl }
    haveI : Fintype {j' : ℕ // j' ≤ 1 ∧ 2 * j' ≤ j} := Fintype.ofEquiv _ eJ.symm
    have hfinrankK : Module.finrank ℂ
          ((TopCat.of (TauCeti.ComplexProjectiveSpace 1 × ComplexPoint X)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) =
        ∑ j' : {j' : ℕ // j' ≤ 1 ∧ 2 * j' ≤ j},
          Module.finrank ℂ ((TopCat.of (ComplexPoint X)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j - 2 * j'.1)) := by
      haveI : ∀ j' : {j' : ℕ // j' ≤ 1 ∧ 2 * j' ≤ j}, Module.Finite ℂ
          (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) (j - 2 * j'.1)).obj
            (Opposite.op (TopCat.of (ComplexPoint X))))) := fun j' => hfinX _
      have h := eK.finrank_eq
      rw [Module.finrank_directSum] at h
      exact h.symm
    rw [finrank_singularCohomology_homeomorph eAll.symm j, if_pos hj]
    exact hfinrankK.trans (by
      rw [Fintype.sum_equiv eJ
        (fun j' : {j' : ℕ // j' ≤ 1 ∧ 2 * j' ≤ j} =>
          Module.finrank ℂ ((TopCat.of (ComplexPoint X)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j - 2 * j'.1)))
        (fun i : Fin 2 =>
          Module.finrank ℂ ((TopCat.of (ComplexPoint X)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j - 2 * i.1))) (fun j' => rfl)]
      simp [Fin.sum_univ_two])
  · let eJ : {j' : ℕ // j' ≤ 1 ∧ 2 * j' ≤ j} ≃ Fin 1 :=
      { toFun j' := ⟨j'.1, by have h2 := j'.2.2; omega⟩
        invFun i := ⟨0, by omega, by omega⟩
        left_inv j' := by
          apply Subtype.ext
          show (0 : ℕ) = j'.1
          have h2 := j'.2.2
          omega
        right_inv i := by
          apply Fin.ext
          show (0 : ℕ) = i.1
          have hi := i.2
          omega }
    haveI : Fintype {j' : ℕ // j' ≤ 1 ∧ 2 * j' ≤ j} := Fintype.ofEquiv _ eJ.symm
    have hfinrankK : Module.finrank ℂ
          ((TopCat.of (TauCeti.ComplexProjectiveSpace 1 × ComplexPoint X)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) =
        ∑ j' : {j' : ℕ // j' ≤ 1 ∧ 2 * j' ≤ j},
          Module.finrank ℂ ((TopCat.of (ComplexPoint X)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j - 2 * j'.1)) := by
      haveI : ∀ j' : {j' : ℕ // j' ≤ 1 ∧ 2 * j' ≤ j}, Module.Finite ℂ
          (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) (j - 2 * j'.1)).obj
            (Opposite.op (TopCat.of (ComplexPoint X))))) := fun j' => hfinX _
      have h := eK.finrank_eq
      rw [Module.finrank_directSum] at h
      exact h.symm
    rw [finrank_singularCohomology_homeomorph eAll.symm j, if_neg hj]
    exact hfinrankK.trans (by
      rw [Fintype.sum_equiv eJ
        (fun j' : {j' : ℕ // j' ≤ 1 ∧ 2 * j' ≤ j} =>
          Module.finrank ℂ ((TopCat.of (ComplexPoint X)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j - 2 * j'.1)))
        (fun i : Fin 1 =>
          Module.finrank ℂ ((TopCat.of (ComplexPoint X)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j - 2 * i.1))) (fun j' => rfl)]
      simp [Fin.sum_univ_one])

/-- The lift of a cone over the terminal cospan `X.left → ⊤ ← ℙ¹` to
`X × ℙ¹`, used to identify `X × ℙ¹` with projective space over `X`. -/
def tensorProjectiveLineConeLift {X : Over S}
    (s : PullbackCone (terminal.from X.left)
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))) :
    s.pt ⟶ (X ⊗ Pline).left :=
  pullback.lift s.fst (pullback.lift (s.fst ≫ X.hom) s.snd (terminal.hom_ext _ _))
    (by
      show s.fst ≫ X.hom =
        pullback.lift (s.fst ≫ X.hom) s.snd (terminal.hom_ext _ _) ≫
          pullback.fst (terminal.from S)
            (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))
      rw [pullback.lift_fst])

theorem tensorProjectiveLineConeLift_fst {X : Over S}
    (s : PullbackCone (terminal.from X.left)
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))) :
    tensorProjectiveLineConeLift s ≫ pullback.fst X.hom (Pline).hom = s.fst :=
  pullback.lift_fst _ _ _

theorem tensorProjectiveLineConeLift_snd {X : Over S}
    (s : PullbackCone (terminal.from X.left)
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))) :
    tensorProjectiveLineConeLift s ≫
        (pullback.snd X.hom (Pline).hom ≫
          pullback.snd (terminal.from S)
            (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))) =
      s.snd :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (fun g => g ≫ pullback.snd (terminal.from S)
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ)))))
      (pullback.lift_snd s.fst
        (pullback.lift (s.fst ≫ X.hom) s.snd (terminal.hom_ext _ _))
        (by
          show s.fst ≫ X.hom =
            pullback.lift (s.fst ≫ X.hom) s.snd (terminal.hom_ext _ _) ≫
              pullback.fst (terminal.from S)
                (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))
          rw [pullback.lift_fst])))).trans
    (pullback.lift_snd (s.fst ≫ X.hom) s.snd (terminal.hom_ext _ _))

theorem tensorProjectiveLineConeLift_uniq {X : Over S}
    (s : PullbackCone (terminal.from X.left)
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ)))))
    (m : s.pt ⟶ (X ⊗ Pline).left)
    (hm1 : m ≫ pullback.fst X.hom (Pline).hom = s.fst)
    (hm2 : m ≫ (pullback.snd X.hom (Pline).hom ≫
        pullback.snd (terminal.from S)
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))) =
      s.snd) :
    m = tensorProjectiveLineConeLift s := by
  apply pullback.hom_ext
  · exact hm1.trans (tensorProjectiveLineConeLift_fst s).symm
  · apply pullback.hom_ext
    · calc (m ≫ pullback.snd X.hom (Pline).hom) ≫
            pullback.fst (terminal.from S)
              (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))
          = m ≫ pullback.fst X.hom (Pline).hom ≫ X.hom :=
            (Category.assoc _ _ _).trans (congrArg _ pullback.condition.symm)
        _ = s.fst ≫ X.hom :=
            (Category.assoc _ _ _).symm.trans (congrArg (fun g => g ≫ X.hom) hm1)
        _ = (tensorProjectiveLineConeLift s ≫ pullback.snd X.hom (Pline).hom) ≫
            pullback.fst (terminal.from S)
              (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ)))) :=
            ((congrArg (fun g => g ≫ pullback.fst (terminal.from S)
                (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ)))))
                (pullback.lift_snd s.fst
                  (pullback.lift (s.fst ≫ X.hom) s.snd (terminal.hom_ext _ _))
                  (by
                    show s.fst ≫ X.hom =
                      pullback.lift (s.fst ≫ X.hom) s.snd (terminal.hom_ext _ _) ≫
                        pullback.fst (terminal.from S)
                          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))
                    rw [pullback.lift_fst]))).trans
              (pullback.lift_fst _ _ _)).symm
    · calc (m ≫ pullback.snd X.hom (Pline).hom) ≫
            pullback.snd (terminal.from S)
              (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))
          = s.snd := (Category.assoc _ _ _).trans hm2
        _ = (tensorProjectiveLineConeLift s ≫ pullback.snd X.hom (Pline).hom) ≫
            pullback.snd (terminal.from S)
              (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ)))) :=
            ((congrArg (fun g => g ≫ pullback.snd (terminal.from S)
                (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ)))))
                (pullback.lift_snd s.fst
                  (pullback.lift (s.fst ≫ X.hom) s.snd (terminal.hom_ext _ _))
                  (by
                    show s.fst ≫ X.hom =
                      pullback.lift (s.fst ≫ X.hom) s.snd (terminal.hom_ext _ _) ≫
                        pullback.fst (terminal.from S)
                          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))
                    rw [pullback.lift_fst]))).trans
              (pullback.lift_snd _ _ _)).symm

/-- The cone with point `X × ℙ¹`, projections the first projection and the
second projection followed by the projection to `Proj`, is a limit cone over
the terminal cospan from `X`. -/
def isLimit_tensor_projectiveLine_cone (X : Over S) :
    IsLimit (PullbackCone.mk (f := terminal.from X.left)
      (g := terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))
      (pullback.fst X.hom (Pline).hom)
      (pullback.snd X.hom (Pline).hom ≫
        pullback.snd (terminal.from S)
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ)))))
      (terminal.hom_ext _ _)) :=
  PullbackCone.IsLimit.mk (terminal.hom_ext _ _) tensorProjectiveLineConeLift
    tensorProjectiveLineConeLift_fst tensorProjectiveLineConeLift_snd
    tensorProjectiveLineConeLift_uniq

/-- The structure morphism of `X × ℙ¹` is projective when that of `X` is: it is
the projection from projective space over `X` composed with the structure
morphism of `X`, transported along the canonical identification of
`X × ℙ¹` with projective space over `X`. -/
theorem isProjective_tensor_projectiveLineHom (X : Over S)
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    AlgebraicGeometry.IsProjective (X ⊗ Pline).hom := by
  let eSchemeIso : (X ⊗ Pline).left ≅ ProjectiveSpace (Fin 2) X.left :=
    IsLimit.conePointUniqueUpToIso (isLimit_tensor_projectiveLine_cone X)
      (limit.isLimit (cospan (terminal.from X.left)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))))
  have hw : eSchemeIso.hom ≫ (ProjectiveSpace.toBase (Fin 2) X.left ≫ X.hom) =
      (X ⊗ Pline).hom := by
    have h1 := PullbackCone.IsLimit.lift_fst
      (limit.isLimit (cospan (terminal.from X.left)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))))
      (pullback.fst X.hom (Pline).hom)
      (pullback.snd X.hom (Pline).hom ≫
        pullback.snd (terminal.from S)
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ)))))
      (terminal.hom_ext _ _)
    calc eSchemeIso.hom ≫ (ProjectiveSpace.toBase (Fin 2) X.left ≫ X.hom)
        = (eSchemeIso.hom ≫ pullback.fst (terminal.from X.left)
            (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift ℤ))))) ≫ X.hom :=
          (Category.assoc _ _ _).symm
      _ = pullback.fst X.hom (Pline).hom ≫ X.hom := congrArg (· ≫ X.hom) h1
      _ = (X ⊗ Pline).hom := (fst X Pline).w
  rw [← hw]
  exact isProjective_comp_iso eSchemeIso
    (projectiveSpace_base_projective X.hom inferInstance 1)

/-- The degreewise finrank bound for Borel cohomology of the master blowup:
`h_T^k(W) ≤ h_T^k(X̃) + h_T^(k-2)(X) + h_T^(k-2r)(Z)`, with the last two terms
read as zero when the degree would be negative. By the formality bound for `W`,
the trivial-action formula for the other three spaces, and the ordinary blowup
Betti numbers of `X̃` and of `W` as a blowup of `X × ℙ¹`. -/
theorem masterBorelFinrankBound
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    ∀ k, Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W) k) ≤
        Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Xt) k) +
        (if 2 ≤ k then
          Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) (k - 2))
         else 0) +
        (if 2 * r ≤ k then
          Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z) (k - 2 * r))
         else 0) := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  dsimp only
  classical
  obtain ⟨n, r', -, hle', hn, hnZ', huni⟩ :=
    smoothCenter_uniformCodimension_dimensions X I r (fun z => by
      obtain ⟨m, hm1, hm2⟩ := hcodim z
      exact ⟨m, r, le_rfl, hm1, hm2⟩)
  obtain ⟨z0⟩ : Nonempty I.subscheme := inferInstance
  obtain ⟨m0, hm01, hm02⟩ := hcodim z0
  obtain ⟨m1, hm11, hm12⟩ := huni z0
  have hmmeq : m0 = m1 := by
    have h : ((m0 : ℕ) : ℕ∞) = ((m1 : ℕ) : ℕ∞) := by rw [hm01, hm11]
    exact_mod_cast h
  have hrre : r = r' := by
    have h : ((m0 + r : ℕ) : ℕ∞) = ((m1 + r' : ℕ) : ℕ∞) := by rw [hm02, hm12]
    have h2 : m0 + r = m1 + r' := by exact_mod_cast h
    omega
  subst hrre
  haveI hnX : SmoothOfRelativeDimension n X.hom := hn
  haveI hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.hom) := hnZ'
  have hle : r ≤ n := hle'
  haveI : IsProjective (I.subschemeι ≫ X.hom) :=
    closedSubscheme_isProjective ℂ X.hom I.subschemeι
  haveI : IsProjective (Over.mk (I.subschemeι ≫ X.hom)).hom :=
    inferInstanceAs (IsProjective (I.subschemeι ≫ X.hom))
  haveI : SmoothOfRelativeDimension (n - r) (Over.mk (I.subschemeι ≫ X.hom)).hom :=
    inferInstanceAs (SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.hom))
  haveI : AlgebraicGeometry.IsIntegral (Over.mk (I.subschemeι ≫ X.hom)).left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral I.subscheme)
  have hcodimKX : topologicalKrullDim X.left = topologicalKrullDim I.subscheme + r := by
    have h1 : topologicalKrullDim X.left = n :=
      topologicalKrullDim_eq_of_smoothOfRelativeDimension X n
    have h2 : topologicalKrullDim I.subscheme = n - r :=
      topologicalKrullDim_eq_of_smoothOfRelativeDimension
        (Over.mk (I.subschemeι ≫ X.hom)) (n - r)
    rw [h1, h2]
    exact_mod_cast (Nat.sub_add_cancel hle).symm
  have hs_slice : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left ≫
        (X ⊗ Pline).hom = X.hom := by
    have hs0 : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left ≫
        (fst X Pline).left = 𝟙 X.left := by
      have h := congrArg Over.Hom.left (lift_fst (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2)))
      simpa [Over.comp_left] using h
    rw [← (fst X Pline).w, ← Category.assoc, hs0, Category.id_comp]
  have hcomm : (C[X,I]).subschemeι ≫ (X ⊗ Pline).hom =
      g.centerIso.hom ≫ (I.subschemeι ≫ X.hom) := by
    calc (C[X,I]).subschemeι ≫ (X ⊗ Pline).hom
        = (g.centerIso.hom ≫ I.subschemeι ≫
            (CartesianMonoidalCategory.lift (𝟙 X)
              (toUnit X ≫ scalingActionEndpoint (B := S) (0 : Fin 2))).left) ≫
            (X ⊗ Pline).hom := by rw [← g.centerIso_over]
      _ = g.centerIso.hom ≫ (I.subschemeι ≫ X.hom) := by
          simp only [Category.assoc, hs_slice]
  haveI : IsProjective (Pline).hom := (projectiveSpace_is_projective_variety 1).2
  haveI : AlgebraicGeometry.IsIntegral (Pline).left :=
    (projectiveSpace_is_projective_variety 1).1
  haveI : SmoothOfRelativeDimension 1 (Pline).hom :=
    projective_space_smooth_relative_dimension 1
  haveI : SmoothOfRelativeDimension (n + 1) (X ⊗ Pline).hom := by
    have h := smoothOfRelativeDimension_comp 1 n (pullback.fst X.hom (Pline).hom) X.hom
    rw [show 1 + n = n + 1 from by omega] at h
    rw [← (fst X Pline).w]
    exact h
  haveI : IsProjective (pullback.fst X.hom (Pline).hom) :=
    (isProjective_pullback_fst X.hom (Pline).hom).2 (projectiveSpace_is_projective_variety 1).2
  haveI : IsProjective (fst X Pline).left :=
    (isProjective_pullback_fst X.hom (Pline).hom).2 (projectiveSpace_is_projective_variety 1).2
  haveI : AlgebraicGeometry.IsProjective (X ⊗ Pline).hom :=
    isProjective_tensor_projectiveLineHom X
  haveI : Smooth (X ⊗ Pline).hom := SmoothOfRelativeDimension.smooth (n + 1) _
  haveI : AlgebraicGeometry.IsIntegral (X ⊗ Pline).left := inferInstance
  have hCdim : SmoothOfRelativeDimension (n - r) ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom) := by
    rw [hcomm]
    have h := smoothOfRelativeDimension_comp 0 (n - r) g.centerIso.hom (I.subschemeι ≫ X.hom)
    simpa using h
  haveI : SmoothOfRelativeDimension ((n + 1) - (r + 1))
      ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom) := by
    have he : (n + 1) - (r + 1) = n - r := by omega
    rw [he]
    exact hCdim
  haveI : AlgebraicGeometry.IsIntegral (C[X,I]).subscheme :=
    AlgebraicGeometry.IsIntegral.of_isIso g.centerIso.inv
  haveI : Smooth ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom) :=
    SmoothOfRelativeDimension.smooth (n - r) _
  haveI : IsProjective ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom) :=
    closedSubscheme_isProjective ℂ (X ⊗ Pline).hom (C[X,I]).subschemeι
  haveI : AlgebraicGeometry.IsIntegral (Over.mk ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom)).left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (C[X,I]).subscheme)
  haveI : Smooth (Over.mk ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom)).hom :=
    inferInstanceAs (Smooth ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom))
  haveI : IsProjective (Over.mk ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom)).hom :=
    inferInstanceAs (IsProjective ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom))
  haveI : SmoothOfRelativeDimension (n - r)
      (Over.mk ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom)).hom :=
    inferInstanceAs (SmoothOfRelativeDimension (n - r) ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom))
  have hcodimKW : topologicalKrullDim (X ⊗ Pline).left =
      topologicalKrullDim (C[X,I]).subscheme + (r + 1) := by
    have h1 : topologicalKrullDim (X ⊗ Pline).left = n + 1 :=
      topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ⊗ Pline) (n + 1)
    have h2 : topologicalKrullDim (C[X,I]).subscheme = n - r :=
      topologicalKrullDim_eq_of_smoothOfRelativeDimension
        (Over.mk ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom)) (n - r)
    rw [h1, h2]
    exact_mod_cast (by omega : (n - r) + (r + 1) = n + 1).symm
  haveI : SmoothOfRelativeDimension (n + 1) ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom) :=
    smoothOfRelativeDimension_blowUpπ_comp (X ⊗ Pline).hom (n + 1) (r + 1) (C[X,I]) (by omega)
  haveI : SmoothOfRelativeDimension (n + 1) (W[X,I]).hom := by
    rw [← (masterBlowupIso X I).hom.w]
    have h := smoothOfRelativeDimension_comp 0 (n + 1) (masterBlowupIso X I).hom.left
      ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)
    simpa using h
  haveI : IsProjective ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom) :=
    (blowup_projectivity (C[X,I])).2
  haveI : IsProjective (W[X,I]).hom := by
    rw [← (masterBlowupIso X I).hom.w, masterBlowupIso_hom_left]
    exact isProjective_comp_iso (eqToIso (masterBlowup_left X I))
      (blowup_projectivity (C[X,I])).2
  haveI : SmoothOfRelativeDimension n (Bl[X,I]).hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.hom n r I hle
  haveI : IsProjective (Bl[X,I]).hom := (blowup_projectivity I).2
  have hWm : ∀ j, Module.finrank ℂ ((TopCat.of (ComplexPoint W[X,I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) =
      Module.finrank ℂ ((TopCat.of (ComplexPoint X)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) +
        (if 2 ≤ j then Module.finrank ℂ ((TopCat.of (ComplexPoint X)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j - 2)) else 0) +
      ∑ ℓ ∈ Finset.range r, (if 2 * ℓ + 2 ≤ j then
        Module.finrank ℂ ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j - 2 * ℓ - 2)) else 0) := by
    intro j
    have h := finrank_singularCohomology_blowup_complex (X ⊗ Pline) (C[X,I]) (n + 1) (r + 1)
      (by omega) (by omega) hcodimKW j
    rw [show r + 1 - 1 = r from by omega, finrank_singularCohomology_tensor_projectiveLine X j] at h
    simp only [finrank_singularCohomology_masterCentre X I g] at h
    have eHomeoW : ComplexPoint (W[X,I]) ≃ₜ
        ComplexPoint (Over.mk ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)) :=
      { toFun := Point.map (masterBlowupIso X I).hom
        invFun := Point.map (masterBlowupIso X I).inv
        left_inv := fun z => by
          rw [← Point.map_comp_apply, CategoryTheory.Iso.hom_inv_id]
          simp
        right_inv := fun z => by
          rw [← Point.map_comp_apply, CategoryTheory.Iso.inv_hom_id]
          simp
        continuous_toFun := (Point.continuousMap (masterBlowupIso X I).hom).continuous_toFun
        continuous_invFun := (Point.continuousMap (masterBlowupIso X I).inv).continuous_toFun }
    exact (finrank_singularCohomology_homeomorph eHomeoW j).symm.trans h
  have hXtform : ∀ j, Module.finrank ℂ
        ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) =
      Module.finrank ℂ ((TopCat.of (ComplexPoint X)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) +
      ∑ ℓ ∈ Finset.range (r - 1), (if 2 * ℓ + 2 ≤ j then
        Module.finrank ℂ ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (j - 2 * ℓ - 2)) else 0) :=
    fun j => finrank_singularCohomology_blowup_complex X I n r hr hle hcodimKX j
  have hTrivX : ∀ k, Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k) =
      ∑ j ∈ Finset.range (k / 2 + 1), Module.finrank ℂ
        ((TopCat.of (ComplexPoint X)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j)) :=
    fun k => finrank_borelCohomology_of_trivial _ (fun t x => rfl)
      (fun t => moduleFinite_singularCohomology_complexPoint_of_dim X n t) k
  have hTrivZ : ∀ k, Module.finrank ℂ
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) k) =
      ∑ j ∈ Finset.range (k / 2 + 1), Module.finrank ℂ
        ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j)) :=
    fun k => finrank_borelCohomology_of_trivial _ (fun t x => rfl)
      (fun t => moduleFinite_singularCohomology_complexPoint_of_dim Z[X,I] (n - r) t) k
  have hTrivXt : ∀ k, Module.finrank ℂ
        (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k) =
      ∑ j ∈ Finset.range (k / 2 + 1), Module.finrank ℂ
        ((TopCat.of (ComplexPoint Bl[X,I])).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j)) :=
    fun k => finrank_borelCohomology_of_trivial _ (fun t x => rfl)
      (fun t => moduleFinite_singularCohomology_complexPoint_of_dim Bl[X,I] n t) k
  have hreindex : ∀ (a : ℕ → ℕ) (c k : ℕ),
      (∑ j ∈ Finset.range (k / 2 + 1), (if c ≤ k - 2 * j then a (k - 2 * j - c) else 0)) =
        if c ≤ k then ∑ j ∈ Finset.range ((k - c) / 2 + 1), a (k - c - 2 * j) else 0 := by
    intro a c k
    by_cases hk : c ≤ k
    · rw [if_pos hk]
      symm
      have hsub : Finset.range ((k - c) / 2 + 1) ⊆ Finset.range (k / 2 + 1) := by
        have hle1 : (k - c) / 2 ≤ k / 2 := Nat.div_le_div_right (Nat.sub_le k c)
        exact Finset.range_mono (Nat.add_le_add_right hle1 1)
      calc (∑ j ∈ Finset.range ((k - c) / 2 + 1), a (k - c - 2 * j))
          = ∑ j ∈ Finset.range ((k - c) / 2 + 1),
              (if c ≤ k - 2 * j then a (k - 2 * j - c) else 0) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hj2 : j < (k - c) / 2 + 1 := Finset.mem_range.mp hj
            have h2j : 2 * j ≤ k - c := by
              have h3 : (k - c) / 2 * 2 ≤ k - c := Nat.div_mul_le_self _ _
              omega
            rw [if_pos (by omega)]
            congr 1
            rw [Nat.sub_sub, Nat.sub_sub, add_comm c (2 * j)]
        _ = ∑ j ∈ Finset.range (k / 2 + 1),
              (if c ≤ k - 2 * j then a (k - 2 * j - c) else 0) :=
            Finset.sum_subset hsub (fun j hj hjnot => by
              have hj1 : j < k / 2 + 1 := Finset.mem_range.mp hj
              have hj2 : (k - c) / 2 + 1 ≤ j := not_lt.mp (Finset.mem_range.not.mp hjnot)
              rw [if_neg (by omega)])
    · rw [if_neg hk]
      apply Finset.sum_eq_zero
      intro j hj
      have hj1 : j < k / 2 + 1 := Finset.mem_range.mp hj
      rw [if_neg (by omega)]
  intro k
  calc Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X,I]) k)
      ≤ ∑ j ∈ Finset.range (k / 2 + 1), Module.finrank ℂ
          ((TopCat.of (ComplexPoint W[X,I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j)) :=
        borel_finrank_le _ (fun t => moduleFinite_singularCohomology_complexPoint_of_dim
          W[X,I] (n + 1) t) k
    _ = ∑ j ∈ Finset.range (k / 2 + 1),
          (Module.finrank ℂ ((TopCat.of (ComplexPoint X)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j)) +
            (if 2 ≤ k - 2 * j then Module.finrank ℂ
              ((TopCat.of (ComplexPoint X)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j - 2)) else 0) +
            ∑ ℓ ∈ Finset.range r, (if 2 * ℓ + 2 ≤ k - 2 * j then
              Module.finrank ℂ ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j - 2 * ℓ - 2)) else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hWm (k - 2 * j)]
    _ = (∑ j ∈ Finset.range (k / 2 + 1), Module.finrank ℂ
            ((TopCat.of (ComplexPoint X)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j))) +
          (∑ j ∈ Finset.range (k / 2 + 1), (if 2 ≤ k - 2 * j then
            Module.finrank ℂ ((TopCat.of (ComplexPoint X)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j - 2)) else 0)) +
          ∑ j ∈ Finset.range (k / 2 + 1), ∑ ℓ ∈ Finset.range r,
            (if 2 * ℓ + 2 ≤ k - 2 * j then
              Module.finrank ℂ ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j - 2 * ℓ - 2)) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Bl[X,I]) k) +
          (if 2 ≤ k then Module.finrank ℂ
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) (k - 2)) else 0) +
          (if 2 * r ≤ k then Module.finrank ℂ
            (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Z[X,I]) (k - 2 * r)) else 0) := by
        have hZsplit : (∑ j ∈ Finset.range (k / 2 + 1), ∑ ℓ ∈ Finset.range r,
              (if 2 * ℓ + 2 ≤ k - 2 * j then
                Module.finrank ℂ ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j - 2 * ℓ - 2)) else 0)) =
            (∑ j ∈ Finset.range (k / 2 + 1), ∑ ℓ ∈ Finset.range (r - 1),
              (if 2 * ℓ + 2 ≤ k - 2 * j then
                Module.finrank ℂ ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j - 2 * ℓ - 2)) else 0)) +
            ∑ j ∈ Finset.range (k / 2 + 1), (if 2 * r ≤ k - 2 * j then
              Module.finrank ℂ ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j - 2 * r)) else 0) := by
          rw [Finset.sum_comm]
          have hr1 : r = (r - 1) + 1 := by omega
          rw [hr1, Finset.sum_range_succ]
          have hcomm2 : (∑ ℓ ∈ Finset.range (r - 1), ∑ j ∈ Finset.range (k / 2 + 1),
                (if 2 * ℓ + 2 ≤ k - 2 * j then
                  Module.finrank ℂ ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
                    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j - 2 * ℓ - 2)) else 0)) =
              ∑ j ∈ Finset.range (k / 2 + 1), ∑ ℓ ∈ Finset.range (r - 1),
                (if 2 * ℓ + 2 ≤ k - 2 * j then
                  Module.finrank ℂ ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
                    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j - 2 * ℓ - 2)) else 0) :=
            Finset.sum_comm
          rw [hcomm2]
          congr 1
        rw [hTrivXt k, hTrivX (k - 2), hTrivZ (k - 2 * r), hZsplit]
        simp only [hXtform]
        rw [Finset.sum_add_distrib,
          hreindex (fun j => Module.finrank ℂ ((TopCat.of (ComplexPoint X)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j)) 2 k,
          hreindex (fun j => Module.finrank ℂ ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j)) (2 * r) k] <;> ring


end HodgeAtoms
