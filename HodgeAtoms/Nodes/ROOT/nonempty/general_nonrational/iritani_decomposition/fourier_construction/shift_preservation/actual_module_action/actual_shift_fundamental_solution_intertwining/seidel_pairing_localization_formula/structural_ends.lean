module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
public import HodgeAtoms.Nodes.def.stack_layer.complex_algebraic_space_realization
import HodgeAtoms.Nodes.def.stack_layer.complex_algebraic_space_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import Hironaka.Scheme.BlowUpSequence.SmoothCenter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness_rawQ
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.LinearAlgebra.Dual.Lemmas

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false in
local notation "Space(" V ")" => (Over.post AlgSpace.ofScheme).obj V
set_option quotPrecheck false in
local notation "An(" V ")" => complexAlgebraicSpaceRealization.obj (Space(V))
set_option quotPrecheck false in
local notation "points(" V ")" => (complexAlgebraicSpaceSchemeMap V (𝟙 (Space(V)))).hom
set_option quotPrecheck false in
local notation "cmp(" V ")" => IsHomeomorph.homeomorph (points(V)) (isHomeomorph_complexAlgebraicSpaceSchemeMap_id V)
local notation "lbl" => (![MasterFixedComponent.X, MasterFixedComponent.Z, MasterFixedComponent.Xt] : Fin 3 → MasterFixedComponent)

/-- The structural prefix of the localization formula, owed to the statement alone:
the torus action on the complex-points realization of the master target, that the
action is continuous, the two intertwining equations on complex points, and the
Hausdorff, compact and finite-rational-Betti topology of each of the three fixed
components in their own complex realizations. Everything here is independent of the
Seidel end machinery; the witness for `dim` is the Krull dimension of the component. -/
theorem seidelPairingLocalizationFormulaEnds
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃ realizedAction : MulAction ℂˣ (An((masterEquivariantTarget X I).over)),
    letI := realizedAction
    ∃ continuousAction : ContinuousSMul ℂˣ (An((masterEquivariantTarget X I).over)),
    letI := continuousAction
    ∃ (action : ∀ (t : ℂˣ) (x : An((masterEquivariantTarget X I).over)), (cmp((masterEquivariantTarget X I).over)).symm (t • x) = t • (cmp((masterEquivariantTarget X I).over)).symm x)
      (fixed : ∀ (j : Fin 3) (t : ℂˣ) (x : An((seidelMasterComponent g (lbl j)).1)),
        t • ((complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map ((seidelMasterComponent g (lbl j)).2)) :
          An((seidelMasterComponent g (lbl j)).1) ⟶ An((masterEquivariantTarget X I).over)) x) =
          ((complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map ((seidelMasterComponent g (lbl j)).2)) :
          An((seidelMasterComponent g (lbl j)).1) ⟶ An((masterEquivariantTarget X I).over)) x)),
    ∃ (dim : Fin 3 → ℕ) (smooth : ∀ j, SmoothOfRelativeDimension (dim j) ((seidelMasterComponent g (lbl j)).1).hom)
      (hausdorff : ∀ j, T2Space (An((seidelMasterComponent g (lbl j)).1))) (compact : ∀ j, CompactSpace (An((seidelMasterComponent g (lbl j)).1)))
      (finiteBetti : ∀ (j : Fin 3) (q : ℕ), Module.Finite ℚ (Cohomology ℚ (An((seidelMasterComponent g (lbl j)).1)) q : Type)),
    dim = ![TopologicalSpace.dim X.scheme, TopologicalSpace.dim I.subscheme, TopologicalSpace.dim X.scheme] := by
  classical
  letI := masterTargetMulAction g
  have hC' : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  letI := hC'
  let rA : MulAction ℂˣ (An((masterEquivariantTarget X I).over)) := {
    smul := fun t x => cmp((masterEquivariantTarget X I).over)
      (t • (cmp((masterEquivariantTarget X I).over)).symm x)
    one_smul := fun x => by
      show cmp((masterEquivariantTarget X I).over) (1 • (cmp((masterEquivariantTarget X I).over)).symm x) = x
      rw [one_smul, Homeomorph.apply_symm_apply]
    mul_smul := fun t u x => by
      show cmp((masterEquivariantTarget X I).over) ((t * u) • (cmp((masterEquivariantTarget X I).over)).symm x) =
        cmp((masterEquivariantTarget X I).over)
          (t • (cmp((masterEquivariantTarget X I).over)).symm
            (cmp((masterEquivariantTarget X I).over) (u • (cmp((masterEquivariantTarget X I).over)).symm x)))
      rw [Homeomorph.symm_apply_apply, mul_smul] }
  letI := rA
  let rC : ContinuousSMul ℂˣ (An((masterEquivariantTarget X I).over)) := ⟨by
    have hcont : Continuous (fun p : ℂˣ × An((masterEquivariantTarget X I).over) =>
        cmp((masterEquivariantTarget X I).over) (p.1 • (cmp((masterEquivariantTarget X I).over)).symm p.2)) := by
      refine (cmp((masterEquivariantTarget X I).over)).continuous.comp ?_
      exact (continuous_smul.comp (Continuous.prodMk continuous_fst
        ((cmp((masterEquivariantTarget X I).over)).symm.continuous.comp continuous_snd)))
    exact hcont⟩
  have chain : ∀ (V : Over S) [IsProper V.hom] [IsProjective V.hom] [Smooth V.hom] (m : ℕ),
      Module.Finite ℚ (Cohomology ℚ (An(V)) m : Type) := by
    intro V hP hP2 hS m
    have hfin := finiteDimensional_singularHomology_smoothProjectiveComplexPoint_rawQ V m
    have hfin' : Module.Finite ℚ (Homology ℚ (TopCat.of (ComplexPoint V)) m) := hfin
    haveI := hfin'
    haveI hdual := (Module.finite_dual_iff (K := ℚ)
      (V := Homology ℚ (TopCat.of (ComplexPoint V)) m)).mpr hfin'
    haveI hcoh := Module.Finite.equiv
      (cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint V)) m).symm
    let e : TopCat.of (ComplexPoint V) ≃ₜ An(V) := cmp(V)
    let ei := TopCat.isoOfHomeo e
    have h : Cohomology ℚ (An(V)) m ≃ₗ[ℚ] Cohomology ℚ (TopCat.of (ComplexPoint V)) m :=
      LinearEquiv.ofLinearMap (cohomologyMap ℚ m ei.hom) (cohomologyMap ℚ m ei.inv)
        (by rw [← cohomologyMap_comp, ei.hom_inv_id, cohomologyMap_id])
        (by rw [← cohomologyMap_comp, ei.inv_hom_id, cohomologyMap_id])
    exact Module.Finite.equiv h.symm
  obtain ⟨P⟩ := (inferInstance : IsProjective X.structureMap).nonempty_presentation
  have hPimm := P.isClosedImmersion
  let PZ : ProjectiveSpace.Presentation (I.subschemeι ≫ X.over.hom) := {
    ambientDimension := P.ambientDimension
    immersion := I.subschemeι ≫ P.immersion
    immersion_toBase := by
      show (I.subschemeι ≫ P.immersion) ≫
        ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec ↧ℂ) =
        I.subschemeι ≫ X.structureMap
      rw [Category.assoc, P.immersion_toBase] }
  haveI : IsProjective (Over.mk (I.blowUpπ ≫ X.over.hom)).hom := (blowup_projectivity (X := X.over) I).2
  haveI : IsProjective (Over.mk (I.subschemeι ≫ X.over.hom)).hom := ⟨⟨PZ⟩⟩
  haveI : Smooth (Over.mk (I.subschemeι ≫ X.over.hom)).hom :=
    ‹Smooth (I.subschemeι ≫ X.over.hom)›
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) X.over.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.of_isIntegral X.over.hom
  haveI hBl : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom (TopologicalSpace.dim X.scheme) I
  haveI : Smooth (Over.mk (I.blowUpπ ≫ X.over.hom)).hom := SmoothOfRelativeDimension.smooth (TopologicalSpace.dim X.scheme) (Over.mk (I.blowUpπ ≫ X.over.hom)).hom
  refine ⟨rA, rC, ?_, ?_, ![TopologicalSpace.dim X.scheme, TopologicalSpace.dim I.subscheme,
    TopologicalSpace.dim X.scheme], ?_, ?_, ?_, ?_, rfl⟩
  · intro t x
    have hsmul : ∀ (s : ℂˣ) (y : An((masterEquivariantTarget X I).over)),
        s • y = cmp((masterEquivariantTarget X I).over)
          (s • (cmp((masterEquivariantTarget X I).over)).symm y) := fun s y => rfl
    rw [hsmul]
    exact (cmp((masterEquivariantTarget X I).over)).symm_apply_apply _
  · intro j t x
    have hF : lbl j ≠ MasterFixedComponent.whole := by
      fin_cases j <;> decide
    let C := (seidelMasterComponent g (lbl j)).1
    let fmap := (seidelMasterComponent g (lbl j)).2
    let z : ComplexPoint C := (cmp(C)).symm x
    have hfix'' := (seidelMasterComponent_properties (X := X.over) (I := I) g (lbl j) hF).2
      (Over.mk (𝟙 S)) z (ClosedPointAction.pointsEquiv.symm t)
    have hpoints : (complexAlgebraicSpaceSchemeMap C (𝟙 (Space(C)))) z = x :=
      (cmp(C)).apply_symm_apply x
    have hchain := schemeMap_comp_map C ((Over.post AlgSpace.ofScheme).map fmap)
    have hval : ((complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map fmap)) x)
        = (complexAlgebraicSpaceSchemeMap C ((Over.post AlgSpace.ofScheme).map fmap)) z := by
      have e := congrArg (fun m => m z) hchain
      rw [CategoryTheory.comp_apply, hpoints] at e
      exact e
    have e2' := complexAlgebraicSpaceSchemeMap_comp (masterEquivariantTarget X I).over C fmap
      (𝟙 (Space((masterEquivariantTarget X I).over)))
    rw [Category.comp_id] at e2'
    have eapp : (complexAnalytification.map fmap) z = z ≫ fmap := rfl
    have hval2 : (complexAlgebraicSpaceSchemeMap C ((Over.post AlgSpace.ofScheme).map fmap)) z
        = points((masterEquivariantTarget X I).over) (z ≫ fmap) := by
      have e3 : (complexAlgebraicSpaceSchemeMap (masterEquivariantTarget X I).over
            (𝟙 (Space((masterEquivariantTarget X I).over))))
            ((complexAnalytification.map fmap) z)
          = (complexAlgebraicSpaceSchemeMap C ((Over.post AlgSpace.ofScheme).map fmap)) z :=
        congrArg (fun m => m z) e2'
      rw [eapp] at e3
      exact e3.symm
    have hval3 : ((complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map fmap)) x)
        = points((masterEquivariantTarget X I).over) (z ≫ fmap) :=
      hval.trans hval2
    have hkey : (cmp((masterEquivariantTarget X I).over)).symm
        ((complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map fmap)) x)
        = z ≫ fmap := by
      rw [hval3]
      exact (cmp((masterEquivariantTarget X I).over)).symm_apply_apply _
    have hfix''' : t • (cmp((masterEquivariantTarget X I).over)).symm
          ((complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map fmap)) x)
        = z ≫ fmap := by
      rw [hkey]
      exact hfix''
    show cmp((masterEquivariantTarget X I).over) (t • (cmp((masterEquivariantTarget X I).over)).symm
          ((complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map fmap)) x))
        = (complexAlgebraicSpaceRealization.map ((Over.post AlgSpace.ofScheme).map fmap)) x
    rw [hfix''']
    exact hval3.symm
  · intro j
    fin_cases j
    · show SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme)
        ((seidelMasterComponent g MasterFixedComponent.X).1).hom
      rw [seidelMasterComponent_scheme g MasterFixedComponent.X]
      exact AlgebraicGeometry.SmoothOfRelativeDimension.of_isIntegral X.over.hom
    · show SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme)
        ((seidelMasterComponent g MasterFixedComponent.Z).1).hom
      rw [seidelMasterComponent_scheme g MasterFixedComponent.Z]
      show SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) (Over.mk (I.subschemeι ≫ X.over.hom)).hom
      exact AlgebraicGeometry.SmoothOfRelativeDimension.of_isIntegral _
    · show SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme)
        ((seidelMasterComponent g MasterFixedComponent.Xt).1).hom
      rw [seidelMasterComponent_scheme g MasterFixedComponent.Xt]
      show SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) (Over.mk (I.blowUpπ ≫ X.over.hom)).hom
      exact hBl
  · intro j
    fin_cases j
    · show T2Space (An((seidelMasterComponent g MasterFixedComponent.X).1))
      rw [seidelMasterComponent_scheme g MasterFixedComponent.X]
      exact Homeomorph.t2Space (cmp(X.over))
    · show T2Space (An((seidelMasterComponent g MasterFixedComponent.Z).1))
      rw [seidelMasterComponent_scheme g MasterFixedComponent.Z]
      show T2Space (An(Over.mk (I.subschemeι ≫ X.over.hom)))
      exact Homeomorph.t2Space (cmp(Over.mk (I.subschemeι ≫ X.over.hom)))
    · show T2Space (An((seidelMasterComponent g MasterFixedComponent.Xt).1))
      rw [seidelMasterComponent_scheme g MasterFixedComponent.Xt]
      show T2Space (An(Over.mk (I.blowUpπ ≫ X.over.hom)))
      exact Homeomorph.t2Space (cmp(Over.mk (I.blowUpπ ≫ X.over.hom)))
  · intro j
    fin_cases j
    · show CompactSpace (An((seidelMasterComponent g MasterFixedComponent.X).1))
      rw [seidelMasterComponent_scheme g MasterFixedComponent.X]
      exact Homeomorph.compactSpace (cmp(X.over))
    · show CompactSpace (An((seidelMasterComponent g MasterFixedComponent.Z).1))
      rw [seidelMasterComponent_scheme g MasterFixedComponent.Z]
      show CompactSpace (An(Over.mk (I.subschemeι ≫ X.over.hom)))
      exact Homeomorph.compactSpace (cmp(Over.mk (I.subschemeι ≫ X.over.hom)))
    · show CompactSpace (An((seidelMasterComponent g MasterFixedComponent.Xt).1))
      rw [seidelMasterComponent_scheme g MasterFixedComponent.Xt]
      show CompactSpace (An(Over.mk (I.blowUpπ ≫ X.over.hom)))
      exact Homeomorph.compactSpace (cmp(Over.mk (I.blowUpπ ≫ X.over.hom)))
  · intro j q
    fin_cases j
    · show Module.Finite ℚ (Cohomology ℚ (An((seidelMasterComponent g MasterFixedComponent.X).1)) q : Type)
      rw [seidelMasterComponent_scheme g MasterFixedComponent.X]
      exact chain X.over q
    · show Module.Finite ℚ (Cohomology ℚ (An((seidelMasterComponent g MasterFixedComponent.Z).1)) q : Type)
      rw [seidelMasterComponent_scheme g MasterFixedComponent.Z]
      show Module.Finite ℚ (Cohomology ℚ (An(Over.mk (I.subschemeι ≫ X.over.hom))) q : Type)
      exact chain (Over.mk (I.subschemeι ≫ X.over.hom)) q
    · show Module.Finite ℚ (Cohomology ℚ (An((seidelMasterComponent g MasterFixedComponent.Xt).1)) q : Type)
      rw [seidelMasterComponent_scheme g MasterFixedComponent.Xt]
      show Module.Finite ℚ (Cohomology ℚ (An(Over.mk (I.blowUpπ ≫ X.over.hom))) q : Type)
      exact chain (Over.mk (I.blowUpπ ≫ X.over.hom)) q

end HodgeAtoms
