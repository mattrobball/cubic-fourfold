module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Hironaka.Algebra.Proj.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_point_analytic_topology.projectivization_injective
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import Mathlib.CategoryTheory.Abelian.Ext
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism_private.helpers_0
import Mathlib.Topology.GDelta.MetrizableSpace

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff

set_option linter.style.haveILetI false in
@[blueprint "change.df4ceab0842c5437214b96d2_h2iso"]
theorem «change.df4ceab0842c5437214b96d2_h2iso» :
    let P : Over (Spec ↧ℂ) := Over.mk (Proj.projToSpec (Fin 6) ℂ)
    Nonempty (Cohomology ℤ (TopCat.of (ComplexPoint P)) 2 ≃+ ℤ) := by
  let P : Over (Spec ↧ℂ) := Over.mk (Proj.projToSpec (Fin 6) ℂ)
  show Nonempty (Cohomology ℤ (TopCat.of (ComplexPoint P)) 2 ≃+ ℤ)
  let Q : Over (Spec ↧ℂ) := Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec ↧ℂ))
  letI : IsIso HodgeAtoms.projectiveSpaceBaseChangeMap :=
    HodgeAtoms.projectiveSpaceBaseChangeMap_isIso
  have htri :
      HodgeAtoms.projectiveSpaceBaseChangeMap ≫
          ProjectiveSpace.toBase (Fin 6) (Spec ↧ℂ) =
        Proj.projToSpec (Fin 6) ℂ := by
    rw [HodgeAtoms.projectiveSpaceBaseChangeMap_over_base, Proj.projToSpec]
    congr 1
  let eOver : P ≅ Q := Over.isoMk (asIso HodgeAtoms.projectiveSpaceBaseChangeMap) htri
  let g := TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 5
  let f : TauCeti.ComplexProjectiveSpace 5 → ComplexPoint Q :=
    fun x => ComplexProjectiveSpace.projectivizationToComplexPoint (n := 5) (g x)
  have hbij : Function.Bijective f :=
    ⟨(HodgeAtoms.projectivization_injective 5).comp g.injective,
      ComplexProjectiveSpace.surjective_projectivizationToComplexPoint.comp g.surjective⟩
  have hc : Continuous f :=
    ComplexProjectiveSpace.continuous_projectivizationToComplexPoint.comp g.continuous
  let hQ : TauCeti.ComplexProjectiveSpace 5 ≃ₜ ComplexPoint Q :=
    hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
  let hP : TauCeti.ComplexProjectiveSpace 5 ≃ₜ ComplexPoint P :=
    hQ.trans (Point.isoMapHomeomorph eOver).symm
  let X : TopCat.{0} := TopCat.of (ComplexPoint P)
  let eTauIso :=
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2).mapIso
      (TopCat.isoOfHomeo
        (X := TopCat.of (TauCeti.ComplexProjectiveSpace 5))
        (Y := X) hP).op
  let eSelf := TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf
    (n := 5) (k := ℤ) (M := ModuleCat.of ℤ ℤ) (i := 1) (by decide)
  let K := SingularChainComplex ℤ X
  let eDeg (n : ℕ) :
      K.linearDualCochainComplex.X n ≅ (K.linearYonedaObj ℤ (ModuleCat.of ℤ ℤ)).X n :=
    (ModuleCat.homLinearEquiv (M := K.X n) (N := ModuleCat.of ℤ ℤ)).symm.toModuleIso
  have hComm : ∀ i j, (ComplexShape.up ℕ).Rel i j →
      (eDeg i).hom ≫ (K.linearYonedaObj ℤ (ModuleCat.of ℤ ℤ)).d i j =
        K.linearDualCochainComplex.d i j ≫ (eDeg j).hom := by
    intro i j _
    rw [HomologicalComplex.linearDualCochainComplex_d, ChainComplex.linearYonedaObj_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    simp only [eDeg, LinearEquiv.toModuleIso_hom, LinearMap.dualMap]
    rfl
  let cIso := HomologicalComplex.Hom.isoOfComponents eDeg hComm
  let hIso :=
    (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2).mapIso cIso
  exact ⟨((hIso.toLinearEquiv.trans eTauIso.toLinearEquiv).trans eSelf).toAddEquiv⟩
