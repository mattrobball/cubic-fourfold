module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Relative
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Smooth.CotangentSheafScheme
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic

import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.Modules.Differentials.ProjectiveLine
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.OpenImmersion
import StacksFrontier.AlgebraicGeometry.DeRham.DeRhamFormsToRelative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ULift.algebra'

set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The sheaf of differentials of the projective line is the line bundle of degree minus two. -/
@[blueprint "HodgeAtoms.nonempty_relativeDifferentials_projectiveLine_iso"]
theorem nonempty_relativeDifferentials_projectiveLine_iso :
    Nonempty (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials
        (projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ)) ≅
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) (-2)) := by
  obtain ⟨e₂, -⟩ := schemeDifferentialPair_overSpec_iso_relativeDifferentials (projectiveLine ℂ)
    (projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ)) rfl
  exact ⟨Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap
        (projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ))) ≪≫ e₂ ≪≫
    projectiveLine.relativeDifferentialsIsoTwistingSheaf ℂ⟩

/-- The tangent sheaf of a complex scheme isomorphic to the projective line, pulled back to the
projective line, has no first cohomology. -/
@[blueprint "HodgeAtoms.subsingleton_cohomology_tangent_projectiveLine"]
theorem subsingleton_cohomology_tangent_projectiveLine {C : Over S} (h : P₁ ≅ C)
    (Tan : FiniteLocallyFreeSheaf C.left)
    (hTan : Nonempty (Tan.dual.obj ≅ Stacks.Smooth.cotangentSheaf C.hom)) :
    Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback h.hom.left).obj Tan.obj) 1) := by
  have hP := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.isPullback_projectiveLine_terminal ℂ
  let e : projectiveLine ℂ ≅ C.left := hP.isoPullback ≪≫ (Over.forget S).mapIso h
  have he : e.hom ≫ C.hom = projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ) := by
    have h₁ : h.hom.left ≫ C.hom = ProjectiveSpace.toBase (Fin 2) S := Over.w h.hom
    exact (Category.assoc _ _ _).trans
      ((congrArg (hP.isoPullback.hom ≫ ·) h₁).trans hP.isoPullback_hom_fst)
  have he' : e.inv ≫ (projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ)) = C.hom ≫ 𝟙 _ := by
    rw [← he, Iso.inv_hom_id_assoc, Category.comp_id]
  obtain ⟨iP⟩ := nonempty_relativeDifferentials_projectiveLine_iso
  let L₀ : InvertibleSheaf (projectiveLine ℂ) :=
    ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) (-2),
      inferInstance⟩
  let L : InvertibleSheaf C.left := (InvertibleSheaf.pullback e.inv).obj L₀
  have := Stacks.AlgebraicGeometry.Scheme.Hom.isIso_relativeDifferentialsMap_of_isIso e.inv
    (projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ)) C.hom (𝟙 _) he'
  obtain ⟨iT⟩ := hTan
  let iL : L.obj ≅ Tan.dual.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj e.inv L₀) ≪≫
      (Scheme.Modules.pullback e.inv).mapIso iP.symm ≪≫
      asIso (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap e.inv
        (projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ)) C.hom (𝟙 _) he') ≪≫
      Stacks.AlgebraicGeometry.Scheme.Hom.cotangentSheafIso C.hom ≪≫ iT.symm
  let iN : L.dual.obj ≅ Tan.obj :=
    eqToIso (InvertibleSheaf.dual_obj L) ≪≫ SheafOfModules.dualIso (R := C.left.sheaf) iL ≪≫
      eqToIso (FiniteLocallyFreeSheaf.dual_obj Tan.dual).symm ≪≫
      ((ObjectProperty.ι _).mapIso (FiniteLocallyFreeSheaf.evalIso Tan)).symm
  have hdeg : ((InvertibleSheaf.pullback e.hom).obj L.dual).eulerDegree ℂ = 2 := by
    rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, projectiveLine.eulerDegree_inv,
      ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, Iso.hom_inv_id,
      LineBundleClass.pullback_id, LineBundleClass.eulerDegree_mk,
      projectiveLine.eulerDegree_twistingSheaf ℂ (-2)]
    norm_num
  have hN := projectiveLine.subsingleton_cohomology_one_of_iso e L.dual (by rw [hdeg]; norm_num)
  exact HodgeAtoms.Stack.subsingleton_cohomology_pullback_schemeIso ((Over.forget S).mapIso h)
    Tan.obj 1 ((Scheme.Modules.subsingleton_cohomology_congr iN 1).mp hN)

end HodgeAtoms
