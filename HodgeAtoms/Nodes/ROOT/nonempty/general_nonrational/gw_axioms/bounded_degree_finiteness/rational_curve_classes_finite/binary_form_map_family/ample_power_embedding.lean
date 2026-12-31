module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
import HodgeAtoms.Nodes.«def».geometry.ample_embedding_forward
import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
import Hironaka.AnalyticSpace.KSpace
import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Data.FunLike.Fintype
import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.Topology.Category.TopCat.Monoidal
import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Preadditive

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- A proper scheme over `Spec ℂ` with an ample invertible sheaf embeds as a closed subscheme
of standard projective space pulling `𝒪(1)` back to a positive power of the ample sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.ample_power_embedding"]
theorem binaryFormAmplePowerEmbedding
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ)) [IsProper f]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) (hA : IsAmple Y A) :
    ∃ (m n : ℕ) (_ : 0 < m) (j : Y ⟶ (standardProjectiveO1 n).1.left),
      IsClosedImmersion j ∧ j ≫ (standardProjectiveO1 n).1.hom = f ∧
      ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y,
        TauCeti.AlgebraicGeometry.LineBundleClass.mk L =
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk A) ^ m ∧
        Nonempty (L.obj ≅ (Scheme.Modules.pullback j).obj
          ((standardProjectiveO1 n).2.obj)) := by
  letI : Y.Over (Spec (.of ℂ)) := ⟨f⟩
  haveI : IsProper (Y ↘ Spec (.of ℂ)) := ‹IsProper f›
  obtain ⟨m, n, hm, j, hj, htri, Lpow, hclass, hiso⟩ :=
    ampleEmbeddingForward ℂ Y A hA
  refine ⟨m, n, hm, j, hj, ?_, Lpow, hclass, hiso⟩
  have hmap : (Scheme.Spec.mapIso
        (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) ℂ).toCommRingCatIso.op).inv =
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))) := by
    show Spec.map (CommRingCat.ofHom
          (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) ℂ).symm.toRingHom) =
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)))
    congr 1
  have hhom : (standardProjectiveO1 n).1.hom =
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
        (Scheme.Spec.mapIso
          (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) ℂ).toCommRingCatIso.op).inv := by
    change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) = _
    rw [Proj.toSpecCoeff_def, hmap]
  rw [hhom, hmap]
  exact htri

end HodgeAtoms
