module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_deRham_complexification_bijective
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Other.AlgebraicGeometry.Hodge.Filtration
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import Hironaka.Algebra.Proj.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.Bigrading
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Lie.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.Data.Finsupp.Interval
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.ModelTheory.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ComplexPoint
open TauCeti TauCeti.Hodge HodgeAtoms.CircleAction HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

section

open CategoryTheory.Limits
open scoped ContDiff Manifold
attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'






/-- Projective `n`-space over `Spec R` is an integral scheme for any integral domain `R`. -/
theorem projectiveSpace_fin_isIntegral.{u} (R : Type u) [CommRing R] [IsDomain R] (n : ℕ) :
    AlgebraicGeometry.IsIntegral (_root_.ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of R))) := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R))
  let b := Proj.projToSpec (Fin (n + 1)) (ULift.{u} ℤ)
  let baseIso : pullback a b ≅
      pullback (terminal.from (Spec (CommRingCat.of R)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)))) :=
    { hom := pullback.map a b _ _ (𝟙 _) (𝟙 _) (terminal.from _) (by subsingleton) (by subsingleton)
      inv := pullback.map _ _ a b (𝟙 _) (𝟙 _) (specULiftZIsTerminal.from _)
        (specULiftZIsTerminal.hom_ext _ _) (specULiftZIsTerminal.hom_ext _ _)
      hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc, a, b]
      inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc, a, b] }
  let e := Proj.projBaseChangeIso (Fin (n + 1)) (ULift.{u} ℤ) R ≪≫ baseIso
  have hI : AlgebraicGeometry.IsIntegral (AlgebraicGeometry.ProjectiveSpace n R) :=
    Proj.isIntegral_of_isDomain _ (by
      intro h
      have hX : (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) R) ∈
          MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 1 :=
        (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X R 0)
      have hmem : (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) R) ∈
          HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) := by
        rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
          DirectSum.decompose_of_mem_ne _ hX one_ne_zero]
      rw [h, ← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hmem
      exact MvPolynomial.X_ne_zero 0 hmem)
  have hN : Nonempty (_root_.ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of R))) :=
    ⟨e.hom (Nonempty.some hI.nonempty)⟩
  exact @isIntegral_of_isOpenImmersion _ _ e.inv
    (MorphismProperty.of_isIso @IsOpenImmersion e.inv) hI hN


end

end HodgeAtoms.TwistInvariance


end
