module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data_public.complexFiberComponents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)



end HodgeAtoms

end

/-! The fiber curve, its normalization along generic points, explicit projective-line
parametrizations of its components. Definition bodies below are not exposed:
other files use the stated lemmas. -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)






/-- The fiber family of explicit parametrizations `p`: for each component, the composite of the
given isomorphism of `P^1` with the normalized component, the inclusion into the normalization,
the normalization map to the fiber curve, and the map of the fiber curve to `Y`. -/
noncomputable def complexFiberFamilyOf (Y : Over B) {S : Over B} (n : ℕ)
    (ξ : Stack.MarkedMapObject Y.hom S.hom n) (s : ComplexPoint S)
    (p : ComplexFiberParametrization Y n ξ s) (v : complexFiberComponents Y n ξ s) :
    P ⟶ Y :=
  let η := (Stack.markedMapPull Y.hom n s).obj ξ
  let C := Over.mk η.of.obj.curve.toBase
  let f : C ⟶ Y := Over.homMk (η.of.obj.map ≫ pullback.fst Y.hom (𝟙 B)) (by
    rw [Category.assoc, pullback.condition, Category.comp_id]
    exact η.of.obj.w)
  let ν : P ⟶ C := Over.homMk ((p.iso v).hom ≫
      ((pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
        (p.component v)).ι ≫
      (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.fromNormalization) (by
    change _ ≫ pullback.snd ξ.of.obj.curve.toBase s.left = ProjectiveSpace.toBase (Fin 2) B
    exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).trans (p.iso_over v))
  ν ≫ f

/-- The underlying morphism of schemes of a member of the fiber family of explicit
parametrizations. -/
theorem complexFiberFamilyOf_left (Y : Over B) {S : Over B} (n : ℕ)
    (ξ : Stack.MarkedMapObject Y.hom S.hom n) (s : ComplexPoint S)
    (p : ComplexFiberParametrization Y n ξ s) (v : complexFiberComponents Y n ξ s) :
    (complexFiberFamilyOf Y n ξ s p v).left =
      (p.iso v).hom ≫
        ((pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
          (p.component v)).ι ≫
        (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.fromNormalization ≫
        ((Stack.markedMapPull Y.hom n s).obj ξ).of.obj.map ≫ pullback.fst Y.hom (𝟙 B) := by
  simp only [complexFiberFamilyOf, Over.comp_left, Over.homMk_left]
  exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))



end HodgeAtoms
