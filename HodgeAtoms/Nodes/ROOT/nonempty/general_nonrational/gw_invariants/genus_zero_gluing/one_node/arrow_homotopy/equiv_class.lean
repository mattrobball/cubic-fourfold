module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.compatible_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.is_two_cartesian_with_cell_of_is_fiberwise_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_algebraic_stack_of_fiberwiseEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.etale_smooth_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- A stack over a field that maps to a smooth stack by a fibrewise equivalence is smooth of the same
dimension. -/
theorem smoothAlgebraicStackOfDimension_of_isFiberwiseEquiv {C B : StackOver S} {b b' : ℤ}
    (hB : SmoothAlgebraicStackOfDimension B b) (f : StackOver.Hom C B) (hf : f.left.IsFiberwiseEquiv)
    (h : b = b') : SmoothAlgebraicStackOfDimension C b' := by
  subst h
  exact smoothAlgebraicStackOfDimension_of_representableEtale f.left ⟨eqToIso (Over.w f)⟩
    (isRepresentableEtale_of_isFiberwiseEquiv f.left hf) (isAlgebraicStack_of_fiberwiseEquiv f.left hf hB.1) hB

/-- Flat pullback of rational Chow classes along a fibrewise equivalence is injective. -/
theorem rationalChowFlatPullback_injective_of_isFiberwiseEquiv {Q X : StackOver S}
    (hQ : IsSeparatedDMFiniteType Q) (hX : IsSeparatedDMFiniteType X) (s : StackOver.Hom Q X)
    (hs : s.left.IsFiberwiseEquiv) (flat : IsFlatMorphismDMStacks s.left)
    (pure : IsPureRelativeDimensionDMStacks s.left 0) (k : ℤ) :
    Function.Injective (rationalChowFlatPullback hQ hX s flat 0 pure k) := by
  intro x y h
  have hp := (equiv_isProper_flat_pureDimensionZero hQ hX s hs).1
  rw [← chowProperPushforward_flatPullback_of_equiv hQ hX s hs hp flat pure k x, h,
    chowProperPushforward_flatPullback_of_equiv hQ hX s hs hp flat pure k y]

/-- Let `s : Q ⟶ X` and `f : C ⟶ B` be fibrewise equivalences and let `G` over `Q ⟶ C` be a pullback of
the obstruction theory `D` over `X ⟶ B`. A class of `X` whose pullback to `Q` is the virtual class of `G` is
the virtual class of `D`. -/
theorem virtualClass_eq_of_equiv {X B Q C : StackOver S} {b b' : ℤ} {r₁ r₀ s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hQ : IsSeparatedDMFiniteType Q)
    (hB : SmoothAlgebraicStackOfDimension B b) (hC : SmoothAlgebraicStackOfDimension C b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom Q C) (s : StackOver.Hom Q X) (f : StackOver.Hom C B)
    (hs : s.left.IsFiberwiseEquiv) (hf : f.left.IsFiberwiseEquiv)
    (flat : IsFlatMorphismDMStacks s.left) (pure : IsPureRelativeDimensionDMStacks s.left 0)
    (e : (s.left ≫ p.left : Q.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ f.left)
    (D : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (G : RelativePerfectObstructionTheory p'.left hQ.1 hC.1)
    (compat : D.IsBaseChangeCompatible G s.left f.left e)
    (V : BehrendFantechiConeWitness (E := D) hX hB p s₁ s₀)
    (W : BehrendFantechiConeWitness (E := G) hQ hC p' r₁ r₀)
    (hb : b + ((0 : ℕ) : ℤ) = b') (hd : (s₀ : ℤ) - s₁ = (r₀ : ℤ) - r₁)
    (α : rationalChowGroup X.X (b + s₀ - s₁))
    (h : rationalChowReindex (show b + (s₀ : ℤ) - s₁ + ((0 : ℕ) : ℤ) = b' + r₀ - r₁ by omega)
      (rationalChowFlatPullback hQ hX s flat 0 pure _ α) = behrendFantechiVirtualClass hQ hC p' G W) :
    α = behrendFantechiVirtualClass hX hB p D V := by
  obtain ⟨sq, apex, first, second, comm⟩ :=
    (HodgeAtoms.isTwoCartesianWithCell_of_isFiberwiseEquiv (i := p.left) (f := f.left) (g := s.left)
      (i' := p'.left) (c := e) hs hf).exists_square
  have v := behrendFantechiVirtualClass_eq_flatPullback_of_compatible_square hX hQ hB hC p p' s f e
    sq apex first second comm
    (isRepresentableFlat_of_isRepresentableEtale (isRepresentableEtale_of_isFiberwiseEquiv f.left hf))
    flat pure hb D G compat V W hd
  apply rationalChowFlatPullback_injective_of_isFiberwiseEquiv hQ hX s hs flat pure
  have u := congrArg (rationalChowReindex
    (show b' + (r₀ : ℤ) - r₁ = b + (s₀ : ℤ) - s₁ + ((0 : ℕ) : ℤ) by omega)) (h.trans v.symm)
  rw [rationalChowReindex_trans, rationalChowReindex_trans] at u
  exact u

end HodgeAtoms.Stack
