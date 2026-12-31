module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_resolution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.Algebra.Homology.Monoidal.Braiding
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.Sites.CommRingCat

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false






set_option quotPrecheck false in
local notation "Rs[" f "]" =>
  Stacks.Duality.derivedPushforward f

local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]
local notation "Es[" C "," p "]" => Functor.obj Rs[p] As[C,p]


-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.



open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)

/-- The trace is fixed by its projective normalizations, its base-change squares over compact
quasi-separated bases and its restrictions to the affine opens of any base. -/
def IsNormalizedSchemeTraceFamily (tr : SchemeNodalTraceFamily.{u}) : Prop :=
      (∀ {C T C' T' : Scheme.{u}} (p : C ⟶ T) [CompactSpace T] [CompactSpace C]
          [QuasiSeparatedSpace T] [QuasiSeparatedSpace C] [PrestableFamily p]
          (g : T' ⟶ T) (k : C' ⟶ C) (r : C' ⟶ T') (sq : IsPullback k r p g)
          [CompactSpace T'] [QuasiSeparatedSpace T'],
        SchemeNodalTraceBaseChangeSquare tr sq) ∧
      (∀ {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
          (basis : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
          {C : Scheme.{u}} (q : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily q]
          (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
          (hi : i ≫ projToSpec R M = q)
          (τ : Es[C,q] ⟶ Scheme.Modules.derivedStructureSheaf _),
        IsProjectiveNodalTrace c basis q i hi τ ↔ τ = tr.trace q) ∧
      (∀ {C T C' T' : Scheme.{u}} (p : C ⟶ T) [PrestableFamily p] (g : T' ⟶ T)
          [IsOpenImmersion g] [IsAffine T'] (k : C' ⟶ C) (r : C' ⟶ T')
          (sq : IsPullback k r p g), SchemeNodalTraceBaseChangeSquare tr sq)

































end HodgeAtoms
