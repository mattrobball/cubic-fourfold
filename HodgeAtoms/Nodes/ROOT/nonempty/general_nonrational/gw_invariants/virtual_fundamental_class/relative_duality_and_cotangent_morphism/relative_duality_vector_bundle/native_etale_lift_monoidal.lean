module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_resolution
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.UniformSpace.UniformEmbedding
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.RingTheory.TensorProduct.IsDomain

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1


/-- Lift an `R`-linear map out of a tensor product along `ULift`. -/
def uliftTensorMap.{u, v} {R : Type u} [CommRing R]
    {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : TensorProduct R M N →ₗ[R] P) :
    letI : Module (ULift.{v} R) (ULift.{v} M) := Module.compHom _ ULift.ringEquiv.toRingHom
    letI : Module (ULift.{v} R) (ULift.{v} N) := Module.compHom _ ULift.ringEquiv.toRingHom
    letI : Module (ULift.{v} R) (ULift.{v} P) := Module.compHom _ ULift.ringEquiv.toRingHom
    TensorProduct (ULift.{v} R) (ULift.{v} M) (ULift.{v} N) →ₗ[ULift.{v} R] ULift.{v} P := by
  letI : Module (ULift.{v} R) (ULift.{v} M) := Module.compHom _ ULift.ringEquiv.toRingHom
  letI : Module (ULift.{v} R) (ULift.{v} N) := Module.compHom _ ULift.ringEquiv.toRingHom
  letI : Module (ULift.{v} R) (ULift.{v} P) := Module.compHom _ ULift.ringEquiv.toRingHom
  refine TensorProduct.lift (LinearMap.mk₂ (ULift.{v} R)
    (fun x y => ULift.up (f (x.down ⊗ₜ[R] y.down))) ?_ ?_ ?_ ?_)
  · intro x₁ x₂ y
    apply congrArg ULift.up
    change f ((x₁.down + x₂.down) ⊗ₜ[R] y.down) = f (x₁.down ⊗ₜ[R] y.down) + f (x₂.down ⊗ₜ[R] y.down)
    rw [TensorProduct.add_tmul, map_add]
  · intro r x y
    apply congrArg ULift.up
    change f ((r.down • x.down) ⊗ₜ[R] y.down) = r.down • f (x.down ⊗ₜ[R] y.down)
    rw [← TensorProduct.smul_tmul', map_smul]
  · intro x y₁ y₂
    apply congrArg ULift.up
    change f (x.down ⊗ₜ[R] (y₁.down + y₂.down)) = f (x.down ⊗ₜ[R] y₁.down) + f (x.down ⊗ₜ[R] y₂.down)
    rw [TensorProduct.tmul_add, map_add]
  · intro r x y
    apply congrArg ULift.up
    change f (x.down ⊗ₜ[R] (r.down • y.down)) = r.down • f (x.down ⊗ₜ[R] y.down)
    rw [TensorProduct.tmul_smul, map_smul]









end HodgeAtoms
