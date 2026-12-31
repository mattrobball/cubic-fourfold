module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_resolution
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

public noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor



/-- Transport the dual-tensor coefficient using the monoidal pullback comparison, the
dual of the inverse coefficient identification, and the given shifted-line map. -/
def dualTensorTransport
    {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (K : C ⥤ D) [K.Monoidal] {A H : C} {A' H' : D}
    (a : K.obj A ≅ A') (h : K.obj H ⟶ H') :
    K.obj ((ihom A).obj (𝟙_ C) ⊗ H) ⟶ (ihom A').obj (𝟙_ D) ⊗ H' :=
  Functor.OplaxMonoidal.δ K _ _ ≫ tensorHom
    (monoidalInternalDualComparison K A ≫ (MonoidalClosed.pre a.inv).app _) h

/-- The dual-tensor transport along an isomorphism `a` and an isomorphism `h` is an
isomorphism, provided the monoidal internal-dual comparison at `A` is an isomorphism
(for example when `A` admits a left dual, by `monoidalInternalDualComparison_isIso`). -/
theorem dualTensorTransport_isIso_of_isIso
    {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (K : C ⥤ D) [K.Monoidal] {A H : C} {A' H' : D}
    (a : K.obj A ≅ A') {h : K.obj H ⟶ H'} [IsIso h]
    [IsIso (monoidalInternalDualComparison K A)] :
    IsIso (dualTensorTransport K a h) := by
  haveI : IsIso (Functor.OplaxMonoidal.δ K ((ihom A).obj (𝟙_ C)) H) := inferInstance
  haveI : IsIso ((MonoidalClosed.pre a.inv).app (𝟙_ D)) := inferInstance
  haveI : IsIso (tensorHom (monoidalInternalDualComparison K A ≫
      (MonoidalClosed.pre a.inv).app (𝟙_ D)) h) :=
    MonoidalCategory.tensor_isIso _ _
  exact inferInstanceAs (IsIso (Functor.OplaxMonoidal.δ K _ _ ≫ tensorHom
    (monoidalInternalDualComparison K A ≫ (MonoidalClosed.pre a.inv).app _) h))





end HodgeAtoms
