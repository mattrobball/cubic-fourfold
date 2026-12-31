module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import HodgeAtoms.Nodes.«def».stack_layer.base_hom_property
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.Order.Ring.Idempotent
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Topology.Algebra.Group.ZPow
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Sheaves.Presheaf

@[expose] public section
namespace HodgeAtoms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

universe u

/-- For a morphism of small ringed topoi, the derived-to-degreewise pullback comparison
is invertible on a complex concentrated in degrees `-1` and `0` with finite locally free terms. -/
@[blueprint "local_presentation_restriction_cochain_comparison_iso"]
theorem localPresentation_restriction_cochain_comparison_iso
    {C D : Type u} [SmallCategory.{u} C] [SmallCategory.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (R : Sheaf J CommRingCat.{u}) (S : Sheaf K CommRingCat.{u})
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf S))]
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    (hPz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P.X n))
    (hPf : ∀ n : ℤ, n = -1 ∨ n = 0 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (P.X n)) :
    IsIso ((CategoryTheory.Sheaf.ringedToposPullbackCochainComparison R S φ).app P) := by
  have hflat : ∀ n, Flat.{u} R (P.X n) := by
    intro n
    by_cases hn1 : n = -1
    · exact CategoryTheory.Sheaf.isFiniteLocallyFree_flat R (P.X n) (hPf n (Or.inl hn1))
    · by_cases hn0 : n = 0
      · exact CategoryTheory.Sheaf.isFiniteLocallyFree_flat R (P.X n) (hPf n (Or.inr hn0))
      · exact CategoryTheory.Sheaf.isZero_flat R (P.X n) (hPz n hn1 hn0)
  refine CategoryTheory.Sheaf.cochainComparison_isIso_of_flat_kflat R S φ P hflat ?_
  have hge : P.IsStrictlyGE (-1) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact hPz i (by omega) (by omega)
  have hle : P.IsStrictlyLE 0 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact hPz i (by omega) (by omega)
  have hfl : ∀ i, PreservesFiniteLimits (MonoidalCategory.tensorLeft (P.X i)) :=
    fun i => (hflat i).1
  letI := hge
  letI := hle
  letI := hfl
  exact CochainComplex.isKFlat_of_bounded_flat P (-1) 0

end HodgeAtoms
