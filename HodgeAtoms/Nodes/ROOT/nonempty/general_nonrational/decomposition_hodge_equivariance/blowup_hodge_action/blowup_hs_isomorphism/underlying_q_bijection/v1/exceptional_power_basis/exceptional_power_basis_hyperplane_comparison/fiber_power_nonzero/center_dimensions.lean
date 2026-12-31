module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.KrullDimension
public import TauCeti.Topology.PureDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.smooth_center_codimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.relative_dimension_d_pure_affine_charts.nonempty_affine_opens_pure_dimension_d_public.irreducible_pure_dimensional_of_topologicalKrullDim

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- For an integral closed center of relative dimension `n - r` in an integral projective scheme
smooth of relative dimension `n` over the complex numbers, both schemes are pure-dimensional, and
every point of codimension `m` in the center has codimension `m + r` in the ambient scheme. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.center_dimensions"]
theorem smooth_center_pure_dimensions_and_codimension
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [SmoothOfRelativeDimension n fX] [IsProjective fX]
    (I : X.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)] (hrn : r ≤ n) :
    TauCeti.IsPureDimensional (n - r + r) X ∧
    TauCeti.IsPureDimensional (n - r) I.subscheme ∧
    ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z) := by
  have hSX : Smooth fX := SmoothOfRelativeDimension.smooth n fX
  have hSZ : Smooth (I.subschemeι ≫ fX) := SmoothOfRelativeDimension.smooth (n - r) _
  have hXdim : topologicalKrullDim X = (n : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension fX
  have hZdim : topologicalKrullDim I.subscheme = ((n - r : ℕ) : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (I.subschemeι ≫ fX)
  have hIrrX : IrreducibleSpace X :=
    ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced X).mp ‹AlgebraicGeometry.IsIntegral X›).1
  have hIrrZ : IrreducibleSpace I.subscheme :=
    ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced I.subscheme).mp
      ‹AlgebraicGeometry.IsIntegral I.subscheme›).1
  refine ⟨?_, irreducible_pure_dimensional_of_topologicalKrullDim I.subscheme (n - r) hIrrZ hZdim,
    ?_⟩
  · rw [Nat.sub_add_cancel hrn]
    exact irreducible_pure_dimensional_of_topologicalKrullDim X n hIrrX hXdim
  letI : X.Over (Spec (CommRingCat.of ℂ)) := ⟨fX⟩
  let Xover : Over (Spec (.of ℂ)) := Over.mk fX
  have : IrreducibleSpace Xover.left := hIrrX
  have : ConnectedSpace Xover.left := IrreducibleSpace.connectedSpace Xover.left
  have : Smooth Xover.hom := hSX
  have : Smooth (I.subschemeι ≫ Xover.hom) := hSZ
  obtain ⟨r₀, hr₀, hcodim₀⟩ := HodgeAtoms.exists_codimension_of_smooth Xover I
  let η : I.subscheme := genericPoint I.subscheme
  have hHeight : topologicalKrullDim I.subscheme =
      (Order.height (I.subschemeι η) : WithBot ℕ∞) :=
    HodgeAtoms.topologicalKrullDim_eq_height_of_isClosedImmersion I.subschemeι
  have hheight : (Order.height (I.subschemeι η) : WithBot ℕ∞) =
      ((n - r : ℕ) : WithBot ℕ∞) := hHeight.symm.trans hZdim
  have hr₀η : (r₀ : ℕ∞) = Order.coheight (I.subschemeι η) := by
    simpa [η] using hr₀
  have : LocallyOfFiniteType (X ↘ Spec (CommRingCat.of ℂ)) := by
    change LocallyOfFiniteType fX
    infer_instance
  have hsum : ((r₀ : ℕ∞) : WithBot ℕ∞) +
      ((n - r : ℕ) : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
    simpa only [← hr₀η, hheight, hXdim] using
      (TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ
        (I.subschemeι η))
  have hsumENat : (r₀ : ℕ∞) + ((n - r : ℕ) : ℕ∞) = (n : ℕ∞) :=
    WithBot.coe_injective hsum
  have hsumCast : ((r₀ + (n - r) : ℕ) : ℕ∞) = (n : ℕ∞) := by
    simpa only [Nat.cast_add] using hsumENat
  have hsumNat : r₀ + (n - r) = n := WithTop.coe_injective hsumCast
  have hr₀r : r₀ = r := by omega
  simpa only [hr₀r] using hcodim₀

end HodgeAtoms
