module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.Topology.KrullDimension
import StacksFrontier.AlgebraicGeometry.Spaces.DimensionZeroOverFieldSpecialization
import StacksFrontier.Topology.Dimension.KrullSupplement

public section

open CategoryTheory AlgebraicGeometry Order

namespace HodgeAtoms.Stack

universe u

/-- A nonempty scheme over the spectrum of a field, locally of finite type
over that field, whose residue field at every point is algebraic over the
residue field at the image point, has topological Krull dimension zero:
transcendence degree drops strictly along a nontrivial specialization over
a field, and here it is zero at both points, so there is no nontrivial
specialization. Step of `flat_proper_atlas_fibre_zero_dim_of_generic`. -/
@[blueprint "scheme_topologicalKrullDim_zero_of_residue_algebraic"]
theorem schemeTopologicalKrullDimZeroOfResidueAlgebraic {F : Type u} [Field F]
    {T : Scheme.{u}} (π : T ⟶ Spec (CommRingCat.of F))
    (hπ : LocallyOfFiniteType π)
    (halg : ∀ t : T, letI := (π.residueFieldMap t).hom.toAlgebra;
      Algebra.IsAlgebraic ((Spec (CommRingCat.of F)).residueField (π t))
        (T.residueField t))
    (hne : Nonempty T) :
    topologicalKrullDim ↥T = 0 := by
  have hspec : ∀ a b : T, a ⤳ b → a = b := by
    intro a b hab
    letI := (π.residueFieldMap a).hom.toAlgebra
    letI := (π.residueFieldMap b).hom.toAlgebra
    have ha := halg a
    have hb := halg b
    have ha0 : Algebra.trdeg ((Spec (CommRingCat.of F)).residueField (π a))
        (T.residueField a) = 0 := trdeg_eq_zero_iff.mpr ha
    have hb0 : Algebra.trdeg ((Spec (CommRingCat.of F)).residueField (π b))
        (T.residueField b) = 0 := trdeg_eq_zero_iff.mpr hb
    refine Stacks.AlgebraicGeometry.eq_of_specializes_of_trdeg_eq π hπ hab ?_
    show Cardinal.toENat (Algebra.trdeg ((Spec (CommRingCat.of F)).residueField (π a))
        (T.residueField a)) =
      Cardinal.toENat (Algebra.trdeg ((Spec (CommRingCat.of F)).residueField (π b))
        (T.residueField b))
    rw [ha0, hb0]
  have hle : topologicalKrullDim ↥T ≤ 0 :=
    Stacks.topologicalKrullDim_le_zero_of_specializes_imp_eq hspec
  haveI := hne
  exact le_antisymm hle Stacks.topologicalKrullDim_nonneg

end HodgeAtoms.Stack
