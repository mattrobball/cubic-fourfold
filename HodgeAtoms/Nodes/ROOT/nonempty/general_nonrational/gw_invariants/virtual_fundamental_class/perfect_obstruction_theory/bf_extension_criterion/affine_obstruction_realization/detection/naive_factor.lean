module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import StacksFrontier.AlgebraicGeometry.Perfect.PseudoCoherentHocolim

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Only the part in degrees at least minus one contributes to degree-one classes. -/
public theorem degreeOne_factor_of_homology_iso
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {X Y : DerivedCategory C} (f : X ⟶ Y)
    (hf : ∀ i : ℤ, -1 ≤ i → IsIso ((DerivedCategory.homologyFunctor C i).map f))
    (M : C) (ξ : X ⟶ ((DerivedCategory.singleFunctor C 0).obj M)⟦(1 : ℤ)⟧) :
    ∃ η : Y ⟶ ((DerivedCategory.singleFunctor C 0).obj M)⟦(1 : ℤ)⟧, f ≫ η = ξ := by
  let t := DerivedCategory.TStructure.t (C := C)
  have := t.isGE_shift ((DerivedCategory.singleFunctor C 0).obj M) 0 1 (-1) (by decide)
  have : IsIso ((t.truncGE (-1)).map f) :=
    (Stacks.PseudoCoherentHocolim.isIso_truncGE_map_iff f (-1)).mpr hf
  refine ⟨(t.truncGEπ (-1)).app Y ≫ inv ((t.truncGE (-1)).map f) ≫ t.descTruncGE ξ (-1), ?_⟩
  have hn : f ≫ (t.truncGEπ (-1)).app Y =
      (t.truncGEπ (-1)).app X ≫ (t.truncGE (-1)).map f :=
    (t.truncGEπ (-1)).naturality f
  rw [← Category.assoc, hn,
    Category.assoc, IsIso.hom_inv_id_assoc, t.π_descTruncGE]

end HodgeAtoms.Stack
