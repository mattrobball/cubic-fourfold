module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_lift
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

/-- A restriction epi cancels against targets in the same fully faithful image. -/
theorem bigJFixed_piece_cancel {A C : Type*} [Category* A] [Category* C]
    (G : A ⥤ C) [G.Full] [G.Faithful] {M N W : A} {X Y Z : C}
    {a : M ⟶ N} [Epi a] (i : G.obj M ≅ X) (j : G.obj N ≅ Y) (k : G.obj W ≅ Z)
    {u : X ⟶ Y} (hu : G.map a ≫ j.hom = i.hom ≫ u)
    (f g : Y ⟶ Z) (h : u ≫ f = u ≫ g) : f = g := by
  let b := G.preimage (j.hom ≫ f ≫ k.inv)
  let c := G.preimage (j.hom ≫ g ≫ k.inv)
  have eq : b = c := by
    apply (cancel_epi a).mp
    apply G.map_injective
    simp only [b,c,Functor.map_comp,Functor.map_preimage,reassoc_of% hu,reassoc_of% h]
  have e := congrArg G.map eq
  simpa only [b,c,Functor.map_preimage,cancel_epi,cancel_mono] using e

/-- The translated node and the curve coefficient lie in the heart before pushforward. -/
theorem bigJFixed_boundary_heart {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {M W : A} {X Z : DerivedCategory A}
    (i : (DerivedCategory.singleFunctor A 0).obj M ≅ X)
    (k : (DerivedCategory.singleFunctor A 0).obj W ≅ Z)
    (f : X⟦(1 : ℤ)⟧ ⟶ Z) : f = 0 := by
  let t := DerivedCategory.TStructure.t (C := A)
  rw [← cancel_epi ((shiftFunctor _ (1 : ℤ)).mapIso i).hom, ← cancel_mono k.inv,
    comp_zero,zero_comp]
  exact t.zero_of_isLE_of_isGE _ (-1) 0 (by decide)
    (t.isLE_shift _ 0 1 (-1) (by decide)) (by infer_instance)

end HodgeAtoms.Stack
