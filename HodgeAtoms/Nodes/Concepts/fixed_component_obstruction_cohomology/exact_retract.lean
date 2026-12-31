module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import HodgeAtoms.Nodes.Concepts.classical_fixed_truncGE_homology_transfer
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.retract_homology

public section

open CategoryTheory Limits

namespace HodgeAtoms

universe u v

/-- An invariant arrow whose degree-zero map is presented by a right exact sequence
restricts to an isomorphism in degree zero if its projector kills the relations.
An epimorphism in degree minus one also passes to the retract. -/
theorem homology_retract_of_right_exact
    {C : Type v} [Category.{u} C] [Abelian C] [HasDerivedCategory C]
    {K E L : DerivedCategory C} (ρ : Retract E K) (c : K ⟶ L)
    (hc : (ρ.r ≫ ρ.i) ≫ c = c)
    (hm : Epi ((DerivedCategory.homologyFunctor C (-1)).map c))
    (S : ShortComplex C) (hs : S.Exact) [Epi S.g]
    (w : (DerivedCategory.homologyFunctor C 0).obj K ≅ S.X₂)
    (z : (DerivedCategory.homologyFunctor C 0).obj L ≅ S.X₃)
    (h : (DerivedCategory.homologyFunctor C 0).map c ≫ z.hom = w.hom ≫ S.g)
    (hk : S.f ≫ w.inv ≫ (DerivedCategory.homologyFunctor C 0).map (ρ.r ≫ ρ.i) = 0) :
    IsIso ((DerivedCategory.homologyFunctor C 0).map (ρ.i ≫ c)) ∧
      Epi ((DerivedCategory.homologyFunctor C (-1)).map (ρ.i ≫ c)) := by
  let H := DerivedCategory.homologyFunctor C 0
  have fac : H.map c = w.hom ≫ S.g ≫ z.inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have he : Epi (H.map c) := by rw [fac]; infer_instance
  obtain ⟨l, hl⟩ := hs.desc' (w.inv ≫ H.map (ρ.r ≫ ρ.i)) hk
  have proj : H.map (ρ.r ≫ ρ.i) = H.map c ≫ z.hom ≫ l := by
    rw [← Category.assoc, h, Category.assoc, hl, Iso.hom_inv_id_assoc]
  refine homology_isIso_epi_of_retract_projector ρ c hc he hm ?_
  rw [proj, ← Category.assoc, kernel.condition, zero_comp]

end HodgeAtoms
