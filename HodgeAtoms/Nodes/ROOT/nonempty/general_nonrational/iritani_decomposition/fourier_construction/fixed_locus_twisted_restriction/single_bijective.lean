module
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lift_section

public section
open CategoryTheory
namespace HodgeAtoms

/-- Degree-zero homology identifies the maps between any two objects
isomorphic to single complexes in degree zero. -/
theorem bigJFixed_single_bijective {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {U V : C} {X Y : DerivedCategory C}
    (e : X ≅ (DerivedCategory.singleFunctor C 0).obj U)
    (f : Y ≅ (DerivedCategory.singleFunctor C 0).obj V) :
    Function.Bijective (fun a : X ⟶ Y => (DerivedCategory.homologyFunctor C 0).map a) := by
  let H := DerivedCategory.homologyFunctor C 0
  constructor
  · intro a b h
    change H.map a = H.map b at h
    rw [← cancel_epi e.inv, ← cancel_mono f.hom]
    apply (bigJFixed_singleH0 U V).1
    change H.map _ = H.map _
    rw [H.map_comp, H.map_comp, H.map_comp, H.map_comp, h]
  · intro a
    obtain ⟨b,hb⟩ := (bigJFixed_singleH0 U V).2 (H.map e.inv ≫ a ≫ H.map f.hom)
    change H.map b = _ at hb
    refine ⟨e.hom ≫ b ≫ f.inv, ?_⟩
    change H.map _ = a
    rw [H.map_comp, H.map_comp, hb, Category.assoc (H.map e.inv), ← Category.assoc (H.map e.hom), ← H.map_comp, e.hom_inv_id, H.map_id,
      Category.id_comp, Category.assoc, ← H.map_comp, f.hom_inv_id, H.map_id, Category.comp_id]

end HodgeAtoms
