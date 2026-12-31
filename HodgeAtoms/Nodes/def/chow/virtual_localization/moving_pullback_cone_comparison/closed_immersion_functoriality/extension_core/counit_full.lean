module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public section
universe w
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack
theorem coneSpecialization_counitFull
    {B C : Type*} [Category* B] [Category* C] [Preadditive B] [Preadditive C] [HasBinaryBiproducts B] [HasBinaryBiproducts C]
    {G : B ⥤ C} {U : C ⥤ B} (adj : G ⊣ U)
    {Y Z : C} {X : B} (i : X ≅ U.obj Y)
    (hy : IsIso (adj.counit.app Y)) (hz : IsIso (adj.counit.app Z)) :
    G.Additive ∧ (∀ W, Function.Bijective (fun m : W ⟶ X => G.map m)) ∧
      (∀ W, Function.Injective (fun m : W ⟶ U.obj Z => G.map m)) := by
  have full (T : B) (P : C) [IsIso (adj.counit.app P)] :
      Function.Bijective (fun t : T ⟶ U.obj P => G.map t) := by
    constructor
    · intro u v h
      apply (adj.homEquiv T P).symm.injective
      simp only [Adjunction.homEquiv_counit, show G.map u = G.map v from h]
    · intro u
      refine ⟨adj.homEquiv T P (u ≫ adj.counit.app P), ?_⟩
      apply (cancel_mono (adj.counit.app P)).mp
      exact (adj.homEquiv T P).symm_apply_apply _
  let := adj.isLeftAdjoint
  refine ⟨?_, fun W => ⟨?_,?_⟩, fun W => (full W Z).1⟩
  · have := preservesBinaryBiproducts_of_preservesBinaryCoproducts G
    exact Functor.additive_of_preservesBinaryBiproducts G
  · intro u v h
    apply (cancel_mono i.hom).mp
    apply (full W Y).1
    simp only [G.map_comp, show G.map u = G.map v from h]
  · intro u
    obtain ⟨v,hv⟩ := (full W Y).2 (u ≫ G.map i.hom)
    exact ⟨v ≫ i.inv, by dsimp only at hv ⊢; rw [G.map_comp,hv,Category.assoc,← G.map_comp,Iso.hom_inv_id,G.map_id,Category.comp_id]⟩
end HodgeAtoms.Stack
