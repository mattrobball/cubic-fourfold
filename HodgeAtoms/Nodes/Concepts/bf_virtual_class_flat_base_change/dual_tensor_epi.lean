module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.orthogonal_epi
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_precomp
import TauCeti.CategoryTheory.Monoidal.Rigid.Braided

public section

open CategoryTheory Limits Pretriangulated MonoidalCategory MonoidalClosed

namespace HodgeAtoms.Stack

/-- For a map of dualizable objects with tensor-connective fibre, the dual
map stays surjective in degree one after a right t-exact functor, provided
its source lies in degrees at most one and the unit in degrees at most zero. -/
theorem dualTensor_homologyEpi
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    [MonoidalCategory (DerivedCategory C)] [BraidedCategory (DerivedCategory C)]
    [MonoidalClosed (DerivedCategory C)]
    (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : ∀ K : DerivedCategory C, K.IsLE 0 → (F.obj K).IsLE 0)
    (hU : (𝟙_ (DerivedCategory C)).IsLE 0)
    (hT : ∀ N : DerivedCategory C, ∃ _ : (tensorRight N).CommShift ℤ, (tensorRight N).IsTriangulated)
    {A X Y X' Y' : DerivedCategory C} [ExactPairing X' X] [ExactPairing Y' Y]
    (u : A ⟶ X) (x : X ⟶ Y) (w : Y ⟶ A⟦(1 : ℤ)⟧)
    (ht : Triangle.mk u x w ∈ distTriang _)
    (hA : ∀ N : DerivedCategory C, N.IsGE 1 → (A ⊗ N).IsGE 1)
    (hY : ((ihom Y).obj (𝟙_ _)).IsLE 1) :
    Epi ((DerivedCategory.homologyFunctor D 1).map (F.map ((pre x).app (𝟙_ _)))) := by
  refine epiHomology_of_precomp_injective F 1 hF _ hY ?_
  intro N hn
  let := BraidedCategory.exactPairing_swap X' X
  let := BraidedCategory.exactPairing_swap Y' Y
  refine dualPrecompInjective (X' := X') (Y' := Y') x N ?_
  obtain ⟨cs, tr⟩ := hT N
  have h := (tensorRight N).map_distinguished _ ht
  intro a b hab
  have hzero : (a - b) ≫ x ▷ N = 0 := by
    rw [Preadditive.sub_comp, sub_eq_zero]
    exact hab
  obtain ⟨l, hl⟩ := Triangle.coyoneda_exact₂ _ h (a - b) hzero
  have hl0 : l = 0 := DerivedCategory.TStructure.t.zero_of_isLE_of_isGE l 0 1
    (by omega) hU (hA N hn)
  exact sub_eq_zero.mp (hl.trans (by rw [hl0, zero_comp]))

end HodgeAtoms.Stack
