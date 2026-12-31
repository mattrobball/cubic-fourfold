module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_bijective
public section

open CategoryTheory

namespace HodgeAtoms.Stack


open CategoryTheory.Limits
/-- Lift all moving spectral retracts and absent weight tests through degree zero homology. -/
theorem bigJFixed_spectral_single {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {U : C} {X : DerivedCategory C}
    (e : X ≅ (DerivedCategory.singleFunctor C 0).obj U)
    {B J : Type*} [Zero B] (a : J → B) (V : J → C)
    (d : B → (X ⟶ X)) :
    let H := DerivedCategory.homologyFunctor C 0
    ((∀ j, ∃ P : Retract (V j) (H.obj X), bigJFixed_spectral_retract (H.map (d (a j))) P) ∧
      ∀ b, b ≠ 0 → b ∉ Set.range a → IsIso (H.map (d b))) →
    (∀ j, ∃ P : Retract ((DerivedCategory.singleFunctor C 0).obj (V j)) X,
      bigJFixed_spectral_retract (d (a j)) P) ∧
      ∀ b, b ≠ 0 → b ∉ Set.range a → IsIso (d b) := by
  intro H h
  have lift (r : X ⟶ X) (hr : IsIso (H.map r)) : IsIso r := by
    obtain ⟨k,hk⟩ := (bigJFixed_single_bijective e e).2 (inv (H.map r))
    change H.map k = _ at hk
    refine ⟨k, (bigJFixed_single_bijective e e).1 ?_, (bigJFixed_single_bijective e e).1 ?_⟩
    · change H.map _ = H.map _
      rw [H.map_comp, H.map_id, hk, IsIso.hom_inv_id]
    · change H.map _ = H.map _
      rw [H.map_comp, H.map_id, hk, IsIso.inv_hom_id]
  refine ⟨fun j => ?_,fun b hb hba => lift _ (h.2 b hb hba)⟩
  obtain ⟨P,hp⟩ := h.1 j
  obtain ⟨hi,hr,hu⟩ := (bigJFixed_spectral_retract_iff ..).mp hp
  let f := Iso.refl ((DerivedCategory.singleFunctor C 0).obj (V j))
  let k := (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app (V j)
  obtain ⟨i,ei⟩ := (bigJFixed_single_bijective f e).2 (k.hom ≫ P.i)
  obtain ⟨r,er⟩ := (bigJFixed_single_bijective e f).2 (P.r ≫ k.inv)
  change H.map i = _ at ei
  change H.map r = _ at er
  have ir : i ≫ r = 𝟙 _ := by
    apply (bigJFixed_single_bijective f f).1
    change H.map _ = H.map _
    rw [H.map_comp,ei,er,Category.assoc,← Category.assoc P.i,P.retract,Category.id_comp,
      Iso.hom_inv_id,H.map_id]
  refine ⟨⟨i,r,ir⟩,(bigJFixed_spectral_retract_iff ..).mpr ⟨?_,?_,?_⟩⟩
  · apply (bigJFixed_single_bijective f e).1
    change H.map (i ≫ _) = H.map _
    rw [H.map_comp,ei,Category.assoc,hi,comp_zero,H.map_zero]
  · apply (bigJFixed_single_bijective e f).1
    change H.map (_ ≫ r) = H.map _
    rw [H.map_comp,er,← Category.assoc,hr,zero_comp,H.map_zero]
  · apply lift
    change IsIso (H.map (_ + r ≫ i))
    rw [H.map_add,H.map_comp,ei,er,Category.assoc,Iso.inv_hom_id_assoc]
    exact hu
end HodgeAtoms.Stack
