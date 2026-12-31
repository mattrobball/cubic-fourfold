module
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open scoped ZeroObject
namespace HodgeAtoms.Stack

/-- On a single shifted module the action at the point is determined by
the induced action on the smoothing conormal in degree minus one. -/
theorem bigJFixed_smoothing_projector {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {L : C} {R : DerivedCategory C}
    (e : R ≅ ((singleFunctor C 0).obj L)⟦(1 : ℤ)⟧)
    (t s : R ⟶ R) (h : (homologyFunctor C (-1)).map t = (homologyFunctor C (-1)).map s) :
    t = s := by
  let J := singleFunctor C (-1)
  let H := homologyFunctor C (-1)
  let a : R ≅ J.obj L := e ≪≫ ((singleFunctors C).shiftIso 1 (-1) 0 (by decide)).app L
  have : (J ⋙ H).IsEquivalence :=
    Functor.isEquivalence_of_iso (singleFunctorCompHomologyFunctorIso C (-1)).symm
  have inj : Function.Injective (fun f : J.obj L ⟶ J.obj L => H.map f) := by
    intro f g hfg
    obtain ⟨f,rfl⟩ := J.map_surjective f
    obtain ⟨g,rfl⟩ := J.map_surjective g
    exact congrArg J.map ((J ⋙ H).map_injective hfg)
  rw [← cancel_epi a.inv,← cancel_mono a.hom]
  apply inj
  change H.map _ = H.map _
  change H.map t = H.map s at h
  rw [H.map_comp,H.map_comp,H.map_comp,H.map_comp,h]

/-- The character retract on shifted smoothing is explicitly the shifted
tensor line at its weight and the shifted zero module at other weights. -/
theorem bigJFixed_smoothing_spectrum {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {I : Type*} [DecidableEq I] (κ : I) {L : C} {R : DerivedCategory C}
    (e : R ≅ ((singleFunctor C 0).obj L)⟦(1 : ℤ)⟧)
    (s : I → (R ⟶ R)) (t : R ⟶ R)
    (ht : (homologyFunctor C (-1)).map t = (homologyFunctor C (-1)).map (s κ))
    (hs : ∀ i, i ≠ κ → IsIso (s κ - s i)) (i : I) :
    ∃ P : Retract (((singleFunctor C 0).obj (if i = κ then L else 0))⟦(1 : ℤ)⟧) R,
      P.r ≫ P.i = (if i = κ then 𝟙 R else 0) ∧
      P.i ≫ (t - s i) = 0 ∧ (t - s i) ≫ P.r = 0 ∧ IsIso (t - s i + P.r ≫ P.i) := by
  rw [bigJFixed_smoothing_projector e t (s κ) ht]
  by_cases h : i = κ
  · subst i
    rw [ite_eq_left (rfl : κ = κ),ite_eq_left (rfl : κ = κ),sub_self]
    exact ⟨⟨e.inv,e.hom,e.inv_hom_id⟩,e.hom_inv_id,comp_zero,zero_comp,by
      change IsIso (0 + e.hom ≫ e.inv)
      rw [zero_add,e.hom_inv_id]
      infer_instance⟩
  · rw [ite_eq_right h,ite_eq_right h]
    have hz := (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_isZero
      ((singleFunctor C 0).map_isZero (isZero_zero C))
    refine ⟨⟨0,0,(hz.eq_of_src _ _)⟩,zero_comp,zero_comp,comp_zero,?_⟩
    change IsIso (s κ - s i + (0 : R ⟶ ((singleFunctor C 0).obj 0)⟦(1 : ℤ)⟧) ≫ 0)
    rw [zero_comp,add_zero]
    exact hs i h

end HodgeAtoms.Stack
