module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.adjust_cone
public section
open CategoryTheory Limits CochainComplex DerivedCategory HomologicalComplex
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_adjustConeChain {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {K L : CochainComplex B ℤ} [K.IsStrictlyLE 0]
    (f : K ⟶ L) [IsIso (f.f 0)] {P C I J : B} (g : L.X (-1) ⟶ P)
    (hg : ∀ i, (ComplexShape.up ℤ).Rel i (-1) → L.d i (-1) ≫ g = 0)
    (i : I ⟶ J) (q : J ⟶ C) (l : P ⟶ C) :
    let S := CochainComplex.singleFunctor B (-1)
    let u := mkHomToSingle g hg
    let e := singleFunctorIsoCompQ B (-1)
    ∀ (a : K ⟶ S.obj I) (b : L ⟶ S.obj J)
      (H : Homotopy (f ≫ b) (a ≫ S.map i))
      (w : f ≫ u = 0) (w' : S.map i ≫ S.map q = 0),
      Q.map (mappingCone.descShortComplex (ShortComplex.mk f u w)) ≫ (e.app P).inv ≫
        (DerivedCategory.singleFunctor B (-1)).map l =
      Q.map (mappingCone.mapOfHomotopy H) ≫
        Q.map (mappingCone.descShortComplex (ShortComplex.mk (S.map i) (S.map q) w')) ≫
          (e.app C).inv →
      ∃ b' : L ⟶ S.obj J, Nonempty (Homotopy b' b) ∧ f ≫ b' = a ≫ S.map i ∧
        b' ≫ S.map q = u ≫ S.map l := by
  intro S u e a b H w w' he
  obtain ⟨h,hf,hq⟩ := coneSpecialization_adjustCone f g hg i q l a b H w w' he
  let E := singleObjXSelf (ComplexShape.up ℤ) (-1) J
  let T := S.obj J
  let s : ∀ m n : ℤ, L.X m ⟶ T.X n := fun m n =>
    if hm : m = 0 then
      if hn : n = -1 then eqToHom (congrArg L.X hm) ≫ (-h) ≫ E.inv ≫ eqToHom (congrArg T.X hn.symm)
      else 0
    else 0
  have hs : Homotopy (Homotopy.nullHomotopicMap s) 0 := by
    apply Homotopy.nullHomotopy
    intro m n hmn
    dsimp [s]
    split_ifs with hm hn
    · subst m n
      exact (hmn (by decide)).elim
    all_goals rfl
  let b' := b + Homotopy.nullHomotopicMap s
  have hb : b'.f (-1) ≫ E.hom = b.f (-1) ≫ E.hom - L.d (-1) 0 ≫ h := by
    dsimp only [b', HomologicalComplex.add_f_apply]
    rw [Preadditive.add_comp]
    change _ + (dNext (-1) s + prevD (-1) s) ≫ E.hom = _
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-2) (-1) by decide)]
    have h₀ : s (-1) (-2) = 0 := by simp [s]
    have h₁ : s 0 (-1) = (-h) ≫ E.inv := by simp [s]
    rw [h₀,h₁,zero_comp,add_zero,Category.assoc,Category.assoc,Iso.inv_hom_id,
      Category.comp_id,Preadditive.comp_neg,sub_eq_add_neg]
  have ext {M : CochainComplex B ℤ} {Z : B} {r t : M ⟶ S.obj Z}
      (hr : r.f (-1) ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) Z).hom =
        t.f (-1) ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) Z).hom) : r = t := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    by_cases hn : n = -1
    · subst n
      exact (cancel_mono _).mp hr
    exact (isZero_single_obj_X (ComplexShape.up ℤ) (-1) Z n hn).eq_of_tgt _ _
  refine ⟨b',⟨?_⟩,ext ?_,ext ?_⟩
  · exact ((Homotopy.refl b).add hs).trans (Homotopy.ofEq (add_zero b))
  · rw [HomologicalComplex.comp_f,Category.assoc,hb,hf]
    simp [S, CochainComplex.singleFunctor,single_map_f_self]
  · rw [← hb] at hq
    simpa [S,E,u,CochainComplex.singleFunctor,single_map_f_self,mkHomToSingle_f] using hq

end HodgeAtoms
