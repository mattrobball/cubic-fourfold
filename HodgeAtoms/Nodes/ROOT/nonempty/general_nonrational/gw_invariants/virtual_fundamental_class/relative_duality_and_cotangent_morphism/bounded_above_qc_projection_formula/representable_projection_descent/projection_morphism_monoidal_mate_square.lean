module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

@[expose] public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms.Stack

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- The projection morphisms of two adjunctions `Lf ⊣ Rf` and `Lq ⊣ Rq` between monoidal
categories are compatible with the mate of a monoidal natural isomorphism
`Lg ⋙ Lq ≅ Lf ⋙ Lp`. -/
@[blueprint "projection_morphism_monoidal_mate_square"]
theorem projectionMorphismMonoidalMateSquare
    {𝒮 : Type u₁} {𝒳 : Type u₂} {𝒯 : Type u₃} {𝒲 : Type u₄}
    [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] [Category.{v₃} 𝒯] [Category.{v₄} 𝒲]
    [MonoidalCategory 𝒮] [MonoidalCategory 𝒳] [MonoidalCategory 𝒯] [MonoidalCategory 𝒲]
    (Lf : 𝒮 ⥤ 𝒳) (Rf : 𝒳 ⥤ 𝒮) (Lg : 𝒮 ⥤ 𝒯) (Lp : 𝒳 ⥤ 𝒲) (Lq : 𝒯 ⥤ 𝒲) (Rq : 𝒲 ⥤ 𝒯)
    [Lf.Monoidal] [Lg.Monoidal] [Lp.Monoidal] [Lq.Monoidal]
    (af : Lf ⊣ Rf) (aq : Lq ⊣ Rq)
    (θ : Lg ⋙ Lq ≅ Lf ⋙ Lp) [NatTrans.IsMonoidal θ.hom] (A : 𝒳) (K : 𝒮) :
    Lg.map (af.homEquiv _ _ ((Functor.Monoidal.μIso Lf (Rf.obj A) K).inv ≫
        tensorHom (af.counit.app A) (𝟙 (Lf.obj K)))) ≫
      (mateEquiv af aq θ.hom).app (A ⊗ Lf.obj K) ≫
        Rq.map ((Functor.Monoidal.μIso Lp A (Lf.obj K)).inv ≫
          tensorHom (𝟙 (Lp.obj A)) (θ.inv.app K)) =
    (Functor.Monoidal.μIso Lg (Rf.obj A) K).inv ≫
      tensorHom ((mateEquiv af aq θ.hom).app A) (𝟙 (Lg.obj K)) ≫
        aq.homEquiv _ _ ((Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj A)) (Lg.obj K)).inv ≫
          tensorHom (aq.counit.app (Lp.obj A)) (𝟙 (Lq.obj (Lg.obj K)))) := by
  set b := mateEquiv af aq θ.hom with hb
  have hbc : ∀ E, Lq.map (b.app E) ≫ aq.counit.app (Lp.obj E) =
      θ.hom.app (Rf.obj E) ≫ Lp.map (af.counit.app E) := by
    intro E
    simp [hb, mateEquiv_apply]
  have htf : ∀ {Y : 𝒮} {Z : 𝒳} (h : Lf.obj Y ⟶ Z),
      Lf.map (af.homEquiv _ _ h) ≫ af.counit.app Z = h := by
    intro Y Z h
    simp [Adjunction.homEquiv_unit]
  have htq : ∀ {Y : 𝒯} {Z : 𝒲} (h : Lq.obj Y ⟶ Z),
      Lq.map (aq.homEquiv _ _ h) ≫ aq.counit.app Z = h := by
    intro Y Z h
    simp [Adjunction.homEquiv_unit]
  have hmon : θ.hom.app (Rf.obj A ⊗ K) ≫
      Lp.map (Functor.Monoidal.μIso Lf (Rf.obj A) K).inv ≫
        (Functor.Monoidal.μIso Lp (Lf.obj (Rf.obj A)) (Lf.obj K)).inv =
      Lq.map (Functor.Monoidal.μIso Lg (Rf.obj A) K).inv ≫
        (Functor.Monoidal.μIso Lq (Lg.obj (Rf.obj A)) (Lg.obj K)).inv ≫
          tensorHom (θ.hom.app (Rf.obj A)) (θ.hom.app K) := by
    have h := NatTrans.IsMonoidal.tensor (τ := θ.hom) (Rf.obj A) K
    simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_obj, Category.assoc] at h
    rw [← cancel_epi (Functor.LaxMonoidal.μ Lq (Lg.obj (Rf.obj A)) (Lg.obj K) ≫
      Lq.map (Functor.LaxMonoidal.μ Lg (Rf.obj A) K))]
    simp only [Functor.Monoidal.μIso_inv, Category.assoc]
    rw [reassoc_of% h]
    simp [← Functor.map_comp_assoc]
  have hδp : Lp.map (tensorHom (af.counit.app A) (𝟙 (Lf.obj K))) ≫
      (Functor.Monoidal.μIso Lp A (Lf.obj K)).inv =
      (Functor.Monoidal.μIso Lp (Lf.obj (Rf.obj A)) (Lf.obj K)).inv ≫
        tensorHom (Lp.map (af.counit.app A)) (𝟙 (Lp.obj (Lf.obj K))) := by
    have h := Functor.OplaxMonoidal.δ_natural_left Lp (af.counit.app A) (Lf.obj K)
    simp only [← tensorHom_id] at h
    rw [Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_inv]
    exact h.symm
  have hδq : Lq.map (tensorHom (b.app A) (𝟙 (Lg.obj K))) ≫
      (Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj A)) (Lg.obj K)).inv =
      (Functor.Monoidal.μIso Lq (Lg.obj (Rf.obj A)) (Lg.obj K)).inv ≫
        tensorHom (Lq.map (b.app A)) (𝟙 (Lq.obj (Lg.obj K))) := by
    have h := Functor.OplaxMonoidal.δ_natural_left Lq (b.app A) (Lg.obj K)
    simp only [← tensorHom_id] at h
    rw [Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_inv]
    exact h.symm
  set γ := af.homEquiv _ _ ((Functor.Monoidal.μIso Lf (Rf.obj A) K).inv ≫
    tensorHom (af.counit.app A) (𝟙 (Lf.obj K))) with hγ
  have hγ' : Lf.map γ ≫ af.counit.app (A ⊗ Lf.obj K) =
      (Functor.Monoidal.μIso Lf (Rf.obj A) K).inv ≫
        tensorHom (af.counit.app A) (𝟙 (Lf.obj K)) := htf _
  have hθγ : Lq.map (Lg.map γ) ≫ θ.hom.app (Rf.obj (A ⊗ Lf.obj K)) =
      θ.hom.app (Rf.obj A ⊗ K) ≫ Lp.map (Lf.map γ) := θ.hom.naturality γ
  apply (aq.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc, Adjunction.counit_naturality,
    Adjunction.counit_naturality_assoc]
  rw [reassoc_of% (hbc (A ⊗ Lf.obj K)), reassoc_of% hθγ, ← Functor.map_comp_assoc Lp, hγ',
    Functor.map_comp_assoc, reassoc_of% hδp, reassoc_of% hmon]
  have hfinal : tensorHom (θ.hom.app (Rf.obj A)) (θ.hom.app K) ≫
      tensorHom (Lp.map (af.counit.app A)) (𝟙 (Lp.obj (Lf.obj K))) ≫
        tensorHom (𝟙 (Lp.obj A)) (θ.inv.app K) =
      tensorHom (Lq.map (b.app A)) (𝟙 (Lq.obj (Lg.obj K))) ≫
        tensorHom (aq.counit.app (Lp.obj A)) (𝟙 (Lq.obj (Lg.obj K))) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hbc A]
    simp
  have hq := htq ((Functor.Monoidal.μIso Lq (Rq.obj (Lp.obj A)) (Lg.obj K)).inv ≫
    tensorHom (aq.counit.app (Lp.obj A)) (𝟙 (Lq.obj (Lg.obj K))))
  erw [hq]
  rw [reassoc_of% hδq]
  erw [hfinal]

end HodgeAtoms.Stack
