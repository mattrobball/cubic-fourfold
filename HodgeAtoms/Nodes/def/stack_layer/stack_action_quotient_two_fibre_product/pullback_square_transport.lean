module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Whiskering

public section

namespace HodgeAtoms.Stack

open CategoryTheory

variable {V V' C₁ C₂ C₀ : Type*} [Category* V] [Category* V'] [Category* C₁] [Category* C₂]
  [Category* C₀]

/-- A 2-pullback square of categories remains one after replacing its apex by an equivalent
category and its legs by isomorphic functors. -/
theorem exists_pullbackSquare_of_equivalence (E : V' ⥤ V) [E.IsEquivalence]
    (K : V ⥤ C₁) (R : V ⥤ C₂) (Q : C₁ ⥤ C₀) (t : C₂ ⥤ C₀) (ε : K ⋙ Q ≅ R ⋙ t)
    (K' : V' ⥤ C₁) (R' : V' ⥤ C₂) (eK : E ⋙ K ≅ K') (eR : E ⋙ R ≅ R')
    (full : ∀ {x y : V} (n : K.obj x ⟶ K.obj y) (m : R.obj x ⟶ R.obj y),
      Q.map n ≫ ε.hom.app y = ε.hom.app x ≫ t.map m → ∃! h : x ⟶ y, K.map h = n ∧ R.map h = m)
    (ess : ∀ (y : C₁) (c : C₂) (ζ : Q.obj y ≅ t.obj c), ∃ (z : V) (a : y ≅ K.obj z)
      (b : c ≅ R.obj z), Q.map a.hom ≫ ε.hom.app z = ζ.hom ≫ t.map b.hom) :
    ∃ ε' : K' ⋙ Q ≅ R' ⋙ t,
      (∀ x, ε'.hom.app x = Q.map (eK.inv.app x) ≫ ε.hom.app (E.obj x) ≫ t.map (eR.hom.app x)) ∧
      (∀ {x y : V'} (n : K'.obj x ⟶ K'.obj y) (m : R'.obj x ⟶ R'.obj y),
        Q.map n ≫ ε'.hom.app y = ε'.hom.app x ≫ t.map m →
          ∃! h : x ⟶ y, K'.map h = n ∧ R'.map h = m) ∧
      ∀ (y : C₁) (c : C₂) (ζ : Q.obj y ≅ t.obj c), ∃ (z : V') (a : y ≅ K'.obj z)
        (b : c ≅ R'.obj z), Q.map a.hom ≫ ε'.hom.app z = ζ.hom ≫ t.map b.hom := by
  let ε' : K' ⋙ Q ≅ R' ⋙ t :=
    Functor.isoWhiskerRight eK.symm Q ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft E ε ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eR t
  have hε : ∀ x, ε'.hom.app x =
      Q.map (eK.inv.app x) ≫ ε.hom.app (E.obj x) ≫ t.map (eR.hom.app x) := fun x => by
    simp [ε']
  have hQK : ∀ x, Q.map (eK.hom.app x) ≫ Q.map (eK.inv.app x) = 𝟙 _ := fun x => by
    rw [← Q.map_comp, eK.hom_inv_id_app, Q.map_id]
  have htR : ∀ x, t.map (eR.hom.app x) ≫ t.map (eR.inv.app x) = 𝟙 _ := fun x => by
    rw [← t.map_comp, eR.hom_inv_id_app, t.map_id]
  have hK : ∀ {x y : V'} (h : x ⟶ y),
      K'.map h = eK.inv.app x ≫ K.map (E.map h) ≫ eK.hom.app y := fun h =>
    (NatIso.naturality_1 eK h).symm
  have hR : ∀ {x y : V'} (h : x ⟶ y),
      R'.map h = eR.inv.app x ≫ R.map (E.map h) ≫ eR.hom.app y := fun h =>
    (NatIso.naturality_1 eR h).symm
  refine ⟨ε', hε, fun {x y} n m hnm => ?_, fun y c ζ => ?_⟩
  · have key : Q.map (eK.hom.app x ≫ n ≫ eK.inv.app y) ≫ ε.hom.app (E.obj y) =
        ε.hom.app (E.obj x) ≫ t.map (eR.hom.app x ≫ m ≫ eR.inv.app y) := by
      rw [hε, hε] at hnm
      have h := congrArg (fun z => Q.map (eK.hom.app x) ≫ z ≫ t.map (eR.inv.app y)) hnm
      simp only [Category.assoc, htR, reassoc_of% (hQK x)] at h
      erw [Category.comp_id] at h
      simpa only [Functor.map_comp, Category.assoc] using h
    obtain ⟨h₀, ⟨h₁, h₂⟩, hu⟩ := full _ _ key
    refine ⟨E.preimage h₀, ⟨?_, ?_⟩, fun h' hh' => E.map_injective ?_⟩
    · rw [hK, E.map_preimage, h₁]
      simp
    · rw [hR, E.map_preimage, h₂]
      simp
    · rw [E.map_preimage]
      refine hu _ ⟨?_, ?_⟩
      · rw [← hh'.1, hK]
        simp
      · rw [← hh'.2, hR]
        simp
  · obtain ⟨z₀, a, b, h⟩ := ess y c ζ
    let i : E.obj (E.objPreimage z₀) ≅ z₀ := E.objObjPreimageIso z₀
    refine ⟨E.objPreimage z₀, a ≪≫ K.mapIso i.symm ≪≫ eK.app _,
      b ≪≫ R.mapIso i.symm ≪≫ eR.app _, ?_⟩
    have hnat : Q.map (K.map i.inv) ≫ ε.hom.app (E.obj (E.objPreimage z₀)) =
        ε.hom.app z₀ ≫ t.map (R.map i.inv) := ε.hom.naturality i.inv
    rw [hε]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Functor.map_comp,
      Category.assoc]
    rw [reassoc_of% (hQK (E.objPreimage z₀)), reassoc_of% hnat, reassoc_of% h]

end HodgeAtoms.Stack
