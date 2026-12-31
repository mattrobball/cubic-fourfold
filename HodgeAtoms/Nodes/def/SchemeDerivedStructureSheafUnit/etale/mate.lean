module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates

public section

open CategoryTheory

namespace HodgeAtoms.SchemeEtaleZariski

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]

/-- If `a ≫ r = c` with `c` and `r` invertible, then `a` is invertible. -/
theorem isIso_left_of_comp_eq {x y z : C} {a : x ⟶ y} {r : y ⟶ z} {c : x ⟶ z} (h : a ≫ r = c)
    (hc : IsIso c) (hr : IsIso r) : IsIso a := by
  subst h
  exact IsIso.of_isIso_comp_right a r

/-- The unit of an adjunction is invertible at `x` if an invertible map `L x ⟶ y` is the transpose of
an invertible map `x ⟶ R y`. -/
theorem isIso_unit_app_of_eq {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {x : C} {y : D}
    (p : L.obj x ⟶ y) (g : x ⟶ R.obj y) (h : p = L.map g ≫ adj.counit.app y) (hp : IsIso p)
    (hg : IsIso g) : IsIso (adj.unit.app x) := by
  have h' : p = (adj.homEquiv x y).symm g := by rw [h, adj.homEquiv_counit]
  have e : adj.unit.app x ≫ R.map p = g :=
    calc
      _ = adj.homEquiv x y p := by rw [adj.homEquiv_unit]
      _ = g := by rw [h', Equiv.apply_symm_apply]
  exact isIso_left_of_comp_eq e hg inferInstance

/-- The mate of an invertible comparison of left adjoints is invertible at an object where the unit
of the first change of categories and the counit of the second one are invertible. -/
theorem isIso_mateEquiv_app_of_unit_of_counit {G : C ⥤ E} {G' : E ⥤ C} {H : D ⥤ F} {H' : F ⥤ D}
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (adjG : G ⊣ G') (adjH : H ⊣ H') (α : TwoSquare G L₁ L₂ H) (hα : IsIso (α : G ⋙ L₂ ⟶ L₁ ⋙ H)) (d : D)
    (hu : IsIso (adjH.unit.app d)) (hc : IsIso (adjG.counit.app (R₂.obj (H.obj d)))) :
    IsIso ((mateEquiv adj₁ adj₂ α).app d) := by
  let β := mateEquiv adj₁ adj₂ α
  have hγ : IsIso ((mateEquiv adjH adjG β).app (H.obj d)) := by
    have : IsIso (mateEquiv adjH adjG β : H' ⋙ R₁ ⟶ R₂ ⋙ G') := by
      rw [show mateEquiv adjH adjG β = conjugateEquiv (adj₁.comp adjH) (adjG.comp adj₂) α from
        iterated_mateEquiv_conjugateEquiv adj₁ adj₂ adjG adjH α]
      infer_instance
    infer_instance
  have hcounit := mateEquiv_counit adjH adjG β (H.obj d)
  have hnat : G.map (R₁.map (adjH.unit.app d)) ≫ β.app (H'.obj (H.obj d)) =
      β.app d ≫ R₂.map (H.map (adjH.unit.app d)) := NatTrans.naturality β (adjH.unit.app d)
  have htri : H.map (adjH.unit.app d) ≫ adjH.counit.app (H.obj d) = 𝟙 _ :=
    adjH.left_triangle_components d
  have key : β.app d = G.map (R₁.map (adjH.unit.app d)) ≫
      G.map ((mateEquiv adjH adjG β).app (H.obj d)) ≫ adjG.counit.app (R₂.obj (H.obj d)) := by
    have h1 : G.map ((mateEquiv adjH adjG β).app (H.obj d)) ≫
        adjG.counit.app (R₂.obj (H.obj d)) =
        β.app (H'.obj (H.obj d)) ≫ R₂.map (adjH.counit.app (H.obj d)) := hcounit
    rw [h1, ← Category.assoc, hnat, Category.assoc, ← R₂.map_comp, htri]
    exact ((congrArg (β.app d ≫ ·) (R₂.map_id (H.obj d))).trans (Category.comp_id _)).symm
  change IsIso (β.app d)
  rw [key]
  infer_instance

/-- Invertibility of an adjunction counit transports along equivalences that match the left
adjoints. -/
theorem isIso_counit_app_of_equivalences {L : C ⥤ D} {R : D ⥤ C} {L' : E ⥤ F} {R' : F ⥤ E}
    (adj : L ⊣ R) (adj' : L' ⊣ R') (eC : C ≌ E) (eD : D ≌ F)
    (θ : L ⋙ eD.functor ≅ eC.functor ⋙ L') (y : F)
    (h : IsIso (adj.counit.app (eD.inverse.obj y))) : IsIso (adj'.counit.app y) := by
  let a₁ := adj.comp eD.toAdjunction
  let a₂ := eC.toAdjunction.comp adj'
  have h₁ : IsIso (a₁.counit.app y) := by
    rw [Adjunction.comp_counit_app]
    have : IsIso (eD.toAdjunction.counit.app y) :=
      inferInstanceAs (IsIso (eD.counitIso.hom.app y))
    infer_instance
  have h₂ : IsIso (a₂.counit.app y) := by
    have e := conjugateEquiv_counit a₁ a₂ θ.inv y
    have : IsIso ((eC.functor ⋙ L').map ((conjugateEquiv a₁ a₂ θ.inv).app y) ≫
        a₂.counit.app y) := by
      rw [e]
      infer_instance
    exact IsIso.of_isIso_comp_left ((eC.functor ⋙ L').map ((conjugateEquiv a₁ a₂ θ.inv).app y)) _
  rw [Adjunction.comp_counit_app] at h₂
  have : IsIso (eC.toAdjunction.counit.app (R'.obj y)) :=
    inferInstanceAs (IsIso (eC.counitIso.hom.app (R'.obj y)))
  exact IsIso.of_isIso_comp_left (L'.map (eC.toAdjunction.counit.app (R'.obj y))) _

/-- Invertibility of an adjunction unit transports along equivalences that match the left
adjoints. -/
theorem isIso_unit_app_of_equivalences {L : C ⥤ D} {R : D ⥤ C} {L' : E ⥤ F} {R' : F ⥤ E}
    (adj : L ⊣ R) (adj' : L' ⊣ R') (eC : C ≌ E) (eD : D ≌ F)
    (θ : L ⋙ eD.functor ≅ eC.functor ⋙ L') (x : E)
    (h : IsIso (adj.unit.app (eC.inverse.obj x))) : IsIso (adj'.unit.app x) := by
  let a₁ := adj.comp eD.toAdjunction
  let a₂ := eC.toAdjunction.comp adj'
  let x₀ := eC.inverse.obj x
  have h₁ : IsIso (a₁.unit.app x₀) := by
    rw [Adjunction.comp_unit_app]
    have : IsIso (eD.toAdjunction.unit.app (L.obj x₀)) :=
      inferInstanceAs (IsIso (eD.unitIso.hom.app (L.obj x₀)))
    infer_instance
  have h₂ : IsIso (a₂.unit.app x₀) := by
    have e := unit_conjugateEquiv a₁ a₂ θ.inv x₀
    have : IsIso (a₂.unit.app x₀ ≫ (R' ⋙ eC.inverse).map (θ.inv.app x₀)) := by
      rw [← e]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((R' ⋙ eC.inverse).map (θ.inv.app x₀))
  rw [Adjunction.comp_unit_app] at h₂
  have : IsIso (eC.toAdjunction.unit.app x₀) :=
    inferInstanceAs (IsIso (eC.unitIso.hom.app x₀))
  have h₃ : IsIso (eC.inverse.map (adj'.unit.app (eC.functor.obj x₀))) :=
    IsIso.of_isIso_comp_left (eC.toAdjunction.unit.app x₀) _
  have h₄ : IsIso (adj'.unit.app (eC.functor.obj x₀)) := isIso_of_reflects_iso _ eC.inverse
  have hn := adj'.unit.naturality (eC.counitIso.hom.app x)
  have h₅ : IsIso (eC.counitIso.hom.app x ≫ adj'.unit.app x) := by
    have : eC.counitIso.hom.app x ≫ adj'.unit.app x =
        adj'.unit.app (eC.functor.obj x₀) ≫ R'.map (L'.map (eC.counitIso.hom.app x)) := hn
    rw [this]
    infer_instance
  exact IsIso.of_isIso_comp_left (eC.counitIso.hom.app x) _

end HodgeAtoms.SchemeEtaleZariski
