module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.base_cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.pointed_cotangent_map
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
open Scheme.Modules
local notation "S" => Spec (CommRingCat.of ℂ)

variable {P E F W : Scheme.{0}} [P.Over S] [E.Over S] [W.Over S]

/-- Base change of an endpoint cotangent frame to a family. -/
theorem seidelHorizontalFrame (z : S ⟶ P) (a : P ⟶ P) [a.IsOver S]
    (ha : z ≫ a = z) (x : Γ(S, ⊤))
    (e : 𝟙_ (S).Modules ≅ (pullback z).obj (P.relativeDifferentials ℂ))
    (he : e.hom ≫ pointedCotangentMap z z a ha = globalSectionsSmul _ x ≫ e.hom)
    (p : F ⟶ S) (h : (p ≫ z) ≫ a = p ≫ z) :
    ∃ f : 𝟙_ F.Modules ≅ (pullback (p ≫ z)).obj (P.relativeDifferentials ℂ),
      f.hom ≫ pointedCotangentMap _ _ a h = globalSectionsSmul _ (p.appTop x) ≫ f.hom := by
  let M := P.relativeDifferentials ℂ
  let u := pullbackObjUnitIso p
  let v := (pullbackComp p z).app M
  refine ⟨u.symm ≪≫ (pullback p).mapIso e ≪≫ v, ?_⟩
  have hr := pointedCotangentMap_restrict z z a ha p _ _ rfl rfl h
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    Category.comp_id] at hr
  change (u.inv ≫ (pullback p).map e.hom ≫ (pullbackComp p z).hom.app M) ≫ _ =
    globalSectionsSmul _ (p.appTop x) ≫ u.inv ≫ (pullback p).map e.hom ≫ (pullbackComp p z).hom.app M
  rw [Category.assoc, Category.assoc, ← hr, ← Category.assoc ((pullback p).map e.hom),
    ← Functor.map_comp, he, Functor.map_comp, pullback_map_globalSectionsSmul,
    Category.assoc, ← Category.assoc, ← globalSectionsSmul_naturality, Category.assoc]

/-- The differential of an equivariant projection preserves the horizontal character. -/
theorem seidelHorizontalEigen (i : F ⟶ E) (f : F ⟶ P) (π : E ⟶ P) [π.IsOver S]
    (hi : i ≫ π = f) (u : E ⟶ E) [u.IsOver S] (a : P ⟶ P) [a.IsOver S]
    (hu : i ≫ u = i) (ha : f ≫ a = f) (he : u ≫ π = π ≫ a)
    {A : F.Modules} (e : A ⟶ (pullback f).obj (P.relativeDifferentials ℂ)) (w : A ⟶ A)
    (hw : e ≫ pointedCotangentMap _ _ a ha = w ≫ e) :
    (e ≫ pointedCotangentMap _ _ π hi) ≫ pointedCotangentMap _ _ u hu =
      w ≫ e ≫ pointedCotangentMap _ _ π hi := by
  have h : i ≫ (π ≫ a) = f := by rw [← Category.assoc, hi, ha]
  rw [Category.assoc, pointedCotangentMap_comp i i f u π (π ≫ a) hu hi h he,
    ← pointedCotangentMap_comp i f f π a (π ≫ a) hi ha h rfl, ← Category.assoc, hw,
    Category.assoc]

/-- A horizontal cotangent arrow restricts to zero on a fibre of the projection. -/
theorem seidelHorizontalFibre (s : F ⟶ W) (j : W ⟶ E) [j.IsOver S]
    (π : E ⟶ P) [π.IsOver S] (z : S ⟶ P) (p : F ⟶ S) (q : W ⟶ S)
    (hz : z ≫ (P ↘ S) = 𝟙 _) (hq : q = (W ↘ S)) (hs : s ≫ q = p)
    (h : j ≫ π = q ≫ z) (hi : (s ≫ j) ≫ π = p ≫ z) :
    pointedCotangentMap (s ≫ j) _ π hi ≫ pointedCotangentMap s (s ≫ j) j rfl = 0 := by
  let : (S).Over S := ⟨𝟙 _⟩
  let : z.IsOver S := ⟨hz⟩
  let : q.IsOver S := ⟨(Category.comp_id q).trans hq⟩
  have hh : s ≫ (q ≫ z) = p ≫ z := by rw [← Category.assoc, hs]
  have h0 := (pullback p).map_isZero seidelBasePointZero
  rw [pointedCotangentMap_comp s (s ≫ j) _ j π (q ≫ z) rfl hi hh h,
    ← pointedCotangentMap_comp s p _ q z (q ≫ z) hs rfl hh rfl, h0.eq_of_tgt
      (pointedCotangentMap p (p ≫ z) z rfl) 0, Limits.zero_comp]

end HodgeAtoms
