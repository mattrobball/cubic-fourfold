module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.pointed_cotangent_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.horizontal_interpolation
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
open MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {F P E : Scheme.{0}} [P.Over S] [E.Over S]
    (π : E ⟶ P) [π.IsOver S] (c : P ⟶ E) [c.IsOver S] (hc : c ≫ π = 𝟙 _)

include hc
/-- The horizontal component of a marked evaluation along a section is the
evaluation on the base, transported to the point of the family. -/
theorem seidelHorizontalRestriction (i : F ⟶ E) (f : F ⟶ P) (hi : i ≫ π = f)
    (x : S ⟶ F) (z : S ⟶ P) (h : x ≫ i = z ≫ c) (hf : x ≫ f = z)
    (y : P.relativeDifferentials ℂ ⟶ 𝟙_ P.Modules) :
    let Ω := E.relativeDifferentials ℂ
    let M := P.relativeDifferentials ℂ
    (pullback x).map (pointedCotangentMap i f π hi) ≫
      (pullbackComp x i).hom.app Ω ≫ (pullbackCongr h).hom.app Ω ≫
      (pullbackComp z c).inv.app Ω ≫ (pullback z).map (cotangentMap ℂ c ≫ y) ≫
      (pullbackObjUnitIso z).hom =
    (pullbackComp x f).hom.app M ≫ (pullbackCongr hf).hom.app M ≫
      (pullback z).map y ≫ (pullbackObjUnitIso z).hom := by
  intro Ω M
  have hz : (z ≫ c) ≫ π = z := by rw [Category.assoc, hc, Category.comp_id]
  have he := pointedCotangentMap_comp z (z ≫ c) z c π (𝟙 P) rfl hz (Category.comp_id _) hc
  rw [pointedCotangentMap_id, pointedCotangentMap_eq z _ c] at he
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp] at he
  have H := pointedCotangentMap_restrict i f π hi x _ _ h hf hz
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, Category.assoc _ _ ((pullbackCongr h).hom.app Ω), H]
  simp only [Category.assoc]
  rw [← Category.assoc ((pullbackComp z c).inv.app _), ← Category.assoc (pointedCotangentMap _ _ π hz),
    he, Category.id_comp]

/-- Horizontal sections interpolate arbitrary marked tests after any choice
of frames for the pullback of the base cotangent sheaf. -/
theorem seidelHorizontalTestValues (i : Fin 2 → (F ⟶ E)) (f : Fin 2 → (F ⟶ P))
    (hi : ∀ m, i m ≫ π = f m) {A : F.Modules}
    (e : ∀ m, A ≅ (pullback (f m)).obj (P.relativeDifferentials ℂ))
    (x : S ⟶ F) (z : Fin 2 → (S ⟶ P)) (h : ∀ m, x ≫ i m = z m ≫ c)
    (sep : ∀ φ : ∀ m, (pullback (z m)).obj (P.relativeDifferentials ℂ) ⟶ 𝟙_ (S).Modules,
      ∃ y : P.relativeDifferentials ℂ ⟶ 𝟙_ P.Modules, ∀ m,
        (pullback (z m)).map y ≫ (pullbackObjUnitIso (z m)).hom = φ m)
    (φ : Fin 2 → ((pullback x).obj A ⟶ 𝟙_ (S).Modules)) :
    let Ω := E.relativeDifferentials ℂ
    ∃ y : (pullback c).obj Ω ⟶ 𝟙_ P.Modules, ∀ m,
      (pullback x).map ((e m).hom ≫ pointedCotangentMap _ _ π (hi m)) ≫
      (pullbackComp x (i m)).hom.app Ω ≫ (pullbackCongr (h m)).hom.app Ω ≫
      (pullbackComp (z m) c).inv.app Ω ≫ (pullback (z m)).map y ≫
      (pullbackObjUnitIso (z m)).hom = φ m := by
  intro Ω
  have hf (m) : x ≫ f m = z m := by
    rw [← hi, ← Category.assoc, h, Category.assoc, hc, Category.comp_id]
  let M := P.relativeDifferentials ℂ
  obtain ⟨y, hy⟩ := sep fun m => (pullbackCongr (hf m)).inv.app M ≫
    (pullbackComp x (f m)).inv.app M ≫ (pullback x).map (e m).inv ≫ φ m
  refine ⟨cotangentMap ℂ c ≫ y, fun m => ?_⟩
  rw [Functor.map_comp, Category.assoc, seidelHorizontalRestriction π c hc _ _ (hi m) x _
    (h m) (hf m) y, hy, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc,
    ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

end HodgeAtoms
