module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Geometrically.Connected

public section
open CategoryTheory Limits AlgebraicGeometry
namespace HodgeAtoms

/-- Flatness descends along a split algebra inclusion. -/
theorem bigJFixed_flat_split {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    (φ : R →+* A) (i : A →+* B) (p : B →+* A) (e : p.comp i = RingHom.id A)
    (h : (i.comp φ).Flat) : φ.Flat := by
  algebraize [φ, i.comp φ]
  have ep : p.comp (i.comp φ) = φ := by rw [← RingHom.comp_assoc, e, RingHom.id_comp]
  let l : A →ₐ[R] B := { toRingHom := i, commutes' := fun _ => rfl }
  let r : B →ₐ[R] A := { toRingHom := p, commutes' := fun x => DFunLike.congr_fun ep x }
  exact Module.Flat.of_retract l.toLinearMap r.toLinearMap
    (LinearMap.ext fun x => DFunLike.congr_fun e x)

/-- A scheme retract over the base of a flat morphism is flat. -/
theorem bigJFixed_flat_retract {X C S : Scheme} (i : X ⟶ C) (r : C ⟶ X)
    (e : i ≫ r = 𝟙 X) (q : X ⟶ S) [Flat (r ≫ q)] : Flat q := by
  apply Flat.of_stalkMap
  intro x
  suffices h : (q.stalkMap (r (i x))).hom.Flat by
    have ex : r (i x) = x := by rw [← Scheme.Hom.comp_apply, e]; rfl
    exact Eq.mp (congrArg (fun z => (q.stalkMap z).hom.Flat) ex) h
  have iso : IsIso (r.stalkMap (i x) ≫ i.stalkMap x) := by
    have aux : IsIso ((i ≫ r).stalkMap x) := by
      have z : IsIso ((𝟙 X : X ⟶ X).stalkMap x) := by
        change IsIso (X := X.presheaf.stalk x) (Y := X.presheaf.stalk x) _
        rw [Scheme.Hom.stalkMap_id]; infer_instance
      exact Eq.mpr (congrArg (fun f : X ⟶ X => IsIso (f.stalkMap x)) e) z
    exact (Scheme.Hom.stalkMap_comp i r x) ▸ aux
  apply bigJFixed_flat_split _ (r.stalkMap (i x)).hom
    (i.stalkMap x ≫ inv (r.stalkMap (i x) ≫ i.stalkMap x)).hom
  · rw [← CommRingCat.hom_comp, ← Category.assoc, IsIso.hom_inv_id]; rfl
  · rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
    exact Flat.stalkMap _ _

/-- In a pushout along two sections the opposite piece contracts to the
attaching section. Thus each cut piece is flat with geometrically connected fibres. -/
theorem bigJFixed_cut_retract {X Y C S : Scheme} (π : C ⟶ S) [Flat π] [GeometricallyConnected π]
    {i : X ⟶ C} {j : Y ⟶ C} {s : S ⟶ X} {t : S ⟶ Y} (h : IsPushout s t i j)
    (hs : s ≫ i ≫ π = 𝟙 S) :
    Flat (i ≫ π) ∧ GeometricallyConnected (i ≫ π) ∧
      ∃ r : C ⟶ X, i ≫ r = 𝟙 X ∧ j ≫ r = j ≫ π ≫ s ∧ r ≫ i ≫ π = π := by
  have ht : t ≫ j ≫ π = 𝟙 S := by rw [← Category.assoc, ← h.w, Category.assoc, hs]
  have w : s ≫ 𝟙 X = t ≫ j ≫ π ≫ s := by rw [← Category.assoc j, ← Category.assoc t, ht, Category.id_comp, Category.comp_id]
  let r := h.desc (𝟙 X) (j ≫ π ≫ s) w
  have e : i ≫ r = 𝟙 X := h.inl_desc _ _ _
  have d : j ≫ r = j ≫ π ≫ s := h.inr_desc _ _ _
  have b : r ≫ i ≫ π = π := by
    apply h.hom_ext
    · rw [← Category.assoc, e, Category.id_comp]
    · rw [← Category.assoc, d, Category.assoc, Category.assoc, hs, Category.comp_id]
  have : Surjective r := ⟨fun x => ⟨i x, by rw [← Scheme.Hom.comp_apply,e]; rfl⟩⟩
  have : Flat (r ≫ i ≫ π) := by rw [b]; infer_instance
  have : GeometricallyConnected (r ≫ i ≫ π) := by rw [b]; infer_instance
  exact ⟨bigJFixed_flat_retract i r e _, GeometricallyConnected.of_comp_surjective r _, r,e,d,b⟩

end HodgeAtoms
