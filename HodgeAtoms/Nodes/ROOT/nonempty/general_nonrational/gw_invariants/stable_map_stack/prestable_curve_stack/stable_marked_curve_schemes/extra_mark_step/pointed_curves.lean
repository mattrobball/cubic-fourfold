module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Two pointed families with cartesian maps to the same family over the same base change, both
carrying markings to markings, are isomorphic compatibly with those maps. -/
theorem exists_pointedIso_of_isPullback {B T : Scheme.{u}} {n : ℕ}
    (F F' : PointedPrestableFamily T n) (D : PointedPrestableFamily B n) (a : T ⟶ B)
    (k : F.total ⟶ D.total) (k' : F'.total ⟶ D.total)
    (hk : IsPullback k F.toBase D.toBase a) (hk' : IsPullback k' F'.toBase D.toBase a)
    (hm : ∀ i, F.marking i ≫ k = a ≫ D.marking i)
    (hm' : ∀ i, F'.marking i ≫ k' = a ≫ D.marking i) :
    ∃ e : F ≅ F', e.hom.hom ≫ k' = k := by
  let e₀ : F.total ≅ F'.total := hk.isoIsPullback _ _ hk'
  have h₁ : e₀.hom ≫ k' = k := hk.isoIsPullback_hom_fst _ _ hk'
  have h₂ : e₀.hom ≫ F'.toBase = F.toBase := hk.isoIsPullback_hom_snd _ _ hk'
  refine ⟨PointedPrestableFamily.isoMk e₀ h₂ fun i => ?_, ?_⟩
  · apply hk'.hom_ext
    · rw [Category.assoc, h₁, hm, hm']
    · rw [Category.assoc, h₂, F.marking_comp_toBase, F'.marking_comp_toBase]
  · rw [PointedPrestableFamily.isoMk_hom_hom]
    exact h₁

/-- The total-space map of an isomorphism of pointed families is a cartesian map over the
identity. -/
theorem isPullback_hom_of_pointedIso {T : Scheme.{u}} {n : ℕ} {F F' : PointedPrestableFamily T n}
    (e : F ≅ F') : IsPullback e.hom.hom F.toBase F'.toBase (𝟙 T) := by
  have : IsIso e.hom.hom :=
    ⟨e.inv.hom, congrArg (fun f => f.hom) e.hom_inv_id,
      congrArg (fun f => f.hom) e.inv_hom_id⟩
  refine IsPullback.of_horiz_isIso ⟨?_⟩
  rw [Category.comp_id]
  exact e.hom.hom_comp_toBase

/-- A prestable map to a target isomorphic to the base is stable exactly when its source curve,
viewed as a map to the base, is stable. -/
theorem isStableMap_iff_curve_toBase {V T : Scheme.{u}} {q : V ⟶ T} [IsIso q] {n : ℕ}
    (F : PrestableMap q n) :
    F.IsStableMap ↔
      (⟨F.curve, F.curve.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) n).IsStableMap := by
  have e : F.postcomp q (Category.comp_id q) ≅
      (⟨F.curve, F.curve.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) n) :=
    PrestableMap.isoMk (Iso.refl F.curve) (by
      rw [PrestableMap.postcomp_map, F.w]
      exact Category.id_comp _)
  rw [← PrestableMap.isStableMap_iff_of_iso e]
  exact (PrestableMap.isStableMap_postcomp_iff F q (Category.comp_id q)).symm

/-- Stability of a pointed curve, viewed as a map to its base, is preserved by base change. -/
theorem isStableMap_curve_pullback {B T : Scheme.{u}} {n : ℕ} (D : PointedPrestableFamily B n)
    (hD : (⟨D, D.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 B) n).IsStableMap) (a : T ⟶ B) :
    (⟨D.pullback a, (D.pullback a).toBase, Category.comp_id _⟩ :
      PrestableMap (𝟙 T) n).IsStableMap := by
  have : IsIso (pullback.snd (𝟙 B) a) := pullback_snd_iso_of_left_iso (𝟙 B) a
  exact (isStableMap_iff_curve_toBase _).mp (hD.pullback a)

end HodgeAtoms.Stack
