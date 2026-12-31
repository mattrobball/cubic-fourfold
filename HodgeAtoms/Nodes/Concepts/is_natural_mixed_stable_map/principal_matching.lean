module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.lift_principal
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Limits
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {F : SchPseudofunctor.{u}} (hF : ∀ V : Scheme.{u}, IsGroupoid (F.obj ⟨op V⟩))

include hF

/-- Right factorization in groupoid fibres, without requiring effective descent. -/
theorem total_arrow_factor_right_prestack {x y z : F.CoGrothendieck}
    (r : y ⟶ z) (b : x.base ⟶ y.base) (t : x ⟶ z) (ht : t.base = b ≫ r.base) :
    ∃! k : x ⟶ y, k.base = b ∧ k ≫ r = t := by
  let P := Pseudofunctor.CoGrothendieck.forget F
  have := hF y.base
  have : IsIso r.fiber := IsGroupoid.all_isIso r.fiber
  have : P.IsStronglyCartesian r.base r := isStronglyCartesian_of_isIso_fiber r
  have : P.IsHomLift (P.map t) t := IsHomLift.map P t
  have h := Functor.IsStronglyCartesian.universal_property P r.base r b (P.map t) ht t
  obtain ⟨k, hk, he⟩ := h.exists
  refine ⟨k, ⟨(IsHomLift.eq_of_isHomLift P b k).symm, he⟩, ?_⟩
  rintro l ⟨hl, hle⟩
  have hl' : P.IsHomLift b l := by
    rw [← hl]
    exact IsHomLift.map P l
  exact h.unique ⟨hl', hle⟩ ⟨hk, he⟩

/-- Over a pullback of a cover with itself, rigidity of vertical automorphisms
along the diagonal forces an arrow on the cover to satisfy descent compatibility. -/
theorem mixedPrincipalMatching {x y w v : F.CoGrothendieck}
    (p : w ⟶ x) (t : w ⟶ y) (b : x.base ⟶ y.base) (ht : t.base = p.base ≫ b)
    (i j : v ⟶ w) (s : w ⟶ v)
    (pb : IsPullback i.base j.base p.base p.base)
    (hij : i ≫ p = j ≫ p) (hi : s ≫ i = 𝟙 w) (hj : s ≫ j = 𝟙 w)
    (rigid : ∀ a : v ⟶ v, a.base = 𝟙 v.base → s ≫ a = s → a = 𝟙 v) :
    ∀ (z : F.CoGrothendieck) (f g : z ⟶ w), f ≫ p = g ≫ p → f ≫ t = g ≫ t := by
  have hb : (i ≫ t).base = 𝟙 v.base ≫ (j ≫ t).base := by
    change i.base ≫ t.base = 𝟙 _ ≫ j.base ≫ t.base
    rw [Category.id_comp, ht, ← Category.assoc, pb.w, Category.assoc]
  obtain ⟨a, ha, h⟩ :=
    (total_arrow_factor_right_prestack hF (j ≫ t) (𝟙 v.base) (i ≫ t) hb).exists
  have hs : s ≫ a = s := by
    have hjt : s ≫ j ≫ t = t := by rw [← Category.assoc, hj, Category.id_comp]
    have hst := congrArg Pseudofunctor.CoGrothendieck.Hom.base hjt
    apply (total_arrow_factor_right_prestack hF (j ≫ t) s.base t hst.symm).unique
    · constructor
      · change s.base ≫ a.base = _
        rw [ha, Category.comp_id]
      · rw [Category.assoc, h, ← Category.assoc, hi, Category.id_comp]
    · exact ⟨rfl, hjt⟩
  rw [rigid a ha hs, Category.id_comp] at h
  intro z f g he
  have he' : f.base ≫ p.base = g.base ≫ p.base :=
    congrArg Pseudofunctor.CoGrothendieck.Hom.base he
  let l := pb.lift f.base g.base he'
  have hl : l ≫ i.base = f.base := pb.lift_fst _ _ _
  have hr : l ≫ j.base = g.base := pb.lift_snd _ _ _
  obtain ⟨k, hk, hkf⟩ := (total_arrow_factor_right_prestack hF i l f hl.symm).exists
  have hkg : k ≫ j = g := by
    apply (total_arrow_factor_right_prestack hF p g.base (g ≫ p) rfl).unique
    · constructor
      · change k.base ≫ j.base = _
        rw [hk, hr]
      · rw [Category.assoc, ← hij, ← Category.assoc, hkf, he]
    · exact ⟨rfl, rfl⟩
  rw [← hkf, ← hkg, Category.assoc, Category.assoc, h]

end HodgeAtoms.Stack
