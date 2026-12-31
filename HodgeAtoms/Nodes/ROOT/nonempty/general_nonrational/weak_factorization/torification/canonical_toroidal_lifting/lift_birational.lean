module

public import Mathlib.AlgebraicGeometry.Birational.Composition
public import TauCeti.AlgebraicGeometry.Blowup.Modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.rational_trans

/-!
# Lifting a partial isomorphism along two modifications
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- A morphism that is an isomorphism over a nonempty open set defines a partial isomorphism. -/
private theorem exists_partialIso_of_isIso {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (U : Y.Opens) (hU : (U : Set Y).Nonempty) (hf : IsIso (f ∣_ U)) :
    ∃ e : X.PartialIso Y, e.iso.hom ≫ e.target.ι = e.source.ι ≫ f := by
  have hV : ((f ⁻¹ᵁ U : X.Opens) : Set X).Nonempty := by
    obtain ⟨y, hy⟩ := hU
    let x := (inv (f ∣_ U)) ⟨y, hy⟩
    exact ⟨x.1, x.2⟩
  exact ⟨⟨f ⁻¹ᵁ U, (f ⁻¹ᵁ U).is_open'.dense hV, U, U.is_open'.dense hU, asIso (f ∣_ U)⟩,
    morphismRestrict_ι f U⟩

/-- The rational map of a partial isomorphism given by a morphism is that of the morphism. -/
private theorem toRationalMap_eq_of_comp {X Y : Scheme.{u}} (f : X ⟶ Y) (e : X.PartialIso Y)
    (he : e.iso.hom ≫ e.target.ι = e.source.ι ≫ f) : e.toRationalMap = f.toRationalMap := by
  rw [Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨e.source, e.dense_source, le_rfl, le_top, ?_⟩
  refine (Scheme.PartialMap.restrict_hom _ _ _ _).trans
    (Eq.trans ?_ (Scheme.PartialMap.restrict_hom _ _ _ _).symm)
  change X.homOfLE le_rfl ≫ e.iso.hom ≫ e.target.ι = X.homOfLE le_top ≫ (Scheme.topIso X).hom ≫ f
  rw [Scheme.topIso_hom, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_rfl, Category.id_comp, he]

/-- The rational map of the inverse of a partial isomorphism followed by the partial isomorphism
is the identity. -/
private theorem symm_comp_toRationalMap {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (e : X.PartialIso Y) (r : X.RationalMap Y) (hr : e.toRationalMap = r) :
    e.symm.toRationalMap.comp r = Scheme.RationalMap.id Y := by
  subst hr
  exact (Scheme.RationalMap.toRationalMap_comp e.symm.toPartialMap e.toPartialMap).trans
    ((congrArg Scheme.PartialMap.toRationalMap e.symm_toPartialMap_comp).trans
      (Scheme.PartialMap.restrict_toRationalMap _ _ e.dense_target le_top))

/-- Let `h₁ : Z₁ ⟶ W₁` and `h₂ : Z₂ ⟶ W₂` be morphisms of integral schemes that are isomorphisms
over nonempty open sets. A partial isomorphism from `W₁` to `W₂` lifts to a partial isomorphism from
`Z₁` to `Z₂` that commutes with `h₁` and `h₂`, and it lies over every base over which the given one
lies. -/
theorem exists_partialIso_lift {Z₁ Z₂ W₁ W₂ : Scheme.{u}} [IsIntegral Z₁] [IsIntegral Z₂]
    [IsIntegral W₁] [IsIntegral W₂] (h₁ : Z₁ ⟶ W₁) (h₂ : Z₂ ⟶ W₂) (U₁ : W₁.Opens)
    (hU₁ : (U₁ : Set W₁).Nonempty) (hiso₁ : IsIso (h₁ ∣_ U₁)) (U₂ : W₂.Opens)
    (hU₂ : (U₂ : Set W₂).Nonempty) (hiso₂ : IsIso (h₂ ∣_ U₂)) (i : W₁.PartialIso W₂) :
    ∃ j : Z₁.PartialIso Z₂,
      (∀ {S : Scheme.{u}} (g₁ : W₁ ⟶ S) (g₂ : W₂ ⟶ S), i.IsOver g₁ g₂ →
        j.IsOver (h₁ ≫ g₁) (h₂ ≫ g₂)) ∧
      ∀ [h₁.toRationalMap.IsDominant],
        j.toRationalMap.comp h₂.toRationalMap = h₁.toRationalMap.comp i.toRationalMap := by
  obtain ⟨e₁, he₁⟩ := exists_partialIso_of_isIso h₁ U₁ hU₁ hiso₁
  obtain ⟨e₂, he₂⟩ := exists_partialIso_of_isIso h₂ U₂ hU₂ hiso₂
  refine ⟨(e₁.trans i).trans e₂.symm, fun g₁ g₂ hi => ?_, ?_⟩
  · have k₁ : e₁.IsOver (h₁ ≫ g₁) g₁ := by
      change e₁.iso.hom ≫ e₁.target.ι ≫ g₁ = e₁.source.ι ≫ h₁ ≫ g₁
      rw [← Category.assoc, he₁, Category.assoc]
    have k₂ : e₂.IsOver (h₂ ≫ g₂) g₂ := by
      change e₂.iso.hom ≫ e₂.target.ι ≫ g₂ = e₂.source.ι ≫ h₂ ≫ g₂
      rw [← Category.assoc, he₂, Category.assoc]
    exact (k₁.trans hi).trans k₂.symm
  · intro hdom
    have a := partialIso_trans_toRationalMap (e₁.trans i) e₂.symm _ rfl
    have b := partialIso_trans_toRationalMap e₁ i h₁.toRationalMap (toRationalMap_eq_of_comp h₁ e₁ he₁)
    have c := symm_comp_toRationalMap e₂ h₂.toRationalMap (toRationalMap_eq_of_comp h₂ e₂ he₂)
    have comp_congr : ∀ (r r' : Z₁.RationalMap Z₂) [r.IsDominant] [r'.IsDominant], r = r' →
        r.comp h₂.toRationalMap = r'.comp h₂.toRationalMap := by
      intro r r' _ _ h
      subst h
      rfl
    refine (comp_congr _ _ a).trans ?_
    rw [Scheme.RationalMap.comp_assoc, c, Scheme.RationalMap.comp_id, b]

end HodgeAtoms
