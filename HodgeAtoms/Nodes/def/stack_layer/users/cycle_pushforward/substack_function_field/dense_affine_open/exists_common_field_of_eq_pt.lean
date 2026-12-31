module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Common field refinement of two residue-field points with equal image

Given scheme morphisms `f : X ⟶ Z` and `g : Y ⟶ Z` and points `x : X`, `y : Y` with
`f x = g y`, the fibre product `Spec κ(x) ×_{Spec κ(f x)} Spec κ(y)` is a nonempty affine
scheme, so the residue field of a closed point provides a common field extension `Ω`
refining both residue-field points over `Z`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Two points `x : X` and `y : Y` with `f x = g y` admit a common field-valued refinement
`Spec Ω` over `Z` factoring through `Spec κ(x)` and `Spec κ(y)`. -/
@[blueprint "exists_common_field_of_eq_pt"]
theorem exists_common_field_of_eq_pt {X Y Z : Scheme.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) (x : X) (y : Y) (h : f x = g y) :
    ∃ (Ω : Type u) (_ : Field Ω) (i : Spec (.of Ω) ⟶ Spec (X.residueField x))
      (j : Spec (.of Ω) ⟶ Spec (Y.residueField y)),
      i ≫ X.fromSpecResidueField x ≫ f = j ≫ Y.fromSpecResidueField y ≫ g := by
  let z : Z := f x
  let a : Spec (X.residueField x) ⟶ Spec (Z.residueField z) :=
    Spec.map (f.residueFieldMap x)
  let b : Spec (Y.residueField y) ⟶ Spec (Z.residueField z) :=
    Spec.map (eqToHom (congrArg Z.residueField h) ≫ g.residueFieldMap y)
  have ha_surj : Surjective a := ⟨fun _ => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have hb_surj : Surjective (pullback.snd a b) := inferInstance
  obtain ⟨w, -⟩ := hb_surj.surj (Classical.arbitrary (Spec (Y.residueField y)))
  let P := pullback a b
  have : IsAffine P := inferInstance
  have : Nontrivial Γ(P, (⊤ : P.Opens)) :=
    (P.presheaf.germ ⊤ w trivial).hom.domain_nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(P, (⊤ : P.Opens))
  let Ω := Γ(P, (⊤ : P.Opens)) ⧸ m
  let : Field Ω := Ideal.Quotient.field m
  let q : Spec (.of Ω) ⟶ P :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)) ≫ P.isoSpec.inv
  refine ⟨Ω, inferInstance, q ≫ pullback.fst a b, q ≫ pullback.snd a b, ?_⟩
  have hfa : a ≫ Z.fromSpecResidueField z = X.fromSpecResidueField x ≫ f :=
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f x
  have hgb : b ≫ Z.fromSpecResidueField z = Y.fromSpecResidueField y ≫ g := by
    dsimp only [b]
    rw [Spec.map_comp, Category.assoc]
    have heq : ∀ {z₁ z₂ : Z} (hz : z₁ = z₂),
        Spec.map (eqToHom (congrArg Z.residueField hz)) ≫ Z.fromSpecResidueField z₁ =
          Z.fromSpecResidueField z₂ := by
      rintro z₁ _ rfl
      simp
    rw [heq h]
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g y
  calc (q ≫ pullback.fst a b) ≫ X.fromSpecResidueField x ≫ f
      = q ≫ pullback.fst a b ≫ a ≫ Z.fromSpecResidueField z := by rw [← hfa, Category.assoc]
    _ = q ≫ pullback.snd a b ≫ b ≫ Z.fromSpecResidueField z := by
        rw [pullback.condition_assoc]
    _ = (q ≫ pullback.snd a b) ≫ Y.fromSpecResidueField y ≫ g := by
        rw [hgb]
        simp only [Category.assoc]

end HodgeAtoms.Stack
