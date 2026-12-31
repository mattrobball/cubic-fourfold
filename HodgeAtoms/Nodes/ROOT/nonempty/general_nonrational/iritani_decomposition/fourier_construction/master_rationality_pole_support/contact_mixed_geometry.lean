module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.associated_bundle_properties
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The total space of the standard mixed target has a pure smooth dimension
and is projective over the ground field. -/
theorem contact_mixed_geometry (X : SmoothProjectiveComplexVariety) [ModObj (T).X X.over]
    (v d : ℤ) (c : ℕ) (hc : d - v < (c : ℤ)) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d c hc
    let B := a.pair.quotient
    let U := a.pair.torsorObject.E
    letI := a.pair.action
    ∀ (Y : Over B.left) (cover : U ⊗ X.over ⟶ (Over.map B.hom).obj Y),
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := U))
        (((show T ⟶ T from 𝟙 T).hom.hom ▷ X.over) ≫ ModObj.smul (M := (T).X) (X := X.over))
        a.pair.torsorObject.π Y cover →
      let W := (Over.map B.hom).obj Y
      ∃ m, SmoothOfRelativeDimension m W.hom ∧ IsProjective W.hom := by
  intro a B U Y cover h
  have hid : ((show T ⟶ T from 𝟙 T).hom.hom ▷ X.over) ≫ γ[(T).X, X.over] =
      γ[(T).X, X.over] := by
    change (𝟙 (T).X ▷ X.over) ≫ _ = _
    rw [id_whiskerRight, Category.id_comp]
  rw [hid] at h
  obtain ⟨hy, _, hi, _, _, _, hp⟩ :=
    torusBorelAssociatedBundle_properties X hc a rfl Y cover h
  have hb := pair_quotient_smoothOfRelativeDimension 1 a
  have : Smooth B.hom := SmoothOfRelativeDimension.smooth (n := a.pair.dimension - 1) (f := a.pair.quotient.hom)
  have : Smooth (Y.hom ≫ B.hom) := by infer_instance
  exact ⟨_, SmoothOfRelativeDimension.of_isIntegral (Y.hom ≫ B.hom), hp⟩

end HodgeAtoms
