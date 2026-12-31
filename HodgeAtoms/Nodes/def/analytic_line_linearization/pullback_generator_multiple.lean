module

public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.normal_case

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- A section whose coordinate in a rank-one trivialization over `V` is a unit generates every
smaller open: each section over `W ≤ V` is a unique multiple of its restriction. -/
theorem existsUnique_smul_restrict_of_isUnit_trivializationCoordinate {Z : Scheme.{u}}
    (M : Z.Modules) {V : Z.Opens}
    (t : SheafOfModules.free (R := Z.ringCatSheaf.over V) PUnit ≅ M.over V) (y : Γ(M, V))
    (hy : IsUnit (Scheme.Modules.trivializationCoordinate M t (𝟙 V) y)) {W : Z.Opens}
    (hW : W ≤ V) (x : Γ(M, W)) :
    ∃! r : Γ(Z, W), x = r • M.presheaf.map (homOfLE hW).op y := by
  -- The coordinate of the restriction of `y` is the restriction of its coordinate, a unit.
  have hres : Scheme.Modules.trivializationCoordinate M t (homOfLE hW)
      (M.presheaf.map (homOfLE hW).op y) =
      Z.presheaf.map (homOfLE hW).op (Scheme.Modules.trivializationCoordinate M t (𝟙 V) y) := by
    have h := Scheme.Modules.trivializationCoordinate_map M t (𝟙 V) (homOfLE hW) y
    rwa [Category.comp_id] at h
  have hv : IsUnit (Scheme.Modules.trivializationCoordinate M t (homOfLE hW)
      (M.presheaf.map (homOfLE hW).op y)) := by
    rw [hres]
    exact hy.map _
  obtain ⟨v, hv'⟩ := hv
  refine ⟨Scheme.Modules.trivializationCoordinate M t (homOfLE hW) x * ↑v⁻¹, ?_, ?_⟩
  · apply (Scheme.Modules.trivializationCoordinate M t (homOfLE hW)).injective
    rw [LinearEquiv.map_smul, ← hv', smul_eq_mul, mul_assoc, Units.inv_mul, mul_one]
  · intro r hr
    have h := congrArg (Scheme.Modules.trivializationCoordinate M t (homOfLE hW)) hr
    rw [LinearEquiv.map_smul, ← hv', smul_eq_mul] at h
    rw [h, mul_assoc, Units.mul_inv, mul_one]

/-- Every section of a pullback of a line bundle over an open `W` inside the preimage of a
trivializing open `V` is a unique multiple of the pullback of the basis section. -/
theorem existsUnique_smul_pullbackSectionsLE_trivializationGenerator {Z X : Scheme.{u}}
    (g : Z ⟶ X) (M : X.Modules) {V : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V)
    {W : Z.Opens} (hW : W ≤ g ⁻¹ᵁ V) (x : Γ((Scheme.Modules.pullback g).obj M, W)) :
    ∃! r : Γ(Z, W), x = r • g.pullbackSectionsLE M V W hW
      (Scheme.Modules.trivializationGenerator M t) := by
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  exact existsUnique_smul_restrict_of_isUnit_trivializationCoordinate _ _ _
    (Chow.FirstChernCapCommute.isUnit_trivializationCoordinate_pullbackUnitSection g M t) hW x

end HodgeAtoms
