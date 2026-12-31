module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

/-- A character equation is preserved by pulling the two maps and the two morphisms of sheaves
back along a morphism of their source; the character is pulled back too. -/
@[blueprint "HodgeAtoms.sectionCharacterEquation_pullback"]
theorem sectionCharacterEquation_pullback {P P' Y : Scheme} (a q : P ⟶ Y) (M : Y.Modules)
    (N : P.Modules) (f : (pullback a).obj M ⟶ N) (g : (pullback q).obj M ⟶ N) (W : Y.Opens)
    (c : Γ(P, q ⁻¹ᵁ W)) (s : Γ(M, W)) (k : P' ⟶ P)
    (h : sectionCharacterEquation a q M N f g W c s) :
    sectionCharacterEquation (k ≫ a) (k ≫ q) M ((pullback k).obj N)
      ((pullbackComp k a).inv.app M ≫ (pullback k).map f)
      ((pullbackComp k q).inv.app M ≫ (pullback k).map g) W
      (k.appLE (q ⁻¹ᵁ W) ((k ≫ q) ⁻¹ᵁ W) le_rfl c) s := by
  obtain ⟨hle, h⟩ := (sectionCharacterEquation_iff ..).1 h
  refine (sectionCharacterEquation_iff ..).2 ⟨k.preimage_mono hle, ?_⟩
  refine (Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE a M W k (q ⁻¹ᵁ W) hle f
    (W := (k ≫ q) ⁻¹ᵁ W) le_rfl s).trans ?_
  rw [h, map_smulₛₗ, ← Scheme.Hom.pullbackSectionsLE_self, ← Scheme.Hom.pullbackSectionsLE_self]
  congr 1
  exact (Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE q M W k (q ⁻¹ᵁ W)
    le_rfl g (W := (k ≫ q) ⁻¹ᵁ W) le_rfl s).symm

end HodgeAtoms
