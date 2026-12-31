module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_triangle

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- The dual of a composite is the composite of the duals. -/
theorem complexDualMap_comp {M : StackInGroupoids.{0}} {A B C : D[M]} (f : A ⟶ B) (g : B ⟶ C) :
    complexDualMap (f ≫ g) = complexDualMap g ≫ complexDualMap f := by
  let _ := derivedSheafMonoidalClosedData Ret[M]
  exact NatTrans.congr_app (MonoidalClosed.pre_map f g) (𝟙_ D[M])

/-- The dual of the identity is the identity. -/
theorem complexDualMap_id {M : StackInGroupoids.{0}} (A : D[M]) :
    complexDualMap (𝟙 A) = 𝟙 (complexDual A) := by
  let _ := derivedSheafMonoidalClosedData Ret[M]
  exact NatTrans.congr_app (MonoidalClosed.pre_id A) (𝟙_ D[M])

/-- The dual of a triangle `X₀ ⟶ X₁ ⊞ X₂ ⟶ V` of complexes, with the duals of its terms replaced by
isomorphic complexes. -/
theorem complexDual_split_triangle {M : StackInGroupoids.{0}} {X₀ X₁ X₂ V E E₁ E₂ B : D[M]}
    (r₁ : X₀ ⟶ X₁) (r₂ : X₀ ⟶ X₂) (v₁ : X₁ ⟶ V) (v₂ : X₂ ⟶ V)
    (h : ∃ δ, Triangle.mk (biprod.lift r₁ r₂) (biprod.desc v₁ (-v₂)) δ ∈ distTriang _)
    (t : E ≅ complexDual X₀) (t₁ : E₁ ≅ complexDual X₁) (t₂ : E₂ ≅ complexDual X₂)
    (s : B ≅ complexDual V) :
    ∃ δ, Triangle.mk (biprod.lift (s.hom ≫ complexDualMap v₁ ≫ t₁.inv)
        (-(s.hom ≫ complexDualMap v₂ ≫ t₂.inv)))
      (biprod.desc (t₁.hom ≫ complexDualMap r₁ ≫ t.inv) (t₂.hom ≫ complexDualMap r₂ ≫ t.inv)) δ ∈
        distTriang _ := by
  let _ := derivedSheafMonoidalClosedData Ret[M]
  obtain ⟨δ, h⟩ := h
  obtain ⟨hadd, hdual⟩ := derivedSheaf_dual_triangle Ret[M] (𝟙_ D[M])
  exact dual_split_triangle (MonoidalClosed.internalHom.flip.obj (𝟙_ D[M])) r₁ r₂ v₁ v₂ (hdual _ h)
    t t₁ t₂ s

end HodgeAtoms.Stack
