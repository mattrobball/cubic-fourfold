module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor

public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- The common parameter and the comparison of the witness maps force
compatibility of the two chosen sections, even with different base markings. -/
theorem mixedWitnessSection {S : Scheme.{u}} (G : Grp (Over S))
    {x y t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (m : x ⟶ y) (ρ : x ⟶ t) (σ : y ⟶ t) (hm : m ≫ σ = ρ)
    (s : x.base ⟶ x.fiber.E) (s' : y.base ⟶ y.fiber.E)
    (hs : s ≫ x.fiber.π = 𝟙 _) (hs' : s' ≫ y.fiber.π = 𝟙 _)
    {V : Scheme.{u}} (a : x.base.left ⟶ V) (b : y.base.left ⟶ V)
    (u : V ⟶ t.fiber.E.left) (hb : m.base.left ≫ b = a)
    (hu : (s ≫ ((torsorTotalSpace G).map ρ).hom).left = a ≫ u)
    (hu' : (s' ≫ ((torsorTotalSpace G).map σ).hom).left = b ≫ u) :
    s ≫ ((torsorTotalSpace G).map m).hom = m.base ≫ s' := by
  apply (torsorTotalSpaceCartesianSquare G σ).hom_ext
  · have h : ((torsorTotalSpace G).map m).hom ≫ ((torsorTotalSpace G).map σ).hom =
        ((torsorTotalSpace G).map ρ).hom := by
      rw [← hm, Functor.map_comp]
      rfl
    rw [Category.assoc, h, Category.assoc]
    apply Over.OverMorphism.ext
    rw [hu, Over.comp_left, hu', ← Category.assoc, hb]
  · rw [Category.assoc, torsorTotalSpace_map_π, ← Category.assoc, hs,
      Category.id_comp, Category.assoc, hs', Category.comp_id]

end HodgeAtoms.Stack
