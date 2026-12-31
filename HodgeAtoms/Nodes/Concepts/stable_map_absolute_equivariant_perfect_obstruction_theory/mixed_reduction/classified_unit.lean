module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_atlas
import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.unit_section

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
/-- A classification preserving the good pair parameter takes the chosen point
back to the unit of the trivialization. -/
theorem mixedUnitSectionOfClassifying {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {V : Over S} {w y : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (ν : (trivialTorsorFunctor G).obj V ⟶ w) (ρ : w ⟶ y)
    (ε : (trivialTorsorFunctor G).obj ((torsorTotalSpace G).obj y).X ⟶ y)
    (hε : (trivialTorsorPointedFamily G).sec ((torsorTotalSpace G).obj y).X ≫ ((torsorTotalSpace G).map ε).hom =
      (eqToHom (trivialTorsorFunctor_forget G)).app ((torsorTotalSpace G).obj y).X)
    (s : w.base ⟶ ((torsorTotalSpace G).obj w).X)
    (hs : s ≫ w.fiber.π = 𝟙 _)
    {T : Scheme.{u}} (u : T ⟶ ((torsorTotalSpace G).obj y).X.left)
    (hν : ∃ h, ν.base.left = eqToHom h)
    (hu : ∃ h, (s ≫ ((torsorTotalSpace G).map ρ).hom).left = eqToHom h ≫ u)
    (hc : ∃ g : V ⟶ ((torsorTotalSpace G).obj y).X, (∃ h, g.left = eqToHom h ≫ u) ∧
      ν ≫ ρ = (trivialTorsorFunctor G).map g ≫ ε) :
    ν.base ≫ s = (trivialTorsorPointedFamily G).sec V ≫ ((torsorTotalSpace G).map ν).hom := by
  obtain ⟨g, hg, h⟩ := hc
  have key := unitSection_eq_of_point G ν ρ ε hε (𝟙 V) (𝟙 V) g s u hν ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hg hu
  rw [Category.id_comp, Category.id_comp] at key
  symm
  refine (torsorTotalSpaceCartesianSquare G ρ).hom_ext ?_ ?_
  · have h₁ := congrArg (fun f => ((torsorTotalSpace G).map f).hom) h
    simp only [Functor.map_comp, Mod.comp_hom'] at h₁
    rw [Category.assoc, h₁, Category.assoc, key, reassoc_of% (trivialTorsorPointedFamily G).sec_map g]
  · have h₂ := (torsorTotalSpaceCartesianSquare G ν).w
    have h₃ := (trivialTorsorPointedFamily G).sec_π V
    rw [Category.assoc, h₂, ← Category.assoc, h₃, Category.id_comp, Category.assoc, hs,
      Category.comp_id]
end HodgeAtoms.Stack
