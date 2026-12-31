module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_atlas
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.chain

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- An arrow of torsors from a trivial torsor, over an identification of the test, matches a section
of the target with the unit section. Both sections are compared in a third torsor, where they are
given by the same point of the total space. -/
theorem unitSection_eq_of_point {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {V V₁ V₂ : Over S} {w y : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (ν : (trivialTorsorFunctor G).obj V ⟶ w) (ρ : w ⟶ y)
    (ε : (trivialTorsorFunctor G).obj ((torsorTotalSpace G).obj y).X ⟶ y)
    (hε : (trivialTorsorPointedFamily G).sec ((torsorTotalSpace G).obj y).X ≫ ((torsorTotalSpace G).map ε).hom =
      (eqToHom (trivialTorsorFunctor_forget G)).app ((torsorTotalSpace G).obj y).X)
    (g : V ⟶ V₁) (g₁ : V₁ ⟶ V₂) (g₂ : V₂ ⟶ ((torsorTotalSpace G).obj y).X) (s : w.base ⟶ ((torsorTotalSpace G).obj w).X)
    {T : Scheme.{u}} (u : T ⟶ ((torsorTotalSpace G).obj y).X.left) (hν : ∃ h, ν.base.left = eqToHom h)
    (hg : ∃ h, g.left = eqToHom h) (hg₁ : ∃ h, g₁.left = eqToHom h)
    (hg₂ : ∃ h, g₂.left = eqToHom h ≫ u)
    (hs : ∃ h, (s ≫ ((torsorTotalSpace G).map ρ).hom).left = eqToHom h ≫ u) :
    ν.base ≫ s ≫ ((torsorTotalSpace G).map ρ).hom =
      ((trivialTorsorFunctor G).map (g ≫ g₁ ≫ g₂)).base ≫
        (trivialTorsorPointedFamily G).sec ((torsorTotalSpace G).obj y).X ≫
        ((torsorTotalSpace G).map ε).hom := by
  have hd := (eqToHom (trivialTorsorFunctor_forget G)).naturality (g ≫ g₁ ≫ g₂)
  have hd' : ∃ h, ((eqToHom (trivialTorsorFunctor_forget G)).app V).left = eqToHom h :=
    ⟨_, (congrArg (Over.forget S).map (eqToHom_app (trivialTorsorFunctor_forget G) V)).trans
      (eqToHom_map (Over.forget S) _)⟩
  rw [hε]
  refine Eq.trans ?_ hd.symm
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := hg₂
  apply Over.OverMorphism.ext
  have hl : (ν.base ≫ s ≫ ((torsorTotalSpace G).map ρ).hom).left =
      (ν.base.left ≫ eqToHom a) ≫ u :=
    (congrArg (ν.base.left ≫ ·) ha).trans (Category.assoc _ _ _).symm
  have hr : ((eqToHom (trivialTorsorFunctor_forget G)).app V ≫ (g ≫ g₁ ≫ g₂)).left =
      (((eqToHom (trivialTorsorFunctor_forget G)).app V).left ≫ g.left ≫ g₁.left ≫ eqToHom b) ≫
        u := by
    simp only [Category.assoc, ← hb, Over.comp_left]
  refine hl.trans (Eq.trans ?_ hr.symm)
  exact comp_congr_of_eqToHom (eqToHom_comp_of hν ⟨_, rfl⟩) (eqToHom_comp_of hd'
    (eqToHom_comp_of hg (eqToHom_comp_of hg₁ ⟨_, rfl⟩))) u

end HodgeAtoms.Stack
