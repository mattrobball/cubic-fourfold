module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_atlas
import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Two torsors with equivariant maps to an action, joined by an arrow, have isomorphic values at
matching sections. The section of the first is known only through its image in a third torsor. The
section of the second is the image of the unit section of a trivial torsor. -/
theorem value_iso_of_torsorMarking {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {w₁ w₂ : StackActionQuotientTotal G A} (κ : w₁ ⟶ w₂)
    {V U : Over S} {y : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (m : (trivialTorsorFunctor G).obj V ⟶ w₂.base)
    (ν : (trivialTorsorFunctor G).obj V ⟶ w₁.base) [IsIso ν.base] (hν : ν ≫ κ.base = m)
    (ρ : w₁.base ⟶ y) (ε : (trivialTorsorFunctor G).obj U ⟶ y) (g : V ⟶ U)
    (hg : ν ≫ ρ = (trivialTorsorFunctor G).map g ≫ ε)
    (s : w₁.base.base ⟶ ((torsorTotalSpace G).obj w₁.base).X)
    (hs : s ≫ w₁.base.fiber.π = 𝟙 _)
    (hu : ν.base ≫ s ≫ ((torsorTotalSpace G).map ρ).hom =
      ((trivialTorsorFunctor G).map g).base ≫ (trivialTorsorPointedFamily G).sec U ≫
        ((torsorTotalSpace G).map ε).hom) :
    ∃ e : (⟨w₁.base.base, coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w₁.base)
          w₁.base.base s w₁.fiber⟩ : F.CoGrothendieck) ≅
        ⟨((trivialTorsorFunctor G).obj V).base,
          coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w₂.base)
            ((trivialTorsorFunctor G).obj V).base
            ((trivialTorsorPointedFamily G).sec V ≫ ((torsorTotalSpace G).map m).hom) w₂.fiber⟩,
      e.hom.base = inv ν.base := by
  have key : (trivialTorsorPointedFamily G).sec V ≫ ((torsorTotalSpace G).map ν).hom =
      ν.base ≫ s := by
    refine (torsorTotalSpaceCartesianSquare G ρ).hom_ext ?_ ?_
    · have h₁ := congrArg (fun f => ((torsorTotalSpace G).map f).hom) hg
      simp only [Functor.map_comp, Mod.comp_hom'] at h₁
      rw [Category.assoc, h₁, Category.assoc, hu, reassoc_of% (trivialTorsorPointedFamily G).sec_map g]
    · have h₂ := (torsorTotalSpaceCartesianSquare G ν).w
      have h₃ := (trivialTorsorPointedFamily G).sec_π V
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₃)).trans ?_
      exact (Category.id_comp _).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hs).trans (Category.comp_id _))).symm
  have hm : s ≫ ((torsorTotalSpace G).map κ.base).hom =
      inv ν.base ≫ (trivialTorsorPointedFamily G).sec V ≫ ((torsorTotalSpace G).map m).hom := by
    rw [IsIso.eq_inv_comp, ← hν, Functor.map_comp]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) key.symm)).trans
      (Category.assoc _ _ _)
  exact value_iso_of_equivariantMap G A hF ((torsorTotalSpace G).map κ.base) w₁.fiber w₂.fiber
    κ.fiber (asIso ν.base).symm s _ hm

end HodgeAtoms.Stack
