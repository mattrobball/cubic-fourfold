module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorTotalSpace

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The change of two marked lifts can be read in the fixed classified
torsor. The classifying arrows must form the specified commuting triangle. -/
@[blueprint "torsor_section_change_in_classified_torsor"]
theorem torsorSectionChangeInClassifiedTorsor {S : Scheme.{u}} (G : Grp (Over S))
    {x y z : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (m : x ⟶ y) (p : x ⟶ z) (q : y ⟶ z) (triangle : m ≫ q = p)
    (s₀ : x.base ⟶ ((torsorTotalSpace G).obj x).X) (s₁ : y.base ⟶ ((torsorTotalSpace G).obj y).X)
    (g : x.base ⟶ G.X)
    (moves : g • (s₀ ≫ ((torsorTotalSpace G).map m).hom) = m.base ≫ s₁) :
    g • (s₀ ≫ ((torsorTotalSpace G).map p).hom) = m.base ≫ s₁ ≫ ((torsorTotalSpace G).map q).hom := by
  subst p
  let T := torsorTotalSpace G
  let e := (T.map q).hom
  have w := congrArg (fun v => v ≫ e) moves
  rw [IsModHom.map_smul e, Category.assoc, Category.assoc] at w
  have hcomp : ((torsorTotalSpace G).map (m ≫ q)).hom =
      ((torsorTotalSpace G).map m).hom ≫ e :=
    congrArg Mod.Hom.hom ((torsorTotalSpace G).map_comp m q)
  rw [hcomp]
  exact w

end HodgeAtoms.Stack
