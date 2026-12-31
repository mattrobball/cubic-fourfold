module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_restriction
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_restriction_composition

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] pointedQuotientEvaluationRestriction

/-- Restriction at corresponding points respects a square of quotient arrows. -/
theorem mixedPointedSquare {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {x y z w : StackActionQuotientTotal G A}
    (a : x ⟶ y) (b : y ⟶ w) (c : x ⟶ z) (d : z ⟶ w)
    {X Y Z W : Over S} (i : X ⟶ Y) (j : Y ⟶ W) (k : X ⟶ Z) (l : Z ⟶ W)
    (t : X ⟶ ((torsorTotalSpace G).obj x.base).X)
    (u : Y ⟶ ((torsorTotalSpace G).obj y.base).X)
    (v : Z ⟶ ((torsorTotalSpace G).obj z.base).X)
    (s : W ⟶ ((torsorTotalSpace G).obj w.base).X)
    (ha : i ≫ u = t ≫ ((torsorTotalSpace G).map a.base).hom)
    (hb : j ≫ s = u ≫ ((torsorTotalSpace G).map b.base).hom)
    (hc : k ≫ v = t ≫ ((torsorTotalSpace G).map c.base).hom)
    (hd : l ≫ s = v ≫ ((torsorTotalSpace G).map d.base).hom)
    (h : a ≫ b = c ≫ d) (h' : i ≫ j = k ≫ l) :
    (pointedQuotientEvaluationRestriction G A hF b j u s hb).val ≫
      (pointedQuotientEvaluationRestriction G A hF a i t u ha).val =
    (pointedQuotientEvaluationRestriction G A hF d l v s hd).val ≫
      (pointedQuotientEvaluationRestriction G A hF c k t v hc).val := by
  have aux (m n : x ⟶ w) (f g : X ⟶ W)
      (hm : f ≫ s = t ≫ ((torsorTotalSpace G).map m.base).hom)
      (hn : g ≫ s = t ≫ ((torsorTotalSpace G).map n.base).hom)
      (e : m = n) (e' : f = g) :
      (pointedQuotientEvaluationRestriction G A hF m f t s hm).val =
        (pointedQuotientEvaluationRestriction G A hF n g t s hn).val := by
    subst n g
    rfl
  rw [pointedQuotientEvaluationRestrictionComposition, pointedQuotientEvaluationRestrictionComposition]
  exact aux _ _ _ _ _ _ h h'
end HodgeAtoms.Stack
