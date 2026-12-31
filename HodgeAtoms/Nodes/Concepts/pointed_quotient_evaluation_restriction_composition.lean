module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.pointed_quotient_evaluation_restriction
import HodgeAtoms.Nodes.Concepts.quotient_evaluation_composite_triangle

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] pointedQuotientEvaluationRestriction

/-- The two restrictions of a compatible pointed diagram compose in test
order. The intermediate fibre modification cancels by its own naturality. -/
@[blueprint "pointed_quotient_evaluation_restriction_composition"]
theorem pointedQuotientEvaluationRestrictionComposition {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {x y z : StackActionQuotientTotal G A} (m : x ⟶ y) (n : y ⟶ z)
    {U V W : Over S} (b : U ⟶ V) (c : V ⟶ W) :
    let u := (torsorTotalSpace G).map m.base
    let v := (torsorTotalSpace G).map n.base
    let w := (torsorTotalSpace G).map (m.base ≫ n.base)
    ∀ (s : U ⟶ ((torsorTotalSpace G).obj x.base).X) (t : V ⟶ ((torsorTotalSpace G).obj y.base).X)
      (p : W ⟶ ((torsorTotalSpace G).obj z.base).X)
      (hm : b ≫ t = s ≫ u.hom) (hn : c ≫ p = t ≫ v.hom),
      let hc : (b ≫ c) ≫ p = s ≫ w.hom := by
        have hw : w = u ≫ v := (torsorTotalSpace G).map_comp m.base n.base
        rw [hw, Category.assoc, hn, ← Category.assoc, hm, Category.assoc]
        rfl
      (pointedQuotientEvaluationRestriction G A hF n c t p hn).val ≫
        (pointedQuotientEvaluationRestriction G A hF m b s t hm).val =
        (pointedQuotientEvaluationRestriction G A hF (m ≫ n) (b ≫ c) s p hc).val := by
  intro u v w s t p hm hn hc
  let rm := pointedQuotientEvaluationRestriction G A hF m b s t hm
  let rn := pointedQuotientEvaluationRestriction G A hF n c t p hn
  let rc := pointedQuotientEvaluationRestriction G A hF (m ≫ n) (b ≫ c) s p hc
  exact rc.property.2.2 _ (quotientEvaluationCompositeTriangle G A m n b c s t p hm hn
    rm.val rn.val rm.property.1 rn.property.1)

end HodgeAtoms.Stack
