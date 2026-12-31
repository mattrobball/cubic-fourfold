module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_evaluation

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w z
set_option backward.isDefEq.respectTransparency false

/-- Evaluate a given diagram in the total category of a strict diagram,
retaining the original fibre arrows in the comparison. -/
theorem StrictEvaluation.sectionFunctorOfTotal {C : Type*} [Category C] {D : Type*} [Category D]
    {K : Cᵒᵖ ⥤ Cat.{w,z}} {E B : Type*} [Category E] [Category B]
    {p : E ⥤ B} (W : D ⥤ (strictPseudofunctor K).CoGrothendieck)
    (V : StrictEvaluation K (W ⋙ Pseudofunctor.CoGrothendieck.forget _) p)
    (hK : ∀ c, IsGroupoid (K.obj c)) :
    ∃ (T : Dᵒᵖ ⥤ E) (i : ∀ a, T.obj (op a) ≅ (V.ev a).obj (W.obj a).fiber),
      (∀ a, ∃ h, (i a).hom = eqToHom h) ∧
      ∀ {a b} (f : a ⟶ b),
        T.map f.op ≫ (i a).hom ≫ (V.ev a).map (W.map f).fiber =
          (i b).hom ≫ V.θ f (W.obj b).fiber := by
  let L : StrictLiftData K (W ⋙ Pseudofunctor.CoGrothendieck.forget _) :=
    { pt := fun d => (W.obj d).fiber
      hom := fun f => (W.map f).fiber
      id_obj := fun d => V.id_obj d _
      comp_obj := fun f g => V.comp_obj f g _
      hom_id := by
        intro d
        have h : ∀ (n : W.obj d ⟶ W.obj d), n = 𝟙 _ →
            ∀ e : (K.map n.base.op).toFunctor.obj (W.obj d).fiber = (W.obj d).fiber,
              n.fiber = eqToHom e.symm := by
          rintro _ rfl e
          exact strictPseudofunctor_mapId_inv_app K _ _
        exact h _ (W.map_id d) (V.id_obj d (W.obj d).fiber)
      hom_comp := by
        intro a b c f g
        exact strictPseudofunctor_map_comp_fiber K _ _ _ (W.map_comp f g)
          (𝟭 _) (V.comp_obj f g (W.obj c).fiber) }
  exact V.sectionFunctor L hK

end HodgeAtoms.Stack
