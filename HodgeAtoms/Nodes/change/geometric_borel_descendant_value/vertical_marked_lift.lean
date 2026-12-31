module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_section_bijective
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_torsor_arrow
import HodgeAtoms.Nodes.def.stack_layer.equivariant_unit_functor

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false

/-- Evaluation lifts arrows uniquely when the marked sections agree
in the target torsor and the compatible presentation arrows lift uniquely. -/
theorem markedTorsorSectionLift {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {D : Type*} [Category D] (W : D ⥤ StackActionQuotientTotal G A)
    (s : PointedTorsorFamily (G := G) (W ⋙ Pseudofunctor.CoGrothendieck.forget _))
    {t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (r : W ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t) :
    let X (a : D) : F.CoGrothendieck :=
      ⟨(W.obj a).base.base, coherentEquivariantMap_at G A
        ((torsorTotalSpace G).obj (W.obj a).base) _ (s.sec a) (W.obj a).fiber⟩
    ∃ (L : D ⥤ F.CoGrothendieck) (h : ∀ a, L.obj a = X a),
      (∀ {a b} (f : a ⟶ b),
        (eqToHom (h a).symm ≫ L.map f ≫ eqToHom (h b)).base = (W.map f).base.base) ∧
      ∀ {a b : D} {I : Type*} (f : I → (a ⟶ b))
        (g : X a ⟶ X b),
        s.sec a ≫ ((torsorTotalSpace G).map (r.app a)).hom =
          g.base ≫ s.sec b ≫ ((torsorTotalSpace G).map (r.app b)).hom →
        (∀ n : W.obj a ⟶ W.obj b, n.base.base = g.base → n.base ≫ r.app b = r.app a →
          ∃! i, W.map (f i) = n) →
        ∃! i, eqToHom (h a).symm ≫ L.map (f i) ≫ eqToHom (h b) = g := by
  intro X
  obtain ⟨L,h,hb,hl⟩ := pointedTorsorSectionBijective G A hF W s
  refine ⟨L,h,hb,?_⟩
  intro a b I f g he hn
  refine hl f g.base (fun m => m ≫ r.app b = r.app a) ?_ ?_ hn g rfl
  · apply pointedTorsorArrowUnique G (s.sec a) (s.sec_π a) (s.sec b) (s.sec_π b)
      g.base (r.app a) (r.app b) _ he
    have hp (i : D) : (s.sec i ≫ ((torsorTotalSpace G).map (r.app i)).hom) ≫
        t.fiber.π = (r.app i).base := by
      exact (Category.assoc _ _ _).trans ((congrArg (s.sec i ≫ ·)
        (torsorTotalSpace_map_π (G := G) (r.app i))).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (r.app i).base) (s.sec_π i)).trans (Category.id_comp _))))
    exact (congrArg (g.base ≫ ·) (hp b).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.fiber.π) he.symm).trans (hp a)))
  · intro i
    exact (r.naturality (f i)).trans (Category.comp_id _)

end HodgeAtoms.Stack
