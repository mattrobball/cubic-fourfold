module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp
import all HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

universe u v₁ u₁

namespace HodgeAtoms.Stack.PointedTorsorFamily

variable {S : Scheme.{u}} {G : Grp (Over S)} {D₀ : Type u₁} [Category.{v₁} D₀]
  {β : D₀ ⥤ Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S)))}
  (s : PointedTorsorFamily β) {F F' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {A : CoherentGroupPresheafAction (yonedaGrp.obj G) F}
  {A' : CoherentGroupPresheafAction (yonedaGrp.obj G) F'}
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hF' : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F'.obj ⟨U⟩))
  (α : A.action ⟶ A'.action)

/-- Evaluation of an equivariant map is natural for postcomposition with an equivariant map. -/
theorem evaluation_obj_postcomp (d : D₀)
    (x : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj d))) :
    ((s.evaluation A' hF').ev d).obj ((coherentEquivariantMapsPostcomp G α _).obj x) =
      (Pseudofunctor.Grothendieck.map α).obj (((s.evaluation A hF).ev d).obj x) := by
  rfl

/-- Restriction of equivariant maps commutes with postcomposition. -/
theorem restrict_obj_postcomp {a b : D₀} (f : a ⟶ b)
    (x : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj b))) :
    (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A').map
        (β.map f).op).toFunctor.obj ((coherentEquivariantMapsPostcomp G α _).obj x) =
      (coherentEquivariantMapsPostcomp G α _).obj
        ((((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A).map
          (β.map f).op).toFunctor.obj x) := by
  rfl

/-- The comparison of evaluations is natural for postcomposition with an equivariant map. -/
theorem evaluation_θ_postcomp {a b : D₀} (f : a ⟶ b)
    (x : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj b)))
    (h₁ : ((s.evaluation A' hF').ev b).obj ((coherentEquivariantMapsPostcomp G α _).obj x) =
      (Pseudofunctor.Grothendieck.map α).obj (((s.evaluation A hF).ev b).obj x))
    (h₂ : (Pseudofunctor.Grothendieck.map α).obj (((s.evaluation A hF).ev a).obj
        ((((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A).map
          (β.map f).op).toFunctor.obj x)) =
      ((s.evaluation A' hF').ev a).obj
        ((((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A').map
          (β.map f).op).toFunctor.obj ((coherentEquivariantMapsPostcomp G α _).obj x))) :
    (s.evaluation A' hF').θ f ((coherentEquivariantMapsPostcomp G α _).obj x) =
      eqToHom h₁ ≫ (Pseudofunctor.Grothendieck.map α).map ((s.evaluation A hF).θ f x) ≫
        eqToHom h₂ := by
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  rfl

/-- Evaluation of a modification is natural for postcomposition with an equivariant map. -/
theorem evaluation_map_postcomp (d : D₀)
    {x y : CoherentEquivariantMaps G A ((torsorTotalSpace G).obj (β.obj d))} (ξ : x ⟶ y)
    (h₁ : ((s.evaluation A' hF').ev d).obj ((coherentEquivariantMapsPostcomp G α _).obj x) =
      (Pseudofunctor.Grothendieck.map α).obj (((s.evaluation A hF).ev d).obj x))
    (h₂ : (Pseudofunctor.Grothendieck.map α).obj (((s.evaluation A hF).ev d).obj y) =
      ((s.evaluation A' hF').ev d).obj ((coherentEquivariantMapsPostcomp G α _).obj y)) :
    ((s.evaluation A' hF').ev d).map ((coherentEquivariantMapsPostcomp G α _).map ξ) =
      eqToHom h₁ ≫ (Pseudofunctor.Grothendieck.map α).map (((s.evaluation A hF).ev d).map ξ) ≫
        eqToHom h₂ := by
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  rfl

end HodgeAtoms.Stack.PointedTorsorFamily
