module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A marked square with three scheme corners is Cartesian when every
test point of the geometric pullback comes from a unique scheme point. -/
theorem schemeCornerCartesianOfUnique {U S B : Scheme.{u}} {D : StackInGroupoids.{u}}
    {t : (schemeStack S).toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {c : (schemeStack B).toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {s : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {π : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor}
    (e : s ≫ t ≅ π ≫ c)
    (h : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (a : (schemeStack S).toSchPseudofunctor.obj V)
      (b : (schemeStack B).toSchPseudofunctor.obj V)
      (θ : (t.app V).toFunctor.obj a ⟶ (c.app V).toFunctor.obj b),
      ∃! x : (schemeStack U).toSchPseudofunctor.obj V,
        ∃ (f : (s.app V).toFunctor.obj x ⟶ a) (g : (π.app V).toFunctor.obj x ⟶ b),
          (t.app V).toFunctor.map f ≫ θ = cellAt e.hom V x ≫ (c.app V).toFunctor.map g) :
    IsTwoCartesianWithCell t c s π e := by
  refine isTwoCartesianWithCell_iff_points.mpr ⟨fun V _ _ f g _ _ =>
    HodgeAtoms.schemeStack_hom_subsingleton V f g, ?_, fun V a b θ => (h V a b θ).exists⟩
  intro V x y f g hg
  have he : x = y := (h V _ _ (cellAt e.hom V y)).unique ⟨f, g, hg⟩
    ⟨(s.app V).toFunctor.map (𝟙 y), (π.app V).toFunctor.map (𝟙 y),
      (e.hom.as.app V).toNatTrans.naturality (𝟙 y)⟩
  subst y
  exact ⟨𝟙 _, HodgeAtoms.schemeStack_hom_subsingleton V _ _,
    HodgeAtoms.schemeStack_hom_subsingleton V _ _⟩

end HodgeAtoms.Stack
