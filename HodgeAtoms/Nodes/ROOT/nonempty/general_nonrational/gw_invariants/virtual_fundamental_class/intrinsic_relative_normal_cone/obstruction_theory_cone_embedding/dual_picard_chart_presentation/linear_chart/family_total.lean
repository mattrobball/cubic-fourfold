module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.section_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Pseudofunctor.CoGrothendieck (ι)
open Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck (comp_ι_map_eq ι_map_comp_eq)

namespace HodgeAtoms.Stack

/-- The restriction law of a scalar family is a square in the total
category with the scaled arrow on top and the new restriction below. -/
theorem chartScalarFamily_total_res
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
    [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    (N : SheafOfModules.{1} (ringCatSheaf O))
    (x : ∀ U : C, N.val.obj (op U) → P.obj ⟨op U⟩)
    (ρ : ∀ {U V : C} (f : V ⟶ U) (b : N.val.obj (op U)) (b' : N.val.obj (op V)),
      b' = N.val.map f.op b → (x V b' ⟶ (P.map f.op.toLoc).toFunctor.obj (x U b)))
    (D : ChartScalarFamily L N x @ρ)
    {U V : C} (f : V ⟶ U) (s : O.obj.obj (op U)) (t : O.obj.obj (op V))
    (ht : t = O.obj.map f.op s)
    (b c : N.val.obj (op U)) (b' c' : N.val.obj (op V))
    (hb : b' = N.val.map f.op b) (hc : c' = N.val.map f.op c)
    (h : c = (show (ringCatSheaf O).obj.obj (op U) from s) • b)
    (h' : c' = (show (ringCatSheaf O).obj.obj (op V) from t) • b') :
    let i : (ι P V).obj (x V b') ⟶ (ι P U).obj (x U b) := ⟨f, ρ f b b' hb⟩
    let j : (ι P V).obj (x V c') ⟶ (ι P U).obj (x U c) := ⟨f, ρ f c c' hc⟩
    normalPicardScaledArrowFrom L i s t ht ≫ (ι P U).map (D.scale U s b c h).hom =
      (ι P V).map (D.scale V t b' c' h').hom ≫ j := by
  subst t
  intro i j
  erw [normalPicardScaledArrowFrom_eq L i s _ rfl,
    comp_ι_map_eq (D.scale U s b c h).hom, ι_map_comp_eq (D.scale V _ b' c' h').hom j]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
  · rfl
  simp only [eqToHom_refl, Category.id_comp]
  erw [Category.comp_id, Category.assoc]
  exact D.restrict f s b c b' c' hb hc h h'

end HodgeAtoms.Stack
