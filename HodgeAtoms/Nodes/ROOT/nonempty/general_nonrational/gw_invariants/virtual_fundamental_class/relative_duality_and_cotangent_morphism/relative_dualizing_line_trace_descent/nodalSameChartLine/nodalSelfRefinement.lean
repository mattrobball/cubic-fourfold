module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescent
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalUnitSquarePasting

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁ w

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

theorem nodalSelfRefinement {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (W : NodalSchemeChart f) :
    ∃ r : NodalChartRefinement W W, r.baseMap = 𝟙 W.base ∧
      r.curveMap = 𝟙 W.curve := by
  set ιC : Cell(schemeStack W.curve, schemeStack W.curve;
      schemeStackMap (𝟙 W.curve),
      Pseudofunctor.StrongTrans.id (schemeStack W.curve).toSchPseudofunctor) :=
    eqToIso (schemeStackMap_id_eq (X := W.curve)) with hιCdef
  set ιT : Cell(schemeStack W.base, schemeStack W.base;
      schemeStackMap (𝟙 W.base),
      Pseudofunctor.StrongTrans.id (schemeStack W.base).toSchPseudofunctor) :=
    eqToIso (schemeStackMap_id_eq (X := W.base)) with hιTdef
  set ℓU : Cell(schemeStack W.curve, X;
      (schemeStackMap (𝟙 W.curve)).vcomp W.toCurve, W.toCurve) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ιC W.toCurve ≪≫
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) W.toCurve) with hℓUdef
  set ℓT : Cell(schemeStack W.base, S;
      (schemeStackMap (𝟙 W.base)).vcomp W.toBase, W.toBase) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ιT W.toBase ≪≫
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) W.toBase) with hℓTdef
  refine ⟨{ baseMap := 𝟙 W.base
            curveMap := 𝟙 W.curve
            cartesian := IsPullback.of_id_fst
            baseCell := ℓT
            curveCell := ℓU
            coheres := ?_ }, rfl, rfl⟩
  exact nodalUnitSquarePasting (B := SchPseudofunctor.{u})
    (p := schemeStackMap W.family) (x := W.toCurve) (s := W.toBase) (f := f)
    (schemeStackMap_id_eq (X := W.curve)) (schemeStackMap_id_eq (X := W.base))
    (cartesianSquareCell W.cartesian)
    (schemeNodalSquareCell (IsPullback.of_id_fst (f := W.family)))
    (subsingleton_strongTrans_hom_schemeStack (C := W.curve) (T := W.base) _ _)

end HodgeAtoms
