module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourcePostcompose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardConjugation.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

variable {Base : Scheme.{0}} {X Y W : StackInGroupoids.{0}}
  {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
  {pY : Y.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
  (B : HodgeAtoms.Cones.PointedContractingA1Action Y W ρ pY)
  {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{1}}
  {Pm Pn : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
  (Ln : StructureSheafLinearPicardStack J O Pn)
  (V : W.toSchPseudofunctor.CoGrothendieck ⥤ Pm.CoGrothendieck)
  (r : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) →
    O.obj.obj (op (V.obj w).base))
  (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (E : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
  (b : ∀ w, (V.obj w).base ≅ E.obj ((map u).obj ((map ρ).obj w)))

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardPostIso (c d : Pm ⟶ Pn) (γ : c ≅ d) (Rn : C ⥤ Pn.CoGrothendieck)
    (hn : IsPicardUnitSection Ln Rn)
    (h : ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := Pn) B Ln E u Rn (V ⋙ map d) b r) :
    ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := Pn) B Ln E u Rn (V ⋙ map c) b r := by
  have hbase : ∀ w,
      ((Functor.isoWhiskerLeft V
        (NatIso.ofComponents (totalModificationComponent γ)
          (totalModificationComponent_naturality γ))).hom.app w).base
        = 𝟙 ((V.obj w).base) := by
    intro w
    simp only [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      NatIso.ofComponents_hom_app, totalModificationComponent_hom,
      Pseudofunctor.CoGrothendieck.ι_map_base]
  refine chartForwardSourceConjugate B Ln (V ⋙ map c) (V ⋙ map d)
    (Functor.isoWhiskerLeft V
      (NatIso.ofComponents (totalModificationComponent γ)
        (totalModificationComponent_naturality γ))) r r u E Rn b b hn ?_ ?_ h
  · intro w
    rw [hbase w]
    exact (Category.id_comp ((b w).hom)).symm
  · intro w t
    rw [hbase w]
    exact (O.obj.map_id_apply (op ((V.obj w).base)) (r w t)).symm

end HodgeAtoms.Stack.CotangentLocal
