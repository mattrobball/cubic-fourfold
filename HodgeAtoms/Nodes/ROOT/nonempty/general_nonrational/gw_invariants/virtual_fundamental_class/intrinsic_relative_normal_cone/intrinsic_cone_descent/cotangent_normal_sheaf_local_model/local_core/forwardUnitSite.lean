module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalModuleActionOfTotal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinearModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardActionSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_site.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSiteReflect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scalar_total_origin
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

open HodgeAtoms.Cones
open TauCeti.Stack.twoFiberProduct (fst snd)
namespace HodgeAtoms.Stack
namespace CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardUnitSite {Base : Scheme.{0}} {X Y W : StackInGroupoids.{0}}
    {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (B : PointedContractingA1Action Y W ρ pY)
    {A D : Type*} [Category* A] [Category* D]
    {F : LocallyDiscrete Aᵒᵖ ⥤ᵖ Cat.{1,2}}
    (T : Aᵒᵖ ⥤ CommRingCat.{1})
    {J : GrothendieckTopology F.CoGrothendieck} {K : GrothendieckTopology D}
    (e : F.CoGrothendieck ≌ D) (he : e.functor.inducedTopology K = J)
    (hT : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget F).op ⋙ T)) (O : Sheaf K CommRingCat.{1})
    (θ : ((Pseudofunctor.CoGrothendieck.forget F).op ⋙ T) ≅ e.functor.op ⋙ O.obj)
    (Q : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{1,2}) (M : StructureSheafLinearPicardStack K O Q)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck)
    (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    let P := e.functor.op.toPseudofunctor.comp Q
    let Ψ := coGrothendieckPrecomp e.functor Q
    let L := (linearPicard_siteEquivalence e he ⟨_, hT⟩ O θ Q M).choose
    ∀ (V : W.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
      (b : ∀ w, (V.obj w).base ≅ E.obj ((map u).obj ((map ρ).obj w)))
      (r : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) → ((Pseudofunctor.CoGrothendieck.forget F).op ⋙ T).obj (op (V.obj w).base)),
      (∀ R' : D ⥤ Q.CoGrothendieck, IsPicardUnitSection M R' →
      ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := Q) B M (E ⋙ e.functor) u R'
        (V ⋙ Ψ) (fun w => e.functor.mapIso (b w))
        (fun w t => θ.hom.app (op (V.obj w).base) (r w t))) →
      ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := P) B L E u (map (scalarZeroSection L) ⋙ totalStackComparison P) V b r := by
  intro P Ψ L V b r h
  obtain ⟨R', hR'⟩ := exists_picardTotalUnit M
  exact chartForwardSiteReflect (X := X) (Y := Y) (W := W) B e he ⟨_, hT⟩ O θ Q M E u
    (map (scalarZeroSection L) ⋙ totalStackComparison P) R' V b r
    ⟨fun _ => rfl, fun f => heq_of_eq (scalarZeroSection_total_map L f)⟩ hR' (h R' hR')

end CotangentLocal
end HodgeAtoms.Stack
