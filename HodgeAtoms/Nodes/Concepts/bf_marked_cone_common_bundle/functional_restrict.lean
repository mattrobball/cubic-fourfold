module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_point_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.pullback_transport_apply
public section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open Scheme.Modules
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of an arbitrary quasi-coherent functional on the big site
commutes with restriction of the point and the module section. -/
theorem markedFunctionalRestrict {U : Scheme.{0}} (N : QuasicoherentSheaf U)
    {A B : Over U} (g : A ⟶ B)
    (x : B ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X)
    (s : Γ((pullback B.hom).obj N.obj, ⊤)) :
    (relativeSpecSymmetricAlgebraPullbackHomEquiv N A (g ≫ x)).app ⊤
        (bigSectionsRestrict N.obj g s) =
      g.left.appTop.hom ((relativeSpecSymmetricAlgebraPullbackHomEquiv N B x).app ⊤ s) := by
  let ℓ := relativeSpecSymmetricAlgebraPullbackHomEquiv N B x
  let a := pullbackComp g.left B.hom
  let b := pullbackCongr (Over.w g)
  have h : (a.hom.app N.obj ≫ b.hom.app N.obj) ≫ relativeSpecSymmetricAlgebraPullbackHomEquiv N A (g ≫ x) =
      (pullback g.left).map ℓ ≫ (pullbackObjUnitIso g.left).hom := by
    rw [relativeSpecSymmetricAlgebraPullbackHomEquiv_comp]
    simp only [a, b, ℓ, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [bigSectionsRestrict_apply]
  have ht := congrArg (fun t => Scheme.Modules.Hom.app t ⊤) h
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app (φ := (pullback g.left).map ℓ)] at ht
  refine (ConcreteCategory.congr_hom ht (g.left.pullbackSections ((pullback B.hom).obj N.obj) ⊤ s)).trans ?_
  have he := pullbackObjUnitIso_hom_app_pullbackSections g.left ⊤ (ℓ.app ⊤ s)
  rw [Scheme.Hom.appLE_eq_app] at he
  exact (congrArg (fun z => (pullbackObjUnitIso g.left).hom.app ⊤ z)
    (g.left.pullbackSections_naturality ((pullback B.hom).obj N.obj) ⊤ ℓ s)).trans he

end HodgeAtoms.Stack
