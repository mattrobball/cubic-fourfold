module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.pullback_iso.exists.exterior_unit_is_iso.pullback_stalk.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.pullback_iso.exists.exterior_unit_is_iso.pullback_stalk.child2
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk

public section

universe u

open CategoryTheory AlgebraicGeometry

/-- For every scheme morphism, module sheaf and source point, the pullback stalk is the
extension of scalars of the target stalk, with the equivalence carrying the adjunction-unit
image of each local section to the tensor of one with its germ. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.pullback_iso.exists.exterior_unit_is_iso.pullback_stalk"]
theorem HodgeAtoms.modulePullbackStalk
    {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules) (x : X) :
    letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    letI : Module (Y.presheaf.stalk (f x)) (E.presheaf.stalk (f x)) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := Y.presheaf) E.val (f x)
    letI : Module (X.presheaf.stalk x)
        (((Scheme.Modules.pullback f).obj E).presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) ((Scheme.Modules.pullback f).obj E).val x
    ∃ e : ((Scheme.Modules.pullback f).obj E).presheaf.stalk x
        ≃ₗ[X.presheaf.stalk x]
          TensorProduct (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
            (E.presheaf.stalk (f x)),
      ∀ (U : Y.Opens) (hx : f x ∈ U) (s : E.val.obj (.op U)),
        e (((Scheme.Modules.pullback f).obj E).presheaf.germ (f ⁻¹ᵁ U) x hx
          ((Scheme.Modules.Hom.app
            ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app E) U) s)) =
          TensorProduct.tmul (Y.presheaf.stalk (f x)) (1 : X.presheaf.stalk x)
            (E.presheaf.germ U (f x) hx s) := by
  obtain ⟨c, hc⟩ := HodgeAtoms.modulePullbackStalkTensorMap f E x
  obtain ⟨e, -, he⟩ := HodgeAtoms.modulePullbackStalkTensorMapEquiv f E x c hc
  exact ⟨e, he⟩

end
