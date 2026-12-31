module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.descent_raised
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public section
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Transport of the value at a section depends only on the comparison
of its two target maps to the scheme stack. -/
theorem bigJFixed_mapValue_transport {Q U : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (hQ : IsDeligneMumford Q) (hU : IsDeligneMumford U) (hY : IsDeligneMumford (schemeStack Y))
    (π : StackInGroupoids.Hom U Q) (F : StackInGroupoids.Hom U (schemeStack Y))
    (s : StackInGroupoids.Hom Q U)
    (c : Cell(Q, Q; Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor, s.vcomp π))
    {t t' : StackInGroupoids.Hom Q (schemeStack Y)}
    (η : Cell(Q, schemeStack Y; s.vcomp F, t)) (η' : Cell(Q, schemeStack Y; s.vcomp F, t'))
    (θ : Cell(Q, schemeStack Y; t, t')) (Z : D[schemeStack Y]) :
    mapValue hQ hU hY π F s c η' Z =
      mapValue hQ hU hY π F s c η Z ≫ (dmEtaleDerivedTwoMorphism hY hQ θ).hom.app Z := by
  rw [schemeStack_cell_eq η' (η ≪≫ θ), mapValue_eq, mapValue_eq, mapEvaluation_eq,
    mapEvaluation_eq, dmEtaleDerivedTwoMorphism_trans_app]
  simp only [Category.assoc]

end HodgeAtoms.Stack
