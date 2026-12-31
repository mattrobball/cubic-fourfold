module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_action
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_action
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.descent_raised
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

variable {S : Scheme.{0}} {W T J : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hS : IsDeligneMumford (schemeStack S)) (hT : IsDeligneMumford T)
    (p a : StackInGroupoids.Hom T (schemeStack S))
    (group : StackInGroupoids.Hom T J) (point : StackInGroupoids.Hom W J)
    (K : D[schemeStack S])
    (α : (dmStackDerivedPullback a hS hT).obj K ⟶ (dmStackDerivedPullback p hS hT).obj K)
    (t : StackInGroupoids.Hom W (schemeStack S))
    (b : (dmStackDerivedPullback t hS hW).obj K ⟶ (dmStackDerivedPullback t hS hW).obj K)

/-- The point and the two evaluation cells witnessing the node action. -/
theorem bigJFixed_node_action_iff :
    bigJFixed_node_action hW hS hT p a group point K α t b ↔
  ∃ (j : StackInGroupoids.Hom W T) (u : Cell(W,schemeStack S;j.vcomp p,t))
    (v : Cell(W,schemeStack S;j.vcomp a,t)),
    Nonempty Cell(W,J;j.vcomp group,point) ∧
    bigJFixed_target_coefficient hS hT hW p a j u v K α b := Iff.rfl

/-- Transport a node action to an isomorphic target evaluation. -/
theorem bigJFixed_node_transport {t' : StackInGroupoids.Hom W (schemeStack S)}
    (θ : Cell(W,schemeStack S;t',t))
    (hb : bigJFixed_node_action hW hS hT p a group point K α t b) :
    ∃ b' : (dmStackDerivedPullback t' hS hW).obj K ⟶ (dmStackDerivedPullback t' hS hW).obj K,
      bigJFixed_node_action hW hS hT p a group point K α t' b' ∧
      b' ≫ (dmEtaleDerivedTwoMorphism hS hW θ).hom.app K =
        (dmEtaleDerivedTwoMorphism hS hW θ).hom.app K ≫ b := by
  have he := HodgeAtoms.hom_schemeStack_eq_of_iso θ
  subst t'
  refine ⟨b, hb, ?_⟩
  rw [schemeStack_cell_eq θ (Iso.refl _), dmEtaleDerivedTwoMorphism_refl_app,
    Category.comp_id, Category.id_comp]

end HodgeAtoms.Stack
