module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

/-- Pulling back the map coefficient, changing the parentheses, and
undoing the composite comparison gives the curve triangle comparison. -/
theorem bigJFixed_arm_associator {X Z U : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z) (hU : IsDeligneMumford U)
    (F : StackInGroupoids.Hom X U) (θ : StackInGroupoids.Hom Z X)
    (k₀ : StackInGroupoids.Hom Z Z) (K : DerivedCategory (DifferentialStackModules U)) :
    let A := (dmStackDerivedPullback F hU hX).obj K
    let μ := dmEtaleDerivedTriangleComparison θ k₀ (k₀.vcomp θ) (Iso.refl _) hZ hX hZ
    let c := dmDerivedPullbackCompIso F θ hU hX hZ
    let d := dmDerivedPullbackCompIso F (k₀.vcomp θ) hU hX hZ
    let b := dmDerivedPullbackCompIso (θ.vcomp F) k₀ hU hZ hZ
    let a := Bicategory.associator (B := SchPseudofunctor.{0}) k₀ θ F
    (dmStackDerivedPullback k₀ hZ hZ).map (c.inv.app K) ≫ b.inv.app K ≫
        (dmEtaleDerivedTwoMorphism hU hZ a.symm).hom.app K ≫ d.hom.app K =
      μ.hom.app A := by
  intro A μ c d b a
  have h := dmDerivedPullbackCompIso_assoc_app hU hX hZ hZ F θ k₀ K
  obtain ⟨-, -, -, -, -, -, -, hc⟩ := dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec
  unfold μ
  rw [dmEtaleDerivedTriangleComparison_eq, hc, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    dmEtaleDerivedTwoMorphism_refl_app, Category.comp_id, dmEtaleDerivedTwoMorphism_symm_hom_app]
  apply (cancel_epi ((dmDerivedPullbackCompIso θ k₀ hX hZ hZ).hom.app A)).mp
  apply (cancel_epi (d.hom.app K)).mp
  erw [Iso.hom_inv_id_app, Category.comp_id, ← Category.assoc (d.hom.app K)]
  erw [← h]
  simp only [c, d, b, a, Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc]

end HodgeAtoms
