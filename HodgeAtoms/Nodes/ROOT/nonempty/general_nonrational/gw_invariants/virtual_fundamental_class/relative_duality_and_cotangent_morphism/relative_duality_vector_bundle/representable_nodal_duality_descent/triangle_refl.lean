module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1

/-- The derived triangle comparison attached to an identity 2-cell is the inverse of the
selected composition comparison. -/
theorem triangleRefl
    {X Y Z : StackInGroupoids.{u}}
    (k : StackInGroupoids.Hom Y X) (i : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) :
    dmEtaleDerivedTriangleComparison k i (i.vcomp k) (Iso.refl _) hY hX hZ =
      (dmDerivedPullbackCompIso k i hX hY hZ).symm := by
  obtain ⟨-, -, -, -, -, -, -, e⟩ :=
    (HodgeAtoms.Stack.dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec)
  rw [dmEtaleDerivedTriangleComparison_eq, e hX hY hZ k i]
  have htwo : dmEtaleDerivedTwoMorphism hX hZ
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (i.vcomp k)) = Iso.refl _ := by
    apply Iso.ext
    apply NatTrans.ext
    funext K
    exact HodgeAtoms.Stack.dmEtaleDerivedTwoMorphism_refl_app hX hZ (i.vcomp k) K
  rw [htwo, Iso.trans_refl]

end HodgeAtoms
