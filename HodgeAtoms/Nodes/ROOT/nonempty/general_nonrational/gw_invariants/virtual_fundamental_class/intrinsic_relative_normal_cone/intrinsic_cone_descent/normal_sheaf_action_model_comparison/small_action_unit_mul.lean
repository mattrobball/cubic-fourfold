module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_cell_equations

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "A(" q ", " p ", " γ ", " T ", " s ")" =>
  (scalarSectionOnTest q p T s ⋙ ((γ).app ⟨op T⟩).toFunctor)

set_option backward.isDefEq.respectTransparency false in
/-- Unit and multiplication equations on the underlying functors give the
global equations for a pointed action with the specified cells. -/
theorem normalSmallActionUnitMul
    {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom N X} {b : StackInGroupoids.Hom X (schemeStack Base)}
    {α : actionDomain X N π b ⟶ N.toSchPseudofunctor}
    {δ : X.toSchPseudofunctor ⟶ N.toSchPseudofunctor}
    {hδ : δ ≫ π ≅ 𝟙 X.toSchPseudofunctor}
    {hα : α ≫ π ≅ TauCeti.Stack.twoFiberProduct.snd.{1,0}
      (TauCeti.Stack.twoFiberProduct.snd.{1,0}
        (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) b) π ≫ π}
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
    (nM : N.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
    (r : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) → O.obj.obj (op (nM.obj z).base))
    (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := nM.obj z
      nM.obj ⟨z.base, (A(π, b, α, z.base, s)).obj z.fiber⟩ ≅
        ⟨y.base, (L.scalar y.base (r z s)).obj y.fiber⟩)
    (u : ∀ T : Scheme.{0}, 𝟭 (N.toSchPseudofunctor.obj ⟨op T⟩) ≅ A(π, b, α, T, 1))
    (hu : normalSmallUnitEquation (π := π) (b := b) (α := α) L nM r c u)
    (o : ∀ T : Scheme.{0}, A(π, b, α, T, 0) ≅
      (π.app ⟨op T⟩).toFunctor ⋙ (δ.app ⟨op T⟩).toFunctor)
    (a : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)), A(π, b, α, T, s * t) ≅ A(π, b, α, T, t) ⋙ A(π, b, α, T, s))
    (ha : normalSmallMulEquation (π := π) (b := b) (α := α) L nM r c a)
    (H : coherentComparisons X N π b δ hδ α hα u o a
      (fun f s => scalarSectionRestrictionIso X N π b f s)) :
  let act : PointedContractingA1Action X N π b :=
    { zeroSection := δ
      zeroSection_over := hδ
      action := α
      action_over := hα
      unitIso := u
      zeroIso := o
      assocIso := a
      restrictSection := fun f s => scalarSectionRestrictionIso X N π b f s
      coherence := H }
  normalGlobalScalarUnitMulCoherence act L nM r c := by
  intro act
  · exact (normalGlobalScalarUnitMulCoherence_iff act L nM r c).mpr ⟨hu.formula, ha.formula⟩

end HodgeAtoms.Stack
