module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_relative_data
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.fundamental
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_is_separated_dm_finite_type

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- The principal cover of a separated finite type mixed stage and its
kernel pair are separated finite type Deligne–Mumford stacks. -/
theorem goodPairPrincipalFiniteType {r : ℕ} {v d : ℤ} {Q : StackOver S₀}
    (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (q : StackOver.Hom Q (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S₀))))
    (hM : IsSeparatedDMFiniteType (a.mixed q)) :
    IsSeparatedDMFiniteType (a.principalCover q) ∧
    IsSeparatedDMFiniteType (StackOver.twoFibreProduct (a.principalProjection q)
      (a.principalProjection q)) := by
  have := a.pair.separated
  have := a.pair.finiteType
  have := a.pair.quasiCompact
  let _ := a.pair.torsorObject.act
  have : IsAffineHom (Grp.X GTor(r)).hom := splitTorus_isAffineHom (K := ℂ) r
  have : IsFppfGTorsor (G := Grp.X GTor(r)) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
  have := fppfTorsor_isAffineHom (G := Grp.X GTor(r)) a.pair.torsorObject.π
  have := (goodPairTorsor_smoothSurjective a).1
  have hQ := schemeStackSeparatedDMFiniteType a.pair.quotient
  have hE : IsSeparatedDMFiniteType (schemeOverStack a.pair.torsorObject.E) := by
    have : IsSeparated a.pair.torsorObject.E.hom := by rw [← Over.w a.pair.torsorObject.π]; infer_instance
    have : QuasiCompact a.pair.torsorObject.E.hom := by rw [← Over.w a.pair.torsorObject.π]; infer_instance
    have : LocallyOfFiniteType a.pair.torsorObject.E.hom := by rw [← Over.w a.pair.torsorObject.π]; infer_instance
    exact schemeStackSeparatedDMFiniteType _
  have hP : IsSeparatedDMFiniteType (a.principalCover q) := by
    unfold EdidinGrahamStablePair.principalCover
    exact twoFibreProduct_isSeparatedDMFiniteType_of_isTwoCartesian hQ hE hM _ _
  exact ⟨hP, twoFibreProduct_isSeparatedDMFiniteType_of_isTwoCartesian hM hP hP _ _⟩

end HodgeAtoms.Stack
