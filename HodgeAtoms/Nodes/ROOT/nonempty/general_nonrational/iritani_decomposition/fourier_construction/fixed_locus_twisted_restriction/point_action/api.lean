module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_action
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_action
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

variable {S : Scheme.{0}} (Q : FppfSliceStack S) (hM : IsDeligneMumford (OnBase Q).X)
  (W : D[(OnBase Q).X])
variable (e : EquivariantActionGroupoidDescent S ((splitTorusOver S (ULift.{0} (Fin 1)))).X hM (trivialDmStackGroupAction (splitTorusOver S (ULift.{0} (Fin 1))) Q)
  W (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{0} (Fin 1))) (OnBase Q) hM) (smallEtaleHasDerivedCategory _)
  (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{0} (Fin 1))) (OnBase Q) hM) (smallEtaleHasDerivedCategory _))
  (σ : StackInGroupoids.Hom (OnBase Q).X ((groupSchemeActionProduct ((splitTorusOver S (ULift.{0} (Fin 1)))).X (OnBase Q)).X))
  (c : (trivialActionDescentPullback 1 Q hM) ⋙ dmStackDerivedPullback σ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{0} (Fin 1))) (OnBase Q) hM) hM ≅ 𝟭 D[(OnBase Q).X])

/-- Evaluation is the conjugate of the pullback of the descent automorphism. -/
theorem bigJFixed_pointAction_eq : bigJFixed_pointAction Q hM W e σ c =
  (c.app W).inv ≫ (dmStackDerivedPullback σ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{0} (Fin 1))) (OnBase Q) hM) hM).map (trivialActionDescentAut 1 Q hM W e).hom ≫
    (c.app W).hom := by
  unfold bigJFixed_pointAction
  rfl

end HodgeAtoms.Stack
