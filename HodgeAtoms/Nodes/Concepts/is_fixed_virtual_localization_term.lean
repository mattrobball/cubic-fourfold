module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.localized_restricted_weight_zero_cycle
public import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "GTor" k:max r:max => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "WeightTor" k:max r:max => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "FixedStack(" k "," r "," F "," h ")" => (⟨F,
  trivialCoherentAction (yonedaGrp.obj (GTor k r)) (F).val, h⟩ : AffineEquivariantDMStack k r)

/-- The two parts of the fixed contribution share the restricted obstruction
object, its descent and the same homogeneous Behrend–Fantechi class. -/
@[blueprint "is_fixed_virtual_localization_term"]
def IsFixedVirtualLocalizationTerm {k : Type} [Field k] (r : ℕ)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    {X Y B : StackOver (Spec (CommRingCat.of k))} (hX : IsDeligneMumford X.X)
    (hY : IsAlgebraicStack Y.X) {b : ℤ} (hB : SmoothAlgebraicStackOfDimension B b)
    (i : StackOver.Hom (OnBase F) X) (j : StackOver.Hom B Y)
    (p : StackOver.Hom X Y) (q : StackOver.Hom (OnBase F) B)
    (cell : (i.left ≫ p.left : (OnBase F).X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      q.left ≫ j.left)
    (A : RelativeDmCotangentPresentation p.left)
    {K : DerivedCategory (DifferentialStackModules X.X)} (φ : K ⟶ A.cotangentObject hX hY)
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (WeightTor k r).X
      hF.1 (trivialDmStackGroupAction (WeightTor k r) F)
      ((dmStackDerivedPullback i.left hX hF.1).obj K)
      (groupSchemeActionProduct_isDeligneMumford (WeightTor k r) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (WeightTor k r) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (X' : AffineEquivariantDMStack k r)
    (π : StackInGroupoids.Hom (stackActionQuotient (GTor k r) X'.stack X'.action).X (OnBase F).X)
    (_projection : ∃ (d : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 (GTor k r)) F F
      (trivialCoherentAction (yonedaGrp.obj (GTor k r)) F.val) (𝟙 _) d),
      HEq π (trivialActionQuotientProjection (GTor k r) F d hd).left)
    (x : LocalizedEquivariantChow X') : Prop :=
  ∃ y : LocalizedEquivariantChow X',
    LocalizedRestrictedWeightZeroCycle r F hF hX hY hB i j p q cell A φ desc X' y ∧
    RestrictedMovingEulerCorrection r F hF ((dmStackDerivedPullback i.left hX hF.1).obj K) desc X' π y x

end HodgeAtoms
