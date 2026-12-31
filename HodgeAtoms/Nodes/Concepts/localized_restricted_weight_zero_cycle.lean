module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.restricted_weight_zero_cycle
public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class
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

/-- Localize the homogeneous virtual class of the restricted weight-zero
arrow in the degree prescribed by the base dimension and the fixed ranks. -/
@[blueprint "localized_restricted_weight_zero_cycle"]
def LocalizedRestrictedWeightZeroCycle {k : Type} [Field k] (r : ℕ)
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
    (X' : AffineEquivariantDMStack k r) (y' : LocalizedEquivariantChow X') : Prop :=
  ∃ (r₁ r₀ : ℕ) (y : EquivariantChowGroup FixedStack(k,r,F,hF) (b + (r₀ : ℤ) - r₁)),
    RestrictedWeightZeroCycle r F hF hX hY hB i j p q cell A φ desc r₁ r₀ y ∧
    HEq y' (localizedHomogeneousChowClass FixedStack(k,r,F,hF) (b + (r₀ : ℤ) - r₁) y)

end HodgeAtoms
