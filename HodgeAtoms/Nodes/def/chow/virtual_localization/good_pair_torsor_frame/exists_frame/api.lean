module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.descends
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.frame_stage
import HodgeAtoms.Nodes.Concepts.is_truncated_mixed_obstruction_descent.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.stage_arrow

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "Sₖ" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "qMap" X:max => stackActionQuotientForget Tgrp (X).stack (X).action
local notation "uMap(" a ", " q ")" =>
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd q (a).classifying).left
    (schemeStackMap (a).pair.torsorObject.π.left) :
      StackInGroupoids.Hom ((a).principalCover q).X (schemeStack (a).pair.torsorObject.E.left))

/-- If a compatible family of obstruction theories on the mixed spaces of `X` descends an equivariant
arrow, then at each good pair the principal cover has a frame along which the arrow of the theory
is the descent of the equivariant arrow. -/
theorem IsTruncatedMixedObstructionDescent.exists_frame {X : AffineEquivariantDMStack k r}
    {act : DmStackGroupAction (G := (Tgrp).X) X.toStackOver.X X.toStackOver.toBase}
    {C : RelativeDmCotangentPresentation X.toStackOver.toBase}
    {K : DerivedCategory (DifferentialStackModules X.toStackOver.X)}
    {φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject X.isDM.1
      (schemeStack_isDeligneMumford Sₖ).isAlgebraicStack)}
    {desc : EquivariantActionGroupoidDescent Sₖ (Tgrp).X X.isDM.1 act K
      (groupSchemeActionProduct_isDeligneMumford Tgrp X.toStackOver X.isDM.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Tgrp X.toStackOver X.isDM.1)
      (smallEtaleHasDerivedCategory _)}
    {v : ℤ} {r₁ r₀ : ℕ}
    {A : EdidinGrahamCompatibleObstructionTheories (absoluteEdidinGrahamMixedSpaces (qMap X))
      (X.comparisons v) 0 r₁ r₀}
    (hA : IsTruncatedMixedObstructionDescent X act C φ desc A)
    (a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension) :
    let M := (a.mixed (qMap X)).X
    let B := (a.mixed (absoluteEdidinGrahamMixedSpaces (qMap X)).baseAction).X
    let f : StackInGroupoids.Hom M B := (A.diagram.stage a).left
    let hM : IsDeligneMumford M := ((X.comparisons v).mixedDM a).1
    let hB : IsAlgebraicStack B := (A.stageBase a).1
    let E : @RelativePerfectObstructionTheory M B f hM hB := A.stage a
    ∃ 𝔣 : GoodPairTorsorFrame X act a,
      𝔣.Descends hM (f := f) hB E.presentation (N := DerivedCategory.Q.obj E.resolution)
        (E.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _) C φ desc := by
  intro M B f hM hB E
  exact exists_frame_of_stage (X := X) (act := act) (a := a) hM (f := f) hB E.presentation
    (N := DerivedCategory.Q.obj E.resolution) E.morphism C (K := K) φ desc
    ((truncatedMixedObstructionDescent_iff X act C φ desc A).mp hA a)

end HodgeAtoms
