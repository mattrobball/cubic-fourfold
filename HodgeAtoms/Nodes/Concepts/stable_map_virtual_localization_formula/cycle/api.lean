module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_restricted_virtual_localization_term
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.moving.api
public import HodgeAtoms.Nodes.Concepts.a33e322483824102c5c221fa
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent
import all HodgeAtoms.Nodes.Concepts.absolute_restricted_virtual_localization_term
import all HodgeAtoms.Nodes.Concepts.is_fixed_virtual_localization_term
import all HodgeAtoms.Nodes.Concepts.localized_restricted_weight_zero_cycle
import all HodgeAtoms.Nodes.Concepts.restricted_weight_zero_cycle
import all HodgeAtoms.Nodes.Concepts.is_weight_zero_virtual_cycle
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
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

section FixedCycle
variable {k : Type} [Field k] {r : ℕ}

set_option quotPrecheck false in
local notation "OverStack" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

variable (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (OverStack F))
    {X Y B : StackOver (Spec (CommRingCat.of k))} (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
    {b : ℤ} (hB : SmoothAlgebraicStackOfDimension B b)
    (i : StackOver.Hom (OverStack F) X) (j : StackOver.Hom B Y)
    (p : StackOver.Hom X Y) (q : StackOver.Hom (OverStack F) B)
    (cell : (i.left ≫ p.left : (OverStack F).X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      q.left ≫ j.left)
    (A : RelativeDmCotangentPresentation p.left) (C : RelativeDmCotangentPresentation q.left)
    {K : DerivedCategory (DifferentialStackModules X.X)} (φ : K ⟶ A.cotangentObject hX hY)
    {desc : _}
    (W : SplitTorusWeightSummandsObjData r F hF.1 ((dmStackDerivedPullback i.left hX hF.1).obj K) desc)
    (P : GlobalTwoTermPresentation (OverStack F).X hF.1 (W.summand 1))


set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary Behrend–Fantechi class of the zero-weight obstruction
morphism, lifted along the trivial action on the fixed stack. -/

theorem restrictedWeightZeroCycle_of_cone (r₁ r₀ : ℕ)
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation
      (𝟙 (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
      (𝟙 _) d) :
    let φ₀ := fixedFullObstructionWeightZeroMorphism (hX := hX) (hS := hY) (hB := hB.1)
      i.left j.left cell A C φ W
    ∀ (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ₀))
      (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ₀)),
      let E := @relativeObstructionTheoryOfTwoTermMorphism _ _ _ hF.1 hB.1 C _ P φ₀ h₀ h₁
      BehrendFantechiConeWitness hF hB q E r₁ r₀ →
        ∃ y, RestrictedWeightZeroCycle r F hF hX hY hB i j p q cell A φ desc r₁ r₀ y := by
  intro φ₀ h₀ h₁ E H
  exact ⟨fixedWeightVirtualClass F hF hX hY hB i j p q cell A C φ W P r₁ r₀ hd h₀ h₁ H,
    C, W, P, d, hd, h₀, h₁, H, rfl⟩
end FixedCycle

/-- Build the absolute term from the homogeneous weight-zero cycle
and a two-term equivariant presentation of the restriction. -/
theorem absoluteRestrictedVirtualLocalizationTerm_of_fixed {k : Type} [Field k] (r : ℕ)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    {X : StackOver (Spec (CommRingCat.of k))} (hX : IsDeligneMumford X.X)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of k))))
    (i : StackOver.Hom (OnBase F) X) (A : RelativeDmCotangentPresentation X.toBase)
    {K : DerivedCategory (DifferentialStackModules X.X)} (φ : K ⟶ A.cotangentObject hX hS)
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (G(k,r)).X
      hF.1 (trivialDmStackGroupAction G(k,r) F) ((dmStackDerivedPullback i.left hX hF.1).obj K)
      (groupSchemeActionProduct_isDeligneMumford G(k,r) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford G(k,r) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
      (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
      (trivialDmStackGroupAction G(k,r) F)
      (groupSchemeActionProduct_isDeligneMumford G(k,r) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford G(k,r) (OnBase F) hF.1)
      ((dmStackDerivedPullback i.left hX hF.1).obj K) desc)
    (hV : ∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l)) :
    let S := Spec (CommRingCat.of k)
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let q : StackOver.Hom (OnBase F) base := StackOver.Hom.mk' (OnBase F).toBase (fun _ _ => rfl)
    let hB := fieldBase_smoothAlgebraicStackOfDimension k
    let cell : (i.left ≫ X.toBase : (OnBase F).X.toSchPseudofunctor ⟶ base.X.toSchPseudofunctor) ≅
        (OnBase F).toBase ≫ 𝟙 _ :=
      eqToIso (Over.w i) ≪≫ (Pseudofunctor.StrongTrans.rightUnitor (OnBase F).toBase).symm
    let p : StackOver.Hom X base := StackOver.Hom.mk' X.toBase (fun _ _ => rfl)
    ∀ r₁ r₀ y, RestrictedWeightZeroCycle r F hF hX hS hB i (𝟙 base.toOver) p q cell A φ desc r₁ r₀ y →
      ∃ x, AbsoluteRestrictedVirtualLocalizationTerm r F hF hX hS i A φ desc
        (trivialEquivariantDMStack F hF r) x := by
  intro S base q hB cell p r₁ r₀ y hy
  let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
  obtain ⟨d, hd⟩ := torsorQuotientCoconeDescent (𝟙 T) F F
    (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _)
  obtain ⟨x, hx⟩ := restrictedMovingEulerCorrection_exists hF V hV hd
    (localizedHomogeneousChowClass _ _ y)
  refine ⟨x, hB, cell, (trivialActionQuotientProjection T F d hd).left, ⟨d, hd, HEq.rfl⟩,
    localizedHomogeneousChowClass _ _ y, ⟨r₁, r₀, y,
    hy, HEq.rfl⟩, hx⟩

end HodgeAtoms
