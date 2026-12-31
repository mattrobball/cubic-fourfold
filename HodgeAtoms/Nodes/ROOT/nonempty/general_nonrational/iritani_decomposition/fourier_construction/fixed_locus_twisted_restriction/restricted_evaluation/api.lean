module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_restricted_virtual_localization_term
import all HodgeAtoms.Nodes.Concepts.absolute_restricted_virtual_localization_term
public import HodgeAtoms.Nodes.Concepts.is_fixed_virtual_localization_term
import all HodgeAtoms.Nodes.Concepts.is_fixed_virtual_localization_term
public import HodgeAtoms.Nodes.Concepts.localized_restricted_weight_zero_cycle
import all HodgeAtoms.Nodes.Concepts.localized_restricted_weight_zero_cycle
public import HodgeAtoms.Nodes.Concepts.restricted_weight_zero_cycle
import all HodgeAtoms.Nodes.Concepts.restricted_weight_zero_cycle
public import HodgeAtoms.Nodes.Concepts.is_weight_zero_virtual_cycle
import all HodgeAtoms.Nodes.Concepts.is_weight_zero_virtual_cycle
public import HodgeAtoms.Nodes.Concepts.fixed_weight_virtual_class
import all HodgeAtoms.Nodes.Concepts.fixed_weight_virtual_class
public import HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
import all HodgeAtoms.Nodes.Concepts.restricted_moving_euler_correction
public import HodgeAtoms.Nodes.Concepts.is_moving_euler_correction
import all HodgeAtoms.Nodes.Concepts.is_moving_euler_correction
public import HodgeAtoms.Nodes.Concepts.moving_weight_euler_ratio
import all HodgeAtoms.Nodes.Concepts.moving_weight_euler_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_functional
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

open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
local notation "Laur" => LaurentPolynomial ℂ
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The same zero-weight obstruction theory and moving Euler operators compute
the given fixed contribution and define an evaluation on arbitrary Chow inputs. -/
theorem bigJFixed_restrictedEvaluation
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    {X : StackOver (Spec (CommRingCat.of ℂ))} (hX : IsDeligneMumford X.X)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (i : StackOver.Hom (OnBase F) X) (A : RelativeDmCotangentPresentation X.toBase)
    {K : DerivedCategory (DifferentialStackModules X.X)} (φ : K ⟶ A.cotangentObject hX hS)
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (G(ℂ,1)).X
      hF.1 (trivialDmStackGroupAction G(ℂ,1) F) ((dmStackDerivedPullback i.left hX hF.1).obj K)
      (groupSchemeActionProduct_isDeligneMumford G(ℂ,1) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford G(ℂ,1) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1))
    (hx : AbsoluteRestrictedVirtualLocalizationTerm 1 F hF hX hS i A φ desc
      (trivialEquivariantDMStack F hF 1) x)
    (hproper : dmFiniteTypeProperStacks.IsProperStack (OnBase F))
    {M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of ℂ)))}
    (π : StackOver.Hom (OnBase F) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (OnBase F) hF.1 hF.2.1 hF.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (p : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj M) ℂ))
    (cap : Module.End (Localization (equivariantChowDenominators.{0} 1))
      (LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1))) :
    let S := Spec (CommRingCat.of ℂ)
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let out (Z : StackOver S) : StackOver.Hom Z base := StackOver.Hom.mk' Z.toBase (fun _ _ => rfl)
    let j : StackOver.Hom base base := 𝟙 base.toOver
    let Z := trivialEquivariantDMStack F hF 1
    let val := fun t => bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj M)
      (localizedTrivialActionBettiCycleClass 1 F hF hproper π hc coeff (cap t)) p
    ∃ (hB : SmoothAlgebraicStackOfDimension base 0)
      (cell : (i.left ≫ (out X).left : (OnBase F).X.toSchPseudofunctor ⟶ base.X.toSchPseudofunctor) ≅
        (out (OnBase F)).left ≫ j.left)
      (C : RelativeDmCotangentPresentation (out (OnBase F)).left)
      (W : SplitTorusWeightSummandsObjData 1 F hF.1 ((dmStackDerivedPullback i.left hX hF.1).obj K) desc)
      (P : GlobalTwoTermPresentation (OnBase F).X hF.1 (W.summand 1)),
      let φ₀ := fixedFullObstructionWeightZeroMorphism (hX := hX) (hS := hS) (hB := hB.1)
        i.left j.left cell A C φ W
      ∃ (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ₀))
        (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ₀)),
        let E := @relativeObstructionTheoryOfTwoTermMorphism _ _ _ hF.1 hB.1 C _ P φ₀ h₀ h₁
        ∃ (r₁ r₀ : ℕ) (H : BehrendFantechiConeWitness (E := E) hF hB (out (OnBase F)) r₁ r₀)
          (d : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T') F F
            (trivialCoherentAction (yonedaGrp.obj T') F.val) (𝟙 _) d)
          (q : StackInGroupoids.Hom (stackActionQuotient T' Z.stack Z.action).X (OnBase F).X)
          (corr : Module.End (Localization (equivariantChowDenominators.{0} 1)) (LocalizedEquivariantChow Z))
          (v : rationalChowGroup (OnBase F).X (0 + (r₀ : ℤ) - r₁) →ₗ[ℚ] Laur),
          (∃ (d' : _) (hd' : IsTorsorQuotientCoconeEvaluation (𝟙 T') F F
            (trivialCoherentAction (yonedaGrp.obj T') F.val) (𝟙 _) d'),
            HEq q (trivialActionQuotientProjection T' F d' hd').left) ∧
          (∀ y, RestrictedMovingEulerCorrection 1 F hF ((dmStackDerivedPullback i.left hX hF.1).obj K)
            desc Z q y (corr y)) ∧
          (∀ ξ, v ξ = val (corr (localizedHomogeneousChowClass Z _
            (trivialEquivariantChowLift 1 F hF hd (0 + (r₀ : ℤ) - r₁) ξ)))) ∧
          val x = v (behrendFantechiVirtualClass hF hB (out (OnBase F)) E H) := by
  intro S base out j Z val
  unfold AbsoluteRestrictedVirtualLocalizationTerm at hx
  obtain ⟨hB,cell,q,hq,ht⟩ := hx
  unfold IsFixedVirtualLocalizationTerm at ht
  obtain ⟨y,hy,hm⟩ := ht
  unfold LocalizedRestrictedWeightZeroCycle at hy
  obtain ⟨r₁,r₀,u,hu,he⟩ := hy
  unfold RestrictedWeightZeroCycle at hu
  obtain ⟨C,W,P,hc₀⟩ := hu
  unfold IsWeightZeroVirtualCycle at hc₀
  obtain ⟨d,hd,h₀,h₁,H,hu⟩ := hc₀
  unfold RestrictedMovingEulerCorrection IsMovingEulerCorrection MovingWeightEulerRatio at hm
  obtain ⟨V,hV,N₁,N₀,b₀,b₁,t,ht,hx⟩ := hm
  let e (l : ℤ) := movingWeightEulerCapOfPresentation Z F hF.1 (V.complex.X l)
    (V.quasicoherent l) (V.lin l) q
  let inv := (LinearEquiv.ofBijective (e 0 N₀) b₀).symm
  let corr := (e (-1) N₁).comp inv.toLinearMap
  have hi (z) : e 0 N₀ (inv z) = z := (LinearEquiv.ofBijective (e 0 N₀) b₀).apply_symm_apply z
  obtain ⟨v,hv⟩ := bigJFixed_fixedFunctional F hF hproper π hc coeff p cap corr hd (0 + (r₀ : ℤ) - r₁)
  refine ⟨hB,cell,C,W,P,h₀,h₁,r₁,r₀,H,d,hd,q,corr,v,hq,?_,hv,?_⟩
  · intro z
    unfold RestrictedMovingEulerCorrection IsMovingEulerCorrection MovingWeightEulerRatio
    exact ⟨V,hV,N₁,N₀,b₀,b₁,inv z,hi z,rfl⟩
  · have hxy : corr y = x := (congrArg (e (-1) N₁) (b₀.1 ((hi y).trans ht.symm))).trans hx
    have hyy : y = localizedHomogeneousChowClass Z (0 + (r₀ : ℤ) - r₁) u := eq_of_heq he
    rw [hv, ← hxy, hyy, hu]
    rfl

end HodgeAtoms
