module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_lift
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.restricted_descent

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces CategoryTheory.Limits

local notation "Laur" => LaurentPolynomial ℂ
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A coherent component contribution paired against a capped Betti test is a linear evaluation of the fixed virtual class. -/
theorem bigJFixed_coherent_evaluation
    {F : FppfSliceStack (Spec (CommRingCat.of ℂ))} {hF : IsSeparatedDMFiniteType (OnBase F)}
    {X : FppfSliceStack (Spec (CommRingCat.of ℂ))}
    {hX : IsDeligneMumford (OnBase X).X}
    {hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ)))}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (T(ℂ,1))) X.val}
    {actStrict : StrictSliceGroupAction (T(ℂ,1)) X.val}
    {act : DmStackGroupAction (G := (T(ℂ,1)).X) (OnBase X).X (OnBase X).toBase}
    {hTX : IsDeligneMumford (groupSchemeActionProduct (T(ℂ,1)).X (OnBase X)).X}
    {hTTX : IsDeligneMumford (tripDom (G := (T(ℂ,1)).X) (OnBase X).toBase)}
    {α : (trivialCoherentAction (yonedaGrp.obj (T(ℂ,1))) F.val).action ⟶ A.action}
    {D : RelativeDmCotangentPresentation (OnBase X).toBase}
    {K : DerivedCategory (DifferentialStackModules (OnBase X).X)} {φ : K ⟶ D.cotangentObject hX hS}
    (L : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (T(ℂ,1)).X hX act K hTX
      (smallEtaleHasDerivedCategory _) hTTX (smallEtaleHasDerivedCategory _))
    {x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)}
    (h : CoherentFixedComponentContribution 1 F hF X rfl hX hS A actStrict act hTX α D φ
      L.descentIso (trivialEquivariantDMStack F hF 1) x)
    (hproper : dmFiniteTypeProperStacks.IsProperStack (OnBase F))
    {M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of ℂ)))}
    (π : StackOver.Hom (OnBase F) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (OnBase F) hF.1 hF.2.1 hF.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (p : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj M) ℂ))
    (cap : Module.End (Localization (equivariantChowDenominators.{0} 1))
      (LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)))
    {summand : Laur}
    (he : summand = bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj M)
      (localizedTrivialActionBettiCycleClass 1 F hF hproper π hc coeff (cap x)) p) :
    ∃ θ : Cell((groupSchemeActionProduct (T(ℂ,1)).X (OnBase X)).X, (OnBase X).X;
        (coherentActionMorphism A).left, act.smul),
      ∃ desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (G(ℂ,1)).X hF.1
        (trivialDmStackGroupAction (G(ℂ,1)) F)
        ((dmStackDerivedPullback (coherentActionUnderlyingMap (T(ℂ,1)) F
          (trivialCoherentAction (yonedaGrp.obj (T(ℂ,1))) F.val) X A α).left hX hF.1).obj K)
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _),
      IsChangeGroupDescent (G := G(ℂ,1)) (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom F X
        (coherentActionUnderlyingMap (T(ℂ,1)) F
          (trivialCoherentAction (yonedaGrp.obj (T(ℂ,1))) F.val) X A α) act
        (coherentFixingCell (T(ℂ,1)) F X A α) θ hX hF.1 hTX
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1) K
        L.descentIso desc.descentIso ∧
      let i := coherentActionUnderlyingMap T' F (trivialCoherentAction (yonedaGrp.obj T') F.val) X A α
      let S := Spec (CommRingCat.of ℂ)
      let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
      let out (Z : StackOver S) : StackOver.Hom Z base := StackOver.Hom.mk' Z.toBase (fun _ _ => rfl)
      let j : StackOver.Hom base base := 𝟙 base.toOver
      let Z := trivialEquivariantDMStack F hF 1
      let val := fun t => bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj M)
        (localizedTrivialActionBettiCycleClass 1 F hF hproper π hc coeff (cap t)) p
      ∃ (hA : SmoothAlgebraicStackOfDimension base 0)
        (cell : (i.left ≫ (out (OnBase X)).left : (OnBase F).X.toSchPseudofunctor ⟶ base.X.toSchPseudofunctor) ≅
          (out (OnBase F)).left ≫ j.left)
        (C : RelativeDmCotangentPresentation (out (OnBase F)).left)
        (W : SplitTorusWeightSummandsObjData 1 F hF.1 ((dmStackDerivedPullback i.left hX hF.1).obj K) desc)
        (P : GlobalTwoTermPresentation (OnBase F).X hF.1 (W.summand 1)),
        let φ₀ := fixedFullObstructionWeightZeroMorphism (hX := hX) (hS := hS) (hB := hA.1)
          i.left j.left cell D C φ W
        ∃ (h₀ : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ₀))
          (h₁ : Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ₀)),
          let E := @relativeObstructionTheoryOfTwoTermMorphism _ _ _ hF.1 hA.1 C _ P φ₀ h₀ h₁
          ∃ (r₁ r₀ : ℕ) (H : BehrendFantechiConeWitness (E := E) hF hA (out (OnBase F)) r₁ r₀)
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
            summand = v (behrendFantechiVirtualClass hF hA (out (OnBase F)) E H) := by
  subst summand
  refine (CoherentFixedComponentContribution.exists_restrictedDescent L h).elim fun θ r =>
    r.elim fun desc r => r.elim fun hdesc ht => ⟨θ,desc,hdesc,?_⟩
  exact bigJFixed_restrictedEvaluation F hF hX hS _ D φ desc x ht hproper π hc coeff p cap

end HodgeAtoms
