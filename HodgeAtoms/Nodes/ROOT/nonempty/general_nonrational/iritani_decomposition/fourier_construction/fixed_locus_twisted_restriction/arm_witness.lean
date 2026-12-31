module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_cycles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_support
import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_cycles.api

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


local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A coherent arm contribution determines the actual fixed cone and
the nonzero moving bundles on the same restricted descent. Its given
localized class solves the Euler equation on every larger support. -/
theorem bigJFixed_arm_witness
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
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (h : CoherentFixedComponentContribution 1 F hF X rfl hX hS A actStrict act hTX α D φ
      L.descentIso (trivialEquivariantDMStack F hF 1) x) :
    ∃ θ : Cell((groupSchemeActionProduct (T(ℂ,1)).X (OnBase X)).X, (OnBase X).X;
        (coherentActionMorphism A).left, act.smul),
      IsStrictCoherentActionComparison A actStrict act.smul θ ∧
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
            (corr : Module.End (Localization (equivariantChowDenominators.{0} 1)) (LocalizedEquivariantChow Z)),
            let π : StackInGroupoids.Hom (stackActionQuotient T' Z.stack Z.action).X (OnBase F).X :=
              (trivialActionQuotientProjection T' F d hd).left
            let k := 0 + (r₀ : ℤ) - r₁
            let ξ := behrendFantechiVirtualClass hF hA (out (OnBase F)) E H
            let lift := localizedHomogeneousChowClass Z k (trivialEquivariantChowLift 1 F hF hd k ξ)
            (∀ y : LocalizedEquivariantChow Z, RestrictedMovingEulerCorrection 1 F hF
              ((dmStackDerivedPullback i.left hX hF.1).obj K) desc Z π y (corr y)) ∧
            x = corr lift ∧
      ∃ V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
        (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
        (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) F)
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
        (groupSchemeActionTriple_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
        ((dmStackDerivedPullback i.left hX hF.1).obj K) desc,
        (∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l)) ∧
        ∃ (B : ℤ → (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
          (ρ : ℤ → (Fin 1 →₀ ℤ) → ℕ) (support : List (Fin 1 →₀ ℤ)),
          0 ∉ support ∧ (∀ l χ x, ∀ t : x.base, ((B l χ).pullback x).rank t = ρ l χ) ∧
          (∀ χ ∉ support, ρ 0 χ = 0 ∧ ρ (-1) χ = 0) ∧
          (∀ l χ, χ ≠ 0 → Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison
            (OnBase F).X).hom).obj (stackFiniteLocallyFree_toEtale (B l χ)) ≅
            (moduleWeightSubsheaf 1 F hF.1 (V.complex.X l) (V.quasicoherent l) (V.lin l)
              (Multiplicative.ofAdd χ)).dual)) ∧
          ∀ L : List (Fin 1 →₀ ℤ), L.Nodup → 0 ∉ L → support ⊆ L →
          let g := fun l => (L.map fun χ => localizedEquivariantChowCap Z
            (characterWeightEulerFactor Z (stackFiniteLocallyFree_pullback π (B l χ)) (ρ l χ)
              (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1))
                (-χ)))).prod
          g 0 x = g (-1) lift := by
  obtain ⟨θ,hθ,desc,hd,ht⟩ :=
    (CoherentFixedComponentContribution_def 1 F hF X hX hS A actStrict act hTX α D φ _ x).mp h
  refine ⟨θ,hθ,desc,?_,?_⟩
  · refine (isChangeGroupDescent_iff ..).mpr (hd.trans ?_)
    refine congrArg (fun z => fixedObstructionDescentIso _ _ _ _ _ _ _ z hX hF.1 hTX
      (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1) K L.descentIso) ?_
    refine congrArg (fun z => _ ≪≫ z) ?_
    exact ((Iso.trans_assoc _ _ _).trans
      (congrArg (fun z => _ ≪≫ z) (Iso.trans_assoc _ _ _))).symm
  intro i S base out j Z
  obtain ⟨hA,cell,C,W,P,h₀,h₁,r₁,r₀,H,d,hd₀,q,corr,⟨d',hd',hq⟩,hm,hx⟩ :=
    bigJFixed_restricted_cycles F hF hX hS _ D φ desc x ht
  refine ⟨hA,cell,C,W,P,h₀,h₁,r₁,r₀,H,d',hd',corr,?_⟩
  intro π k ξ lift
  have eq : q = π := eq_of_heq hq
  rw [eq] at hm
  rw [trivialEquivariantChowLift_independent 1 F hF hd₀ hd'] at hx
  refine ⟨hm,hx,?_⟩
  obtain ⟨V,hV,B,r,supp,hz,rk,hs,iso,he⟩ := bigJFixed_arm_support F hF _ desc π corr hm
  refine ⟨V,hV,B,r,supp,hz,rk,hs,iso,?_⟩
  intro l hn nz sub g
  exact (congrArg (g 0) hx).trans (he l hn nz sub lift)
end HodgeAtoms
