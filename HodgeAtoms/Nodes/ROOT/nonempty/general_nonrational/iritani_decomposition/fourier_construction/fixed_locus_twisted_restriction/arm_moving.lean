module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_evaluation
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.padded_native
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

open TauCeti.AlgebraicGeometry.Spaces
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)



local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)

local notation "Idx" => (Fin 1 →₀ ℤ)
open TauCeti.SheafOfModules (ringCatSheaf)
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
/-- `Two[K, E₁, E₀]`: the complex `K` lies in degrees `-1` and `0`, its terms are bundles, and `E₁`
and `E₀` realize the duals of its two terms. -/
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))

/-- A single restriction supplies the fixed theory, marked lines and
the moving presentations on the refined character lattice. -/
theorem BigJAssembly.ArmComparison.moving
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
      L.descentIso (trivialEquivariantDMStack F hF 1) x)
    (σ : T' ⟶ T')
    {m : ℕ} (M₀ : Fin (m+1) → StackFiniteLocallyFreeModule
        (stackActionQuotient T' F (trivialCoherentAction (yonedaGrp.obj T') F.val)).X)
    {ar : BigJAssembly.Arm F hF m} (p : BigJAssembly.ArmComparison L h σ M₀ ar) :
    let wt := fun i : Idx => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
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
      ar.s 0 = 0 ∧ (∀ i, σ ≫ ch (wt i) = ch (wt (ar.s i))) ∧
      (∃ a : Fin (m+1) → Wt, a (Fin.last m) ≠ 0 ∧
        (∀ i, σ ≫ ch (a i) = ch (ar.weight i)) ∧
      (∀ i, Nonempty ((M₀ i).carrier ≅ (stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T' F ar.d ar.hd).left (ar.line i))
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget T' F (trivialCoherentAction (yonedaGrp.obj T') F.val)).left
          (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm (a i)))).carrier))) ∧
      let i := coherentActionUnderlyingMap T' F (trivialCoherentAction (yonedaGrp.obj T') F.val) X A α
      let S := Spec (CommRingCat.of ℂ)
      let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
      let out (Z : StackOver S) : StackOver.Hom Z base := StackOver.Hom.mk' Z.toBase (fun _ _ => rfl)
      let j : StackOver.Hom base base := 𝟙 base.toOver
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
          HEq ar.O E ∧
    let C := fun l => Function.extend ar.s (ar.B l) (fun _ => stackFiniteLocallyFree_zero _)
    let A : (Fin 1 →₀ ℤ) → DerivedCategory (DifferentialStackModules (OnBase F).X) := fun χ =>
      ((mkSplitTorusWeightSummandsObjData 1 F hF.1 ((dmStackDerivedPullback i.left hX hF.1).obj K) desc).summand (Multiplicative.ofAdd χ))
    ∃ K : (Fin 1 →₀ ℤ) → CochainComplex (DifferentialStackModules (OnBase F).X) ℤ,
      (∀ i, i ≠ 0 → Two[K i, (C (-1) i),
        (C 0 i)]) ∧
      (∀ i, i ≠ 0 → Nonempty (A i ≅ DerivedCategory.Q.obj (K (ar.s i)))) ∧
      (∀ i ∉ Set.range ar.s, Limits.IsZero (DerivedCategory.Q.obj (K i))) := by
  intro wt
  have u := p.witness
  refine u.elim fun θ u => ?_
  have hθ := u.1
  have u := u.2
  refine u.elim fun desc u => ?_
  have hdesc := u.1
  have u := u.2
  refine u.elim fun hA u => ?_
  refine u.elim fun cell u => ?_
  refine u.elim fun C u => ?_
  refine u.elim fun W u => ?_
  refine u.elim fun P u => ?_
  refine u.elim fun h₀ u => ?_
  refine u.elim fun h₁ u => ?_
  refine u.elim fun r₁ u => ?_
  refine u.elim fun r₀ u => ?_
  refine u.elim fun H u => ?_
  refine u.elim fun d u => ?_
  refine u.elim fun hd u => ?_
  refine u.elim fun corr u => ?_
  have u := u.2
  have u := u.2
  refine u.elim fun V u => ?_
  have hV := u.1
  have u := u.2
  refine u.elim fun B u => ?_
  refine u.elim fun ρ u => ?_
  refine u.elim fun support u => ?_
  have u := u.2
  have u := u.2
  have u := u.2
  have hB := u.1
  have u := u.2
  refine u.elim fun s u => ?_
  have hs := u.1
  have u := u.2
  have hw := u.1
  have u := u.2
  refine u.elim fun R u => ?_
  refine u.elim fun a u => ?_
  refine u.elim fun b u => ?_
  refine u.elim fun κ u => ?_
  have u := u.2
  have ha := u.1
  have u := u.2
  have hb := u.1
  have u := u.2
  have u := u.2
  have u := u.2
  have u := u.2
  have hM := u.1
  have u := u.2
  have u := u.2
  have u := u.2
  refine u.elim fun hlast u => ?_
  refine u.elim fun hone u => ?_
  subst ar
  refine ⟨θ, hθ, desc, hdesc, hs, hw, ⟨a, ha, hb, hM⟩, hA, cell, C, W, P, h₀, h₁,
    HEq.rfl, ?_⟩
  exact bigJFixed_padded_native F hF _ desc s hs V hV B hB

end HodgeAtoms
