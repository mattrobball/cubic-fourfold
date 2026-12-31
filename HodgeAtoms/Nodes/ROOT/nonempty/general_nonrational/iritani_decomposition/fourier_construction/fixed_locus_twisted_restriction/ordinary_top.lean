module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.word_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_string_divisor
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

/-- Equality of the cleared descendant with the sum of proper images
of polynomial combinations of flat lifts, in total equivariant Chow. -/
def bigJFixed_ordinary_identity {n : ℕ} (C : Type*) [Fintype C] (X : AffineEquivariantDMStack ℂ 1)
    (G : C → FppfSliceStack S)
    (hG : ∀ c, IsSeparatedDMFiniteType (StackOver.ofSlice (G c).val (G c).property.1 (G c).property.2))
    (f : ∀ c, (trivialEquivariantDMStack (G c) (hG c) 1).action.action ⟶ X.action.action)
    (hf : ∀ c, IsProperMorphismDMStacks (trivialEquivariantDMStack (G c) (hG c) 1).isDM X.isDM
          (coherentActionUnderlyingMap T (trivialEquivariantDMStack (G c) (hG c) 1).stack
            (trivialEquivariantDMStack (G c) (hG c) 1).action X.stack X.action (f c)))
    (vX : equivariantChowTotalModule X)
    (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
    (k : Fin n → ℕ)
    (m : ℕ) (s₀ : ∀ c, Finset (LocalizedTrivialActionBettiIndex 1 (G c)))
    (a : ∀ c, LocalizedTrivialActionBettiIndex 1 (G c) → EquivariantChowCoefficients.{0} 1) : Prop :=
      let F := fun c => trivialEquivariantDMStack (G c) (hG c) 1
      let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
      let z := fun c (i : LocalizedTrivialActionBettiIndex 1 (G c)) =>
            DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup (F c) l) (i.2.1 : ℤ)
              (trivialEquivariantChowLift 1 (G c) (hG c) i.1.2 i.2.1 i.2.2)
      let p := (List.ofFn fun i => List.replicate (k i) i).flatten
      let ch := fun i => (⟨(equivariantChowChernClass X (L i) 1).val,
            Algebra.subset_adjoin (Set.mem_iUnion_of_mem (1 : ℤ)
              (SetLike.mem_coe.mpr (equivariantChowChernClass X (L i) 1).property))⟩ :
                equivariantOperationalChowRing X)
      let weights := fun c => (∑ i ∈ s₀ c, equivariantOpCap (F c) (equivariantChowCoefficientMap (F c) (a c i)) (z c i))
      (equivariantOpCap X (equivariantChowCoefficientMap X g) ^ m)
            (equivariantOpCap X (p.reverse.map ch).prod
              vX) =
            ∑ c, equivariantChowTotalMap (F c) X id
              (equivariantChowPushforward (F c) X (f c) (hf c))
              (weights c)

/-- Choose one exponent and ordinary expansion for every capped source
and the ambient pushforward simultaneously. -/
theorem bigJFixed_capped_lifts {n : ℕ} (C : Type*) [Fintype C] (X : AffineEquivariantDMStack ℂ 1)
    (G : C → FppfSliceStack S)
    (hG : ∀ c, IsSeparatedDMFiniteType (StackOver.ofSlice (G c).val (G c).property.1 (G c).property.2))
    (f : ∀ c, (trivialEquivariantDMStack (G c) (hG c) 1).action.action ⟶ X.action.action)
    (hf : ∀ c, IsProperMorphismDMStacks (trivialEquivariantDMStack (G c) (hG c) 1).isDM X.isDM
          (coherentActionUnderlyingMap T (trivialEquivariantDMStack (G c) (hG c) 1).stack
            (trivialEquivariantDMStack (G c) (hG c) 1).action X.stack X.action (f c)))
    (vX : equivariantChowTotalModule X)
    (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
    (k : Fin n → ℕ) :
      let F := fun c => trivialEquivariantDMStack (G c) (hG c) 1
      let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
      let z := fun c (i : LocalizedTrivialActionBettiIndex 1 (G c)) =>
            DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup (F c) l) (i.2.1 : ℤ)
              (trivialEquivariantChowLift 1 (G c) (hG c) i.1.2 i.2.1 i.2.2)
      let cap := fun c j => localizedEquivariantChernCap (F c) (stackFiniteLocallyFree_pullback
        (stackActionQuotientMap T (F c).stack X.stack (F c).action X.action (f c)).left (L j)) 1
      ∀ (_proper : ∀ c, dmFiniteTypeProperStacks.IsProperStack
          (StackOver.ofSlice (G c).val (G c).property.1 (G c).property.2))
        (x : ∀ c, LocalizedEquivariantChow (F c)) (e : ℕ) (y : ∀ c, equivariantChowTotalModule (F c)),
        (∀ c, algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) (g ^ e) • x c =
          LocalizedEquivariantChow.tmul (F c) 1 (y c)) →
        (equivariantOpCap X (equivariantChowCoefficientMap X g) ^ e) vX =
          ∑ c, equivariantChowTotalMap (F c) X id
            (equivariantChowPushforward (F c) X (f c) (hf c)) (y c) →
        ∃ (m : ℕ) (s₀ : ∀ c, Finset (LocalizedTrivialActionBettiIndex 1 (G c)))
    (a : ∀ c, LocalizedTrivialActionBettiIndex 1 (G c) → EquivariantChowCoefficients.{0} 1),
          let weights := fun c => (∑ i ∈ s₀ c, equivariantOpCap (F c) (equivariantChowCoefficientMap (F c) (a c i)) (z c i))
          (∀ c, algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) (g ^ m) •
            (((List.ofFn fun j => cap c j ^ k j).reverse.prod) (x c)) =
            LocalizedEquivariantChow.tmul (F c) 1 (weights c)) ∧
          bigJFixed_ordinary_identity C X G hG f hf vX L k m s₀ a := by
  intro F g z cap proper x e y hy h
  obtain ⟨hfirst,hpush⟩ := bigJFixed_capped_decomposition X F f hf vX x y e g hy h L k
  obtain ⟨m,s₀,a,hs,hp⟩ := bigJFixed_common_lifts X G hG proper f hf
    (fun c => (((List.ofFn fun i => cap c i ^ k i).reverse.prod) (x c))) e _ _ hfirst hpush
  exact ⟨m,s₀,a,hs,hp⟩

/-- At the top degree of projective space, test a polynomial equality of
ordinary lifted cycles against the marked classes and complementary powers.
The input identity is in unlocalized Chow, after the cotangent caps. -/
theorem bigJFixed_ordinary_top (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y.over] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (hd : d ≠ 0 ∨ 3 ≤ n)
    (j : representedStableMapNumericalFiber Y d) [orig : ModObj (T).X Y.over] :
    letI : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
    let integrate := fun (M : TopCat.{0}) (v : ℕ) (z : Homology ℚ M v)
        (P : Polynomial (OrdinaryCohomologyRing M ℂ)) =>
      ∑ l ∈ P.support, LaurentPolynomial.T (l : ℤ) *
        algebraMap ℂ Laur (mixedKroneckerPairing ℂ M v ((P.coeff l) v) z)
    orig = liftedTorusModObj Y.over →
    ∀ (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (k : Fin n → ℕ),
    let β := j.val.2
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let good := fun (s : ℕ) (stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)) =>
      IsGeometricStableMapBorelStage Y n β s stage
    let test := fun (r : ℕ) (q : Polynomial ℂ) =>
          ∃ N, ∀ s : ℕ, N ≤ s →
          ∀ A : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
              (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
          good s A →
          let l := borelStageRestriction PUnit.{1} s (borelLambda PUnit ℂ)
          ∀ i ≤ s, (l ^ i * borelStageRestriction PUnit.{1} s
            (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) q)) (2*s) =
            (l ^ i * (borelStageRestriction PUnit.{1} s
              (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (Polynomial.X ^ r)) *
            cohomologyInvTotal (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
            (fun _ => d) (fun _ => True) (by intro u; simp) (A.reindex Subtype.val)
            (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) k))) (2*s)
    ∀ (v₀ : ℤ) (w₀ : EquivariantChowGroup X₀ v₀), v₀ = gwVirtualDimension Y n β →
    (∀ (s : ℕ) (stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)),
      IsGeometricStableMapBorelStage Y n β s stage →
      ∀ hc : X₀.toStackOver.chowDimension - v₀ < (↑(s+1) : ℤ),
        HEq ((Equiv.ofBijective _ (stage.homotopy PUnit.unit)).symm (stage.cone PUnit.unit))
          (w₀.val (mkStandardStablePair (k := ℂ) (r := 1) v₀ X₀.toStackOver.chowDimension (s+1) hc))) →
    ∀ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    ∀ v : ℤ,
      ∀ (w : EquivariantChowGroup X v), v = v₀ →
        HEq (equivariantChowHomologicalRestriction b.val X₀ v₀ w₀) w →
        ∀ (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
          (coeff : Localization (equivariantChowDenominators.{0} 1) →+* LaurentPolynomial ℂ)
          (χ : ULift.{0} (Fin 1) →₀ ℤ),
        (∀ i, IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i (L i)) →
        (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
          TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ →
        coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
          (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 →
        let C := ConnectedComponents (StackPoints R.stackOver.X)
        ∀ (fin : Fintype C) (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c),
          let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
          let g := equivariantChowCharacterGenerator (r := 1) (Finsupp.single (ULift.up (0 : Fin 1)) 1)
          ∀ (m : ℕ) (s₀ : ∀ c, Finset (LocalizedTrivialActionBettiIndex 1 (I c).stack))
            (a : ∀ c, LocalizedTrivialActionBettiIndex 1 (I c).stack → EquivariantChowCoefficients.{0} 1),
          bigJFixed_ordinary_identity C X (fun c => (I c).stack) (fun c => (I c).isDM)
            (fun c => (I c).equivariant) (fun c => (I c).proper)
            (DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X l) v w) L k m s₀ a →
        ∀ term : C → Laur,
        (∀ c : C,
        let G := (F c).toStackOver
        ∃ (proper : dmFiniteTypeProperStacks.IsProperStack G)
          (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
          (hc : coarseModuliSpaceDMStack G (I c).isDM.1 (I c).isDM.2.1 (I c).isDM.2.2 U.left π.left),
        let A := complexAlgebraicSpaceRealization.obj U
        letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
        letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
        let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
        let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
        let ev := fun i : Fin n =>
          let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
            R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)
          let f := (coarseModuliFactorOver (I c).isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
          cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
        ∃ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
        let poly :=
            ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
              (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (ins i))).prod)
        term c = ∑ i ∈ s₀ c, coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
            (a c i)) *
          integrate A (2 * i.2.1)
            (properDMStackBettiCycleClass (I c).isDM proper π hc i.2.1 i.2.2) poly) →
        ∀ (r : ℕ), m ≤ r → ∀ q : Polynomial ℂ,
          coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1)) (g ^ m)) *
            q.toLaurent = LaurentPolynomial.T r * ∑ c, term c →
          test r q := by
  classical
  intro integrate ho ins k β hT X₀ good test v₀ w₀ hv₀ hstage b X R v w hv heq L coeff χ hl hb hc
    C fin I F g m s₀ a h term ht r hr q hq
  let : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨hm,he⟩ := (mem_representedStableMapNumericalFiber Y d j.val).mp j.property
  rw [he] at hm
  have hX := bigJFixed_represented_point Y T hT d β hm n
    (hd.imp_left (represented_homology_ne_zero_of_ne_zero Y d β hm)) (𝟙 T)
  obtain ⟨u,hu⟩ := bigJFixed_character_ratio coeff χ (Finsupp.single (ULift.up (0 : Fin 1)) 1)
    (by simp) hc
  rw [map_pow, map_pow, hu] at hq
  have word := bigJFixed_word_integral Y n d hd j (orig := orig) ho ins k v₀ w₀ hv₀
    hstage b v w hv heq L coeff χ hl hb hc
  have word := word hX m u hu
  let N := word.choose
  have hN := word.choose_spec
  have fixed := bigJFixed_fixed_integral Y n d hd j (orig := orig) ho ins b R
    coeff χ hb hc I
  have single := fun c => fixed c (s₀ c) (a c) (term c) (ht c) hX t
  let M := fun c => (single c).choose
  have hM := fun c => (single c).choose_spec
  refine ⟨max N (Finset.univ.sup M), ?_⟩
  intro s hs D hD l i _
  obtain ⟨Φ,hΦ⟩ := bigJFixed_stage_test_exists D
    (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) X₀ hX
  have hw := hN s (le_of_max_le_left hs) D hD Φ hΦ

  have hf := fun c => hM c s ((Finset.le_sup (f := M) (Finset.mem_univ c)).trans
    (le_of_max_le_right hs)) D hD Φ hΦ
  have balance := bigJFixed_class_balance C X (fun c => (I c).stack) (fun c => (I c).isDM)
    (fun c => (I c).equivariant) (fun c => (I c).proper)
    (DirectSum.lof ℚ ℤ (fun l => EquivariantChowGroup X l) v w) L k m s₀ a h
  have bal := bigJFixed_stage_balance s m t u q term hq _ Φ _ _ _ hw hf
  have heval := bal balance
  dsimp only at heval
  rw [heval]

end HodgeAtoms
