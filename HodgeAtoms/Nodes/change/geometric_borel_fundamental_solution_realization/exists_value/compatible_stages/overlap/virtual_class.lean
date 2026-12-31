module

public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.virtual_class_unique
import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory.api
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_smooth_base_change_public.behrendFantechiVirtualClass_smoothBaseChange
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] smallEtaleHasDerivedCategory

/-- Two natural equivariant obstruction theories of the stack of stable maps give virtual classes
on two standard mixed spaces with the same pullback to the common comparison space. -/
theorem commonFst_virtualClass_eq_commonSnd_virtualClass
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) (s t : ℕ) :
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    let j := M.chowDimension + 1
    let a := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (s + 1) (by dsimp [j]; omega)
    let c := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (t + 1) (by dsimp [j]; omega)
    let h := X.comparisons j
    ∀ {actS1 : DmStackGroupAction (G := (T).X) base.X base.toBase}
      {m1 : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS1}
      (E1 : EquivariantPerfectObstructionTheory (X := M) (Y := base) m1 X.isDM.1 hS hGX hGS (inferInstance : Flat (T).X.hom))
      (r₁₁ r₀₁ : ℕ) (A1 : EdidinGrahamCompatibleObstructionTheories D (X.comparisons j) 0 r₁₁ r₀₁)
      (H1 : EdidinGrahamVirtualConeHypotheses A1)
      (_ : IsNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E1) (_ : E1.underlying.HasRanks r₁₁ r₀₁)
      (_ : IsAbsoluteMixedObstructionDescent X E1 A1)
    {actS2 : DmStackGroupAction (G := (T).X) base.X base.toBase}
      {m2 : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS2}
      (E2 : EquivariantPerfectObstructionTheory (X := M) (Y := base) m2 X.isDM.1 hS hGX hGS (inferInstance : Flat (T).X.hom))
      (r₁₂ r₀₂ : ℕ) (A2 : EdidinGrahamCompatibleObstructionTheories D (X.comparisons j) 0 r₁₂ r₀₂)
      (H2 : EdidinGrahamVirtualConeHypotheses A2)
      (_ : IsNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E2) (_ : E2.underlying.HasRanks r₁₂ r₀₂)
      (_ : IsAbsoluteMixedObstructionDescent X E2 A2)
      (e : 0 + (a.pair.dimension : ℤ) - (1 : ℕ) + r₀₁ - r₁₁ + c.pair.dimension =
        0 + (c.pair.dimension : ℤ) - (1 : ℕ) + r₀₂ - r₁₂ + a.pair.dimension),
      rationalChowReindex e
          (rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM a) (a.commonFst c q) (h.fstFlat a c)
            c.pair.dimension (h.fstDim a c) _
            (behrendFantechiVirtualClass (h.mixedDM a) (A1.stageBase a) (A1.diagram.stage a) (A1.stage a)
              (H1.stage a))) =
        rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM c) (a.commonSnd c q) (h.sndFlat a c)
          a.pair.dimension (h.sndDim a c) _
          (behrendFantechiVirtualClass (h.mixedDM c) (A2.stageBase c) (A2.diagram.stage c) (A2.stage c)
            (H2.stage c)) := by
  intro hT X M act base hS hGX hGS q D j a c h actS1 m1 E1 r₁₁ r₀₁ A1 H1 hNat1 hRanks1 hDesc1
    actS2 m2 E2 r₁₂ r₀₂ A2 H2 hNat2 hRanks2 hDesc2 e
  have ha : a.pair.dimension = s + 1 := mkStandardStablePair_rankOne_dimension j M.chowDimension s (by dsimp [j]; omega)
  have hc : c.pair.dimension = t + 1 := mkStandardStablePair_rankOne_dimension j M.chowDimension t (by dsimp [j]; omega)
  have haℤ : (a.pair.dimension : ℤ) = (s : ℤ) + 1 := by exact_mod_cast ha
  have hcℤ : (c.pair.dimension : ℤ) = (t : ℤ) + 1 := by exact_mod_cast hc
  have hb₁ : (0 : ℤ) + ↑a.pair.dimension - ↑(1 : ℕ) = (s : ℤ) := by omega
  have hb₂ : (0 : ℤ) + ↑c.pair.dimension - ↑(1 : ℕ) = (t : ℤ) := by omega
  have hdeg : (s : ℤ) + ↑r₀₁ - ↑r₁₁ = (s : ℤ) + ↑r₀₂ - ↑r₁₂ := by omega
  have ω1 : (s : ℤ) + ↑r₀₁ - ↑r₁₁ =
      (0 : ℤ) + ↑a.pair.dimension - ↑(1 : ℕ) + ↑r₀₁ - ↑r₁₁ := by omega
  have ω2 : (0 : ℤ) + ↑a.pair.dimension - ↑(1 : ℕ) + ↑r₀₂ - ↑r₁₂ =
      (s : ℤ) + ↑r₀₂ - ↑r₁₂ := by omega
  have hS : (0 : ℤ) + ↑a.pair.dimension - ↑(1 : ℕ) + ↑r₀₂ - ↑r₁₂ =
      (0 : ℤ) + ↑a.pair.dimension - ↑(1 : ℕ) + ↑r₀₁ - ↑r₁₁ := by omega
  obtain ⟨Z, cover, hAss⟩ := hNat1.exists_associated_bundle hRanks1 hDesc1 a
  have hArr₁_raw := hNat1.mixed_arrow hRanks1 hDesc1 a Z cover hAss
  have hArr₂_raw := hNat2.mixed_arrow hRanks2 hDesc2 a Z cover hAss
  have hTy : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) (0 + ↑a.pair.dimension - ↑(1 : ℕ))
      = SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) (s : ℤ) :=
    congrArg _ hb₁
  have hB₁ : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) (s : ℤ) := cast hTy (A1.stageBase a)
  -- Transport arrows from the literally-stated smooth proofs to `hB₁`.
  have hGen : ∀ (d₁ d₂ : ℤ) (hd : d₁ = d₂)
      (sm₁ : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) d₁)
      (sm₂ : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) d₂)
      (f : StackOver.Hom (a.mixed q) (a.mixed D.baseAction))
      (E : RelativePerfectObstructionTheory f.left (h.mixedDM a).1 sm₁.1),
      IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover (h.mixedDM a)
        (a.mixed D.baseAction) sm₁ f E →
      IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover (h.mixedDM a)
        (a.mixed D.baseAction) sm₂ f E := by
    rintro d₁ _ rfl sm₁ sm₂ f E hA
    have hsm : sm₁ = sm₂ := Subsingleton.elim _ _
    subst hsm
    exact hA
  have hArr₁ : IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover (h.mixedDM a)
      (a.mixed D.baseAction) hB₁ (A1.diagram.stage a) (A1.stage a) :=
    hGen _ _ hb₁ (A1.stageBase a) hB₁ (A1.diagram.stage a) (A1.stage a) hArr₁_raw
  have hArr₂ : IsMixedStableMapObstructionArrow Y T hT (𝟙 T) n β a Z cover (h.mixedDM a)
      (a.mixed D.baseAction) hB₁ (A2.diagram.stage a) (A2.stage a) :=
    hGen _ _ hb₁ (A2.stageBase a) hB₁ (A2.diagram.stage a) (A2.stage a) hArr₂_raw
  -- Transport witnesses from the literally-stated smooth proofs to `hB₁`, keeping HEq witnesses.
  have hTransW : ∀ {d₁ d₂ : ℤ}
      {f : StackOver.Hom (a.mixed q) (a.mixed D.baseAction)} {r₁ r₀ : ℕ}
      (hd : d₁ = d₂)
      (T₁ : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) d₁)
      (T₂ : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) d₂)
      (E₁ : RelativePerfectObstructionTheory f.left (h.mixedDM a).1 T₁.1)
      (Hw : BehrendFantechiConeWitness (h.mixedDM a) T₁ f E₁ r₁ r₀),
      ∃ (H₂ : BehrendFantechiConeWitness (h.mixedDM a) T₂ f
          (E₁ : RelativePerfectObstructionTheory f.left (h.mixedDM a).1 T₂.1) r₁ r₀),
        HEq H₂ Hw := by
    intro d₁ d₂ f r₁ r₀ hd T₁ T₂ E₁ Hw
    subst hd
    cases Subsingleton.elim T₁ T₂
    exact ⟨Hw, HEq.rfl⟩
  obtain ⟨H₁', hHEq₁⟩ := hTransW hb₁ (A1.stageBase a) hB₁ (A1.stage a) (H1.stage a)
  obtain ⟨H₂', hHEq₂⟩ := hTransW hb₁ (A2.stageBase a) hB₁ (A2.stage a) (H2.stage a)
  -- The two mixed theories of pair `a` give the same virtual class up to reindex.
  have hvir : behrendFantechiVirtualClass (h.mixedDM a) hB₁ (A1.diagram.stage a) (A1.stage a) H₁' =
      rationalChowReindex hdeg.symm
        (behrendFantechiVirtualClass (h.mixedDM a) hB₁ (A2.diagram.stage a) (A2.stage a) H₂') :=
    mixedStableMapVirtualClass_unique Y n s β Z cover hAss
      hB₁ (A1.diagram.stage a) (A2.diagram.stage a) (A1.stage a) (A2.stage a)
      r₁₁ r₀₁ r₁₂ r₀₂ H₁' H₂' hArr₁ hArr₂ hdeg
  -- Move back to the literally-stated smooth proofs, for both theories.
  have hBack : ∀ {b₁ b₂ : ℤ} (hb : b₁ = b₂)
      {f : StackOver.Hom (a.mixed q) (a.mixed D.baseAction)} {r₁ r₀ : ℕ}
      (sm₁ : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) b₁)
      (sm₂ : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) b₂)
      (E : RelativePerfectObstructionTheory f.left (h.mixedDM a).1 sm₁.1)
      (H₁ : BehrendFantechiConeWitness (h.mixedDM a) sm₁ f E r₁ r₀)
      (H₂ : BehrendFantechiConeWitness (h.mixedDM a) sm₂ f E r₁ r₀)
      (hHEq : HEq H₁ H₂),
      behrendFantechiVirtualClass (h.mixedDM a) sm₁ f E H₁ =
        rationalChowReindex (by omega : b₂ + (r₀ : ℤ) - r₁ = b₁ + (r₀ : ℤ) - r₁)
          (behrendFantechiVirtualClass (h.mixedDM a) sm₂ f E H₂) := by
    intro b₁ b₂ hb f r₁ r₀ sm₁ sm₂ E H₁ H₂ hHEq
    subst hb
    have hBeq : sm₁ = sm₂ := Subsingleton.elim _ _
    subst hBeq
    cases eq_of_heq hHEq
    exact (rationalChowReindex_self _ _).symm
  have hVC₁' := hBack hb₁.symm hB₁ (A1.stageBase a) (A1.stage a) H₁' (H1.stage a) hHEq₁
  have hVC₂' := hBack hb₁.symm hB₁ (A2.stageBase a) (A2.stage a) H₂' (H2.stage a) hHEq₂
  -- Combine into one reindex between the two literally-stated virtual classes of pair `a`.
  have hVC₁ : behrendFantechiVirtualClass (h.mixedDM a) (A1.stageBase a) (A1.diagram.stage a)
        (A1.stage a) (H1.stage a) =
      rationalChowReindex ω1
        (behrendFantechiVirtualClass (h.mixedDM a) hB₁ (A1.diagram.stage a) (A1.stage a) H₁') := by
    have h1 : rationalChowReindex ω1
          (behrendFantechiVirtualClass (h.mixedDM a) hB₁ (A1.diagram.stage a) (A1.stage a) H₁') =
        behrendFantechiVirtualClass (h.mixedDM a) (A1.stageBase a) (A1.diagram.stage a)
          (A1.stage a) (H1.stage a) := by
      rw [hVC₁', rationalChowReindex_trans]
      exact rationalChowReindex_self _ _
    exact h1.symm
  have hVC₂ : behrendFantechiVirtualClass (h.mixedDM a) (A2.stageBase a) (A2.diagram.stage a)
        (A2.stage a) (H2.stage a) =
      rationalChowReindex ω2.symm
        (behrendFantechiVirtualClass (h.mixedDM a) hB₁ (A2.diagram.stage a) (A2.stage a) H₂') := by
    have h1 : rationalChowReindex ω2.symm
          (behrendFantechiVirtualClass (h.mixedDM a) hB₁ (A2.diagram.stage a) (A2.stage a) H₂') =
        behrendFantechiVirtualClass (h.mixedDM a) (A2.stageBase a) (A2.diagram.stage a)
          (A2.stage a) (H2.stage a) := by
      rw [hVC₂', rationalChowReindex_trans]
      exact rationalChowReindex_self _ _
    exact h1.symm
  have e2 : behrendFantechiVirtualClass (h.mixedDM a) hB₁ (A2.diagram.stage a) (A2.stage a) H₂' =
      rationalChowReindex ω2
        (behrendFantechiVirtualClass (h.mixedDM a) (A2.stageBase a) (A2.diagram.stage a)
          (A2.stage a) (H2.stage a)) := by
    have h1 : rationalChowReindex ω2
          (behrendFantechiVirtualClass (h.mixedDM a) (A2.stageBase a) (A2.diagram.stage a)
            (A2.stage a) (H2.stage a)) =
        behrendFantechiVirtualClass (h.mixedDM a) hB₁ (A2.diagram.stage a) (A2.stage a) H₂' := by
      rw [hVC₂, rationalChowReindex_trans]
      exact rationalChowReindex_self _ _
    exact h1.symm
  have hstep : behrendFantechiVirtualClass (h.mixedDM a) (A1.stageBase a) (A1.diagram.stage a)
        (A1.stage a) (H1.stage a) =
      rationalChowReindex hS
        (behrendFantechiVirtualClass (h.mixedDM a) (A2.stageBase a) (A2.diagram.stage a)
          (A2.stage a) (H2.stage a)) := by
    rw [hVC₁, hvir, e2, rationalChowReindex_trans ω2 hdeg.symm,
      rationalChowReindex_trans (ω2.trans hdeg.symm) ω1]

  -- Smooth base change from each stage to the common comparison stage (theory 2).
  have first₂ := behrendFantechiVirtualClass_smoothBaseChange (h.mixedDM a) (h.comparisonDM a c)
    (A2.stageBase a) (A2.commonBase a c) (A2.diagram.stage a) (A2.diagram.common a c)
    (a.commonFst c q) (a.commonFst c D.baseAction) (A2.diagram.fstCell a c)
    (H2.fstCartesian a c) (H2.fstSmooth a c) (h.fstFlat a c) (h.fstDim a c) rfl
    (A2.stage a) (A2.common a c) (A2.fstPullback a c) (H2.stage a) (H2.common a c)
  have second₂ := behrendFantechiVirtualClass_smoothBaseChange (h.mixedDM c) (h.comparisonDM a c)
    (A2.stageBase c) (A2.commonBase a c) (A2.diagram.stage c) (A2.diagram.common a c)
    (a.commonSnd c q) (a.commonSnd c D.baseAction) (A2.diagram.sndCell a c)
    (H2.sndCartesian a c) (H2.sndSmooth a c) (h.sndFlat a c) (h.sndDim a c)
    (by omega)
    (A2.stage c) (A2.common a c) (A2.sndPullback a c) (H2.stage c) (H2.common a c)
  -- The flat Chow pullback commutes with reindex along the shifted degree.
  have hpull : ∀ {k k' : ℤ} (hk : k = k') (x : rationalChowGroup (a.mixed q).X k),
      rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM a) (a.commonFst c q)
          (h.fstFlat a c) c.pair.dimension (h.fstDim a c) k' (rationalChowReindex hk x) =
        rationalChowReindex (congrArg (· + (c.pair.dimension : ℤ)) hk)
          (rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM a) (a.commonFst c q)
            (h.fstFlat a c) c.pair.dimension (h.fstDim a c) k x) := by
    intro k k' hk x
    subst hk
    rw [rationalChowReindex_rfl x, rationalChowReindex_self]
  -- Invert the two smooth base change equalities.
  have hωPB : (0 : ℤ) + ↑a.pair.dimension - ↑(1 : ℕ) + ↑r₀₂ - ↑r₁₂ + ↑c.pair.dimension =
      ((0 : ℤ) + ↑a.pair.dimension - ↑(1 : ℕ) + ↑c.pair.dimension) + ↑r₀₂ - ↑r₁₂ := by omega
  have hVB : ((0 : ℤ) + ↑c.pair.dimension - ↑(1 : ℕ) + ↑r₀₂ - ↑r₁₂) + ↑a.pair.dimension =
      ((0 : ℤ) + ↑a.pair.dimension - ↑(1 : ℕ) + ↑c.pair.dimension) + ↑r₀₂ - ↑r₁₂ := by omega
  have hPB₂ : rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM a) (a.commonFst c q)
        (h.fstFlat a c) c.pair.dimension (h.fstDim a c) _
          (behrendFantechiVirtualClass (h.mixedDM a) (A2.stageBase a) (A2.diagram.stage a)
            (A2.stage a) (H2.stage a)) =
      rationalChowReindex hωPB.symm
        (behrendFantechiVirtualClass (h.comparisonDM a c) (A2.commonBase a c)
          (A2.diagram.common a c) (A2.common a c) (H2.common a c)) := by
    have h1 : rationalChowReindex hωPB
          (rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM a) (a.commonFst c q)
            (h.fstFlat a c) c.pair.dimension (h.fstDim a c) _
              (behrendFantechiVirtualClass (h.mixedDM a) (A2.stageBase a) (A2.diagram.stage a)
                (A2.stage a) (H2.stage a))) =
        behrendFantechiVirtualClass (h.comparisonDM a c) (A2.commonBase a c)
          (A2.diagram.common a c) (A2.common a c) (H2.common a c) := first₂
    have h2 : rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM a) (a.commonFst c q)
          (h.fstFlat a c) c.pair.dimension (h.fstDim a c) _
            (behrendFantechiVirtualClass (h.mixedDM a) (A2.stageBase a) (A2.diagram.stage a)
              (A2.stage a) (H2.stage a)) =
        rationalChowReindex hωPB.symm
          (rationalChowReindex hωPB
            (rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM a) (a.commonFst c q)
              (h.fstFlat a c) c.pair.dimension (h.fstDim a c) _
                (behrendFantechiVirtualClass (h.mixedDM a) (A2.stageBase a)
                  (A2.diagram.stage a) (A2.stage a) (H2.stage a)))) := by
      rw [rationalChowReindex_trans hωPB hωPB.symm _, rationalChowReindex_self]
    rw [h2, h1]
  have hVCommBack : behrendFantechiVirtualClass (h.comparisonDM a c) (A2.commonBase a c)
        (A2.diagram.common a c) (A2.common a c) (H2.common a c) =
      rationalChowReindex hVB
        (rationalChowFlatPullback (h.comparisonDM a c) (h.mixedDM c) (a.commonSnd c q)
          (h.sndFlat a c) a.pair.dimension (h.sndDim a c) _
            (behrendFantechiVirtualClass (h.mixedDM c) (A2.stageBase c) (A2.diagram.stage c)
              (A2.stage c) (H2.stage c))) := second₂.symm
  have hT1 := (congrArg (· + (c.pair.dimension : ℤ)) hS).trans e
  have hT2 := hωPB.symm.trans hT1
  -- Assemble: replace the first class, commute, cross to the common stage, cross back.
  rw [hstep, hpull hS _, rationalChowReindex_trans (congrArg (· + (c.pair.dimension : ℤ)) hS) e _]
  rw [hPB₂, rationalChowReindex_trans hωPB.symm hT1 _, hVCommBack]
  rw [rationalChowReindex_trans hVB hT2 _, rationalChowReindex_self]

end HodgeAtoms.Stack
