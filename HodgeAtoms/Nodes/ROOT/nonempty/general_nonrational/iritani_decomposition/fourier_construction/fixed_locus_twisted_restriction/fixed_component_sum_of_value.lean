module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_sum
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_sum.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.word_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lift_torus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.lifted_torus_action

public noncomputable section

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
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Laur" => LaurentPolynomial ℂ

open MonoidalCategory CartesianMonoidalCategory

/-- Every primary equivariant invariant is the sum of the integrals of its insertions over the
fixed components, for a torus action read from the torus indexed by `Fin 1`. -/
theorem isStableMapFixedComponentSum_of_value_lifted (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.over.hom) (hd : d ≠ 0 ∨ 3 ≤ n) :
    letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
    letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
    ∀ (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (p : Polynomial ℂ),
      IsGeometricBorelDescendantValue Y n d ins (fun _ => 0) p →
      IsStableMapFixedComponentSum Y n d ins (Polynomial.toLaurent p) := by
  classical
  letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
  intro ins p hp
  rw [isStableMapFixedComponentSum_iff]
  have build : ∀ j : representedStableMapNumericalFiber Y d, ∃ t : Laur,
      (∃ R : ℕ, ∀ r : ℕ, R ≤ r →
        ∃ q : Polynomial ℂ, Polynomial.toLaurent q = LaurentPolynomial.T r * t ∧
        ∀ (i : ℕ), ∃ N, ∀ s : ℕ, N ≤ s →
        ∀ A : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
          (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
        IsGeometricStableMapBorelStage Y n j.val.2 s A →
        (borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) q)) i =
          (borelStageRestriction PUnit.{1} s
            (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (Polynomial.X ^ r)) *
            cohomologyInvTotal (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
            (fun _ => d) (fun _ => True) (by intro u; simp) (A.reindex Subtype.val)
            (fun l => borelStageRestriction (ComplexPoint Y.over) s (ins l)) (fun _ => 0))) i) ∧
        let β := j.val.2
        let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
        ∃ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
        letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
        let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
        let M := X.toStackOver
        let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
        let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
        let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
        let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
        let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
        letI := (torusReparametrizations_isFiltered hT).1
        ∃ R : ReparametrizedHomotopyFixedData X.stack X.action,
        let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
        (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
          (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) ∧
        ∃ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
          (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
          (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
          (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
            (inferInstance : Flat (T).X.hom))
          (r₁ r₀ : ℕ), IsNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E ∧
          E.underlying.HasRanks r₁ r₀ ∧
          let v := (r₀ : ℤ) - r₁
          v = gwVirtualDimension Y n β ∧
          let C := ConnectedComponents (StackPoints R.stackOver.X)
          ∃ (_ : Fintype C) (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c),
          let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
          ∃ (x : ∀ c, LocalizedEquivariantChow (F c))
            (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
            (χ : ULift.{0} (Fin 1) →₀ ℤ),
            (∀ c, CoherentFixedComponentContribution 1 (I c).stack (I c).isDM X.stack rfl X.isDM.1 hS
              X.action (degreeStableMapStrictSliceAction Y T hT n β) act hGX (I c).equivariant
              E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso (F c) (x c)) ∧
            (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
              (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
              TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ ∧
            coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
              (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 ∧
            ∃ summand : C → Laur,
            t = ∑ c, summand c ∧
            ∀ c : C,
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
            summand c =
              bigJFixed_componentScalar A
                (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff (x c))
                ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
                  (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (ins i))).prod) := by
    intro j
    let β := j.val.2
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    obtain ⟨v₀,w₀,hv₀,hstage,z,h⟩ := bigJFixed_represented_localization Y n d hd j
    have test := bigJFixed_word_evaluation Y n d hd j rfl ins (fun _ => 0) v₀ w₀ hv₀ hstage z
    let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction z.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let := (torusReparametrizations_isFiltered hT).1
    obtain ⟨R,hs,actS,ht,m,E,r₁,r₀,hn,hr,hv,w,heq,L,coeff,χ,hl,hb',hc,fin,I,x,e,y,hx,hy,hcap⟩ := h
    let C := ConnectedComponents (StackPoints R.stackOver.X)
    let : Fintype C := fin
    let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
    have coarse := fun c : C => bigJFixed_coarse_fixed Y hT n β R.toOriginalOver (I c)
    choose proper U π hU hg using coarse
    let A := fun c => complexAlgebraicSpaceRealization.obj (U c)
    let : ∀ c, MulAction ℂˣ (A c) := fun c => Action.instMulAction (Action.trivial (V := Type) ℂˣ (A c))
    let : ∀ c, ContinuousSMul ℂˣ (A c) := fun c => trivialTorusAction_continuousSMul (A c)
    let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
    let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
    let ev := fun (c : C) (i : Fin n) =>
      let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
        R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)
      let f := (coarseModuliFactorOver (I c).isDM (π c) (hU c)
        (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
      cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
    have he : ∀ c i (t : ℂˣ) (u : A c), ev c i (t • u) = t • ev c i u :=
      fun c i t u => (bigJFixed_lift_torus Y.over z.val z.property (ev c i u) (hg c i u) t).symm
    let summand := fun c =>
      bigJFixed_componentScalar (A c)
        (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM (proper c) (π c) (hU c) coeff (x c))
        ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv (A c) (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) (ev c i) (he c i) (ins i))).prod)
    refine ⟨∑ c, summand c, ?_, z, R, hs, actS, ht, m, E, r₁, r₀, hn.natural, hr, hv, fin, I, x, coeff,
      χ, hx, hb', hc, summand, rfl, fun c => ⟨proper c, U c, π c, hU c, he c, rfl⟩⟩
    refine test R _ w (hv.trans hv₀.symm) heq L coeff χ hl hb' hc fin I x e y hy hcap summand ?_
    intro c
    refine ⟨proper c, U c, π c, hU c, he c, ?_⟩
    have hone : ((List.ofFn fun i : Fin n => localizedEquivariantChernCap (F c)
        (stackFiniteLocallyFree_pullback (stackActionQuotientMap T (F c).stack X.stack
          (F c).action X.action (I c).equivariant).left (L i)) 1 ^ 0).reverse.prod) (x c) = x c := by
      simp
    exact congrArg (fun q => bigJFixed_componentScalar (A c)
      (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM (proper c) (π c) (hU c) coeff q)
      ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv (A c) (fun _ _ => rfl)).symm
        (borelCohomologyRingPullback (R := ℂ) (ev c i) (he c i) (ins i))).prod)) hone.symm
  choose h hh data using build
  exact ⟨h, bigJFixed_cleared_fiber_sum Y n d ins (fun _ => 0) p hp h hh, data⟩

/-- Every primary equivariant invariant of a smooth projective variety with a rank-one torus
action is the sum of the integrals of its insertions over the fixed components. -/
theorem isStableMapFixedComponentSum_of_value (Y : SmoothProjectiveComplexVariety)
    [actY : ModObj (T).X Y.over] [mu : MulAction ℂˣ (ComplexPoint Y.over)]
    [cont : ContinuousSMul ℂˣ (ComplexPoint Y.over)] (action : IsRankOneTorusAction Y) (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.over.hom) (hd : d ≠ 0 ∨ 3 ≤ n)
    (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (p : Polynomial ℂ)
    (hp : IsGeometricBorelDescendantValue Y n d ins (fun _ => 0) p) :
    IsStableMapFixedComponentSum Y n d ins (Polynomial.toLaurent p) := by
  obtain ⟨a₀, ha⟩ := liftedTorusModObj_surjective Y.over actY
  have hmu : (letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom) = mu := by
    apply MulAction.ext
    funext t x
    let q := (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
      (sigma := ULift (Fin 1))).symm (fun _ => t)
    have h₁ := liftedTorusAction_coordinates a₀ (ClosedPointAction.baseIso.inv ≫ q) x
    have h₂ := action (ClosedPointAction.baseIso.inv ≫ q) x
    rw [Iso.hom_inv_id_assoc] at h₁ h₂
    simp only [q, MulEquiv.apply_symm_apply] at h₁ h₂
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    have hdef := (@liftedTorusModObj_def Y.over a₀).symm.trans ha
    exact congrArg (fun c : ModObj (T).X Y.over =>
      letI := c
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      (ClosedPointAction.baseIso.inv ≫ q) • x) hdef
  subst ha
  subst hmu
  exact isStableMapFixedComponentSum_of_value_lifted Y n d hd ins p hp

end HodgeAtoms
