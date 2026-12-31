module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_end
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.disjoint_moment
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.last_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coord_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.basis
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.point_polynomial
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.independent
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.lifted_torus_action

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_endpoint.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.occupied_leg
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse.api
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj MonoidalCategory
namespace HodgeAtoms
open QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ



local notation "Λ" => Polynomial ℂ

open MonoidalCategory CartesianMonoidalCategory QRR
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
open scoped TensorProduct

open AlgebraicTopology.Singular


open Stack TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Pseudofunctor.StrongTrans
set_option quotPrecheck false in
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
set_option backward.isDefEq.respectTransparency false


open scoped Classical


attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false
open scoped Bicategory
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _

/-- Choose the inverse presentations on all represented classes before
contracting a stable slot. The chosen moving branches retain their
localization, marked lines and common formula for every integer power. -/
theorem bigJFixed_inverse_branches :
    ∀ (Y : SmoothProjectiveComplexVariety) [_actY : ModObj (T₀).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (_hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
        ∀ (heq : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
            Point.continuousMap i (t • q) = t • Point.continuousMap i q),
        let B := BorelCohomologyRing (ComplexPoint Y.over) ℂ
        let res := fun x : B => (borelTrivialActionPolynomialEquiv (ComplexPoint F.over)
          (fun _ _ => rfl)).symm (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap i) heq x)
    ∀ {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
      {N : ℕ},
    letI : Module Λ B := Module.compHom B
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) Λ B) (bd : Fin N → B)
      (_hbd : ∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
        (if i = j then 1 else 0))
      (δ : Fin N → ℕ) (_hb : ∀ j k, k ≠ δ j → (b j) k = 0)
      (deg : I → ℕ) (_hφ : ∀ r, φ r ∈ DirectSum.summand ℂ (cohomologyPart F) (deg r)),
    let coord := fun x r => TensorProduct.rid ℂ Laur
      ((φ.coord r).lTensor Laur (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (res x)))


    ∀ (D : ∀ m : ℕ, effectiveNumericalCurveClasses Y.over.hom →
        (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → Laur)

      (_ : IsBigJFixedInverse Y b D)
      (m₀ : ℕ) (d : effectiveNumericalCurveClasses Y.over.hom) (_ : d ≠ 0 ∨ 3 ≤ m₀+1),
    let n := m₀ + 1
    let J := ↥(representedStableMapNumericalFiber Y d)
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI := (torusReparametrizations_isFiltered hT).1
    ∃ ρ : J → {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    let Z := fun j : J =>
      letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction (ρ j).val.hom.hom Y.over
      stableMapEquivariantChowStack Y T hT n j.val.2 (𝟙 T)
    ∃ R : ∀ j, ReparametrizedHomotopyFixedData (Z j).stack (Z j).action,
    let K := fun j => ConnectedComponents (StackPoints (R j).stackOver.X)
    let good := fun (j : J) (inc : ∀ c, FixedComponentLocalizationInclusion (Z j) (R j).toOriginalOver c)
        (nil : K j → Prop) (summand : K j → (Fin n → Fin N) → (Fin m₀ → ℕ) → ℤ → Laur) =>
    let β := j.val.2
    let basis := fun l => b l
    let b := ρ j
    let R := R j
    let I := inc
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) ∧
    ∃ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T).X.hom))
      (r₁ r₀ : ℕ), IsMarkedNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E ∧
      E.underlying.HasRanks r₁ r₀ ∧
      let v := (r₀ : ℤ) - r₁
      v = gwVirtualDimension Y n β ∧
      let F := fun c => trivialEquivariantDMStack (I c).stack (I c).isDM 1
      ∃ (x : ∀ c, LocalizedEquivariantChow (F c))
        (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
        (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
        (χ : ULift.{0} (Fin 1) →₀ ℤ),
        (∀ c, CoherentFixedComponentContribution 1 (I c).stack (I c).isDM X.stack rfl X.isDM.1 hS
          X.action (degreeStableMapStrictSliceAction Y T hT n β) act hGX (I c).equivariant
          E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso (F c) (x c)) ∧
        (∀ i, IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i (L i)) ∧
        (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
          TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ ∧
        coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
          (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 ∧
        let cap := fun c i => localizedEquivariantChernCap (F c)
          (stackFiniteLocallyFree_pullback (stackActionQuotientMap T (F c).stack X.stack
            (F c).action X.action (I c).equivariant).left (L i)) 1
        (∀ c, nil c ↔ IsNilpotent (cap c (Fin.last m₀))) ∧
        ∀ c : K j, ¬ nil c →
        ∃ ψ : (Module.End (Localization (equivariantChowDenominators.{0} 1))
          (LocalizedEquivariantChow (F c)))ˣ,
        ↑ψ = cap c (Fin.last m₀) ∧
        let G := (F c).toStackOver
        ∃ (proper : dmFiniteTypeProperStacks.IsProperStack G)
          (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
          (hc : coarseModuliSpaceDMStack G (I c).isDM.1 (I c).isDM.2.1 (I c).isDM.2.2 U.left π.left),
        let A := complexAlgebraicSpaceRealization.obj U
        letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
        letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
        let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
        let homeo := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
        let ev := fun i : Fin n =>
          let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
            R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)
          let f := (coarseModuliFactorOver (I c).isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
          homeo.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
        ∃ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
        ∀ idx k l, summand c idx k l =
          bigJFixed_componentScalar A
            (localizedTrivialActionBettiCycleClass 1 (I c).stack (I c).isDM proper π hc coeff
              ((↑(ψ ^ (-l - 1)) : Module.End (Localization (equivariantChowDenominators.{0} 1))
                (LocalizedEquivariantChow (F c)))
                (((List.ofFn fun i : Fin m₀ => cap c i.castSucc ^ k i).reverse.prod) (x c))))
            ((List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
              (borelCohomologyRingPullback (R := ℂ) (ev i) (he i) (basis (idx i)))).prod)
    ∃ (_ : ∀ j, Fintype (K j)) (inc : ∀ j c, FixedComponentLocalizationInclusion (Z j) (R j).toOriginalOver c)
      (nil : ∀ j, K j → Prop) (H : ∀ j, K j → (Fin n → Fin N) → (Fin m₀ → ℕ) → ℤ → Laur),
    (∀ j, good j (inc j) (nil j) (H j)) ∧
    let X := fun j c => StackOver.ofSlice (inc j c).stack.val
      (inc j c).stack.property.1 (inc j c).stack.property.2
    let f := fun (j : J) (c : K j) (l : Fin n) =>
      letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction (ρ j).val.hom.hom Y.over
      cmp (inc j c).component (cmp (R j).toOriginalOver
        (stableMapMarkedEvaluationOver Y T hT n j.val.2 (𝟙 T) l))
    let hit := fun j c => ∃ (x : (X j c).X.toSchPseudofunctor.obj ⟨op S⟩) (p : S ⟶ F.scheme),
      p ≫ i.left = (((f j c (Fin.last m₀)).left.app ⟨op S⟩).toFunctor.obj x).down.as
    let e := fun j => (Fintype.equivFin (K j)).symm
    let U := Σ j, {a : Fin (Fintype.card (K j)) // ¬ nil j (e j a) ∧ hit j (e j a)}
    (∀ x : U, dmFiniteTypeProperStacks.IsProperStack (X x.1 (e x.1 x.2.val))) ∧
    ∀ (k : Fin m₀ → ℕ) (w : Fin m₀ → Fin N) t r,
    bigJFixed_leg δ (fun j => coord (b j)) (fun j => coord (bd j)) D m₀ d k t w r =
      ∑ x : U, (-1 : Laur)^(t+1) * ∑ l, (-1 : Laur)^δ l *
        H x.1 (e x.1 x.2.val) (Fin.snoc (α := fun _ => Fin N) w l) k t * coord (bd l) r := by
  classical
  intro Y actY
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let act : ModObj (T).X Y.over := liftedTorusModObj Y.over
  intro F i hi hf Wt hw V hV
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro heq B res I _ _ φ N
  let : Module Λ B := Module.compHom B
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b bd hbd δ hb deg hφ coord D hD m₀ d stable n J hT
  let := (torusReparametrizations_isFiltered hT).1
  obtain ⟨h,hs,hj⟩ := (IsBigJFixedInverse_iff Y b D).mp hD m₀ d stable
  choose ρ R hr using hj
  refine ⟨ρ,R,?_⟩
  intro K good
  have key (j : J) : ∃ (_ : Fintype (K j)) (inc : ∀ c, FixedComponentLocalizationInclusion _ (R j).toOriginalOver c)
      (nil : K j → Prop) (H : K j → (Fin n → Fin N) → (Fin m₀ → ℕ) → ℤ → Laur),
      good j inc nil H ∧ ∀ idx k l, h j idx k l = ∑ c, if nil c then 0 else H c idx k l := by
    obtain ⟨hP,actS,ha,mm,E,r₁,r₀,hn,hk,hv,ft,inc,x,L,coeff,χ,hc,hm,hχ,hcoef,H,hcap,hpsi⟩ := hr j
    let nil := fun c : K j => IsNilpotent (localizedEquivariantChernCap
      (trivialEquivariantDMStack (inc c).stack (inc c).isDM 1)
      (stackFiniteLocallyFree_pullback (stackActionQuotientMap T _ _ _ _
        (inc c).equivariant).left (L (Fin.last m₀))) 1)
    exact ⟨ft,inc,nil,H,⟨hP,actS,ha,mm,E,r₁,r₀,hn,hk,hv,x,L,coeff,χ,hc,hm,hχ,hcoef,
      fun _ => Iff.rfl,hpsi⟩,hcap⟩
  choose ft inc nil H hkey using key
  refine ⟨ft,inc,nil,H,fun j => (hkey j).1,?_⟩
  intro X f hit e U
  constructor
  · intro x
    obtain ⟨_hP,_act,_ha,_mm,_E,_r₁,_r₀,_hn,_hk,_hv,_x,_L,_coeff,_χ,_hc,_hm,_hχ,_hcoef,_hnil,hp⟩ := (hkey x.1).1
    obtain ⟨_,_,proper,_⟩ := hp _ x.2.property.1
    exact proper
  · intro k w
    refine bigJFixed_inverse_fibre Y F i hf hw V hV heq φ b bd hbd δ hb deg hφ D m₀ d k w stable
      nil (fun j c t l => H j c (Fin.snoc (α := fun _ => Fin N) w l) k t)
      X (fun j c => (inc j c).isDM) f ?_ ?_
    · intro t l
      rw [hs]
      exact Finset.sum_congr rfl fun j _ => (hkey j).2 _ _ _
    · intro j c hn t
      obtain ⟨_hP,_act,_ha,_mm,_E,_r₁,_r₀,_hn,_hk,_hv,_x,_L,_coeff,_χ,_hc,_hm,_hχ,_hcoef,_hnil,hp⟩ := (hkey j).1
      obtain ⟨ψ,_,proper,M,π,hπ,he,hform⟩ := hp c hn
      exact ⟨M,π,hπ,he,_,fun l => hform (Fin.snoc (α := fun _ => Fin N) w l) k t⟩

end HodgeAtoms
