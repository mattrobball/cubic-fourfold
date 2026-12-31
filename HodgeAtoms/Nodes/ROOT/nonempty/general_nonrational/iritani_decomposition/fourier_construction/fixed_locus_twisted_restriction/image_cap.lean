module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.basis_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.laurent_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.support_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_closed
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_avoid.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coherent_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.retract_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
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



local notation "Λ" => Polynomial ℂ

open MonoidalCategory CartesianMonoidalCategory QRR
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

theorem bigJFixed_image_cap :
    ∀ (Y : SmoothProjectiveComplexVariety) [actY : ModObj (T₀).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
    let n := 3
    let β : IntegralSingularHomology 2 (ComplexPoint Y.over) := 0
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    ∀ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let M := X.toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
    let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    ∀ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
        (inferInstance : Flat (T).X.hom))
      (r₁ r₀ : ℕ), IsNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E →
      E.underlying.HasRanks r₁ r₀ →
      let v := (r₀ : ℤ) - r₁
      v = gwVirtualDimension Y n β →
      let C := ConnectedComponents (StackPoints R.stackOver.X)
      ∀ (c : C) (I : FixedComponentLocalizationInclusion X R.toOriginalOver c),
      let Fc := trivialEquivariantDMStack I.stack I.isDM 1
      ∀ (x : LocalizedEquivariantChow Fc)
        (L : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
        (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
        (χ : ULift.{0} (Fin 1) →₀ ℤ),
        (CoherentFixedComponentContribution 1 I.stack I.isDM X.stack rfl X.isDM.1 hS
          X.action (degreeStableMapStrictSliceAction Y T hT n β) act hGX I.equivariant
          E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso Fc x) →
        (∀ i, IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i (L i)) →
        (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
          TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ →
        coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
          (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1 →
        (Stack.IsClosedImmersion (I.component.left.vcomp
          (R.toOriginalOver.left.vcomp (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) 0).left))) →
        let f := I.component.left.vcomp (R.toOriginalOver.left.vcomp
          (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) 0).left)
        (∀ (Z : Scheme.{0}) (j : Z ⟶ Y.scheme),
          (∃ v, ((f.app ⟨op Z⟩).toFunctor.obj v).down.as = j) ↔
            ∃ k : Z ⟶ F.scheme, k ≫ i.left = j) →
        let G := Fc.toStackOver
        ∀ (proper : dmFiniteTypeProperStacks.IsProperStack G)
          (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
          (hc : coarseModuliSpaceDMStack G I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left),
        let A := complexAlgebraicSpaceRealization.obj U
        letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
        letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
        let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
        let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
        let ev := fun i : Fin n =>
          let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
            R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)
          let f := (coarseModuliFactorOver I.isDM π hc
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark)).val
          cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
        ∀ (r : ContinuousMap A (ComplexPoint F.over))
          (hr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v),
          ev 0 = (Point.continuousMap i).comp r →
          ∃ e : Polynomial (CohomologyRing F),
            e.toLaurent = gradedBundleEquivariantEulerClass F Wt V ∧
            ∀ (q : Polynomial (CohomologyRing F)) (l : ℤ),
              (bigJFixed_componentScalar A
                (localizedTrivialActionBettiCycleClass 1 I.stack I.isDM proper π hc coeff x)
                ((borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
                  (borelCohomologyRingPullback (R := ℂ) r hr
                    (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
                      (q * e))))).coeff l = cohomologyForm F (q.toLaurent.coeff l) := by
  intro Y actY
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T).X Y.over := liftedTorusModObj Y.over
  intro F i hi hf Wt hw V hV
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro n β hT b
  let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro X M act base hS hGX hGS
  let _ := (torusReparametrizations_isFiltered hT).1
  intro R s hR actS ha m E r₁ r₀ hE hrank v hv C c I Fc x L coeff χ hx hL hb hχ hclosed f him
  intro G proper U π hc A p cmp ev
  let : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
  let : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
  intro r hr hev
  let vY := stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) 0
  let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ R.toOriginalOver vY
  let u := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark
  have hvY : vY.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr (bigJFixed_evaluation_equiv Y T hT (𝟙 T) 0)
  have hdim : (r₀ : ℤ) - r₁ = (TopologicalSpace.dim Y.over.left : ℤ) := by
    refine hv.trans ?_
    rw [gwVirtualDimension_eq Y (TopologicalSpace.dim Y.over.left)]
    simp [β,n]
  obtain ⟨y,hm,hy⟩ := bigJFixed_coherent_pairing F (fun _ _ => rfl) i I.stack I.isDM
    proper π hc coeff u hclosed him Y X.stack X.isDM vY hvY hS E.underlying hrank hdim X.action
    (degreeStableMapStrictSliceAction Y T hT n β) act hGX I.equivariant E.sourceDescent.descentIso
    x hx (fun _ _ => rfl) r hr hev
  obtain ⟨e,he⟩ := bigJFixed_euler_polynomial F Wt V
  refine ⟨e,he,?_⟩
  have hmove := bigJFixed_moving_pairing Y F i hf hw V hV b R hR actS ha m E r₁ r₀
    hE hrank hv c I x y coeff χ hm hb hχ hclosed him proper U π hc
    r hr hev e he
  intro z l
  exact (hmove z l).trans (hy z l)

end HodgeAtoms
