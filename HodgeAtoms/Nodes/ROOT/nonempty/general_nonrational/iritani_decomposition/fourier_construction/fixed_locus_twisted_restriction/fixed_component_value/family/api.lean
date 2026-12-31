module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_family_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_family_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_factor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_polynomial
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076»
import HodgeAtoms.Nodes.«def».chow.stack_points
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

/-- If one component of the fixed stack is a smooth variety `F` with moving part the sum of the
bundles `V w`, the dimension is `dim F` plus the ranks of the `V w`, and the insertions vanish on
every other component, then the value at one of the sum over the fixed components is the integral
over `F` of the restricted insertions divided by the Euler class of the moving part. -/
@[blueprint "HodgeAtoms.isStableMapFixedComponentValue_eq_of_family"]
theorem isStableMapFixedComponentValue_eq_of_family (Y : SmoothProjectiveComplexVariety)
    [actY : ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] {n : ℕ}
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (ins : Fin (n + 1) → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (t : Laur)
    (ht : IsStableMapFixedComponentValue Y (n + 1) β ins t)
    (F : SmoothProjectiveComplexVariety) (i : Fin (n + 1) → (F.over ⟶ Y.over))
    [IsClosedImmersion (i 0).left]
    {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hdim : gwVirtualDimension Y (n + 1) β = (TopologicalSpace.dim F.over.left : ℤ) +
      ∑ w, ((V w).rank (genericPoint F.scheme) : ℤ))
    (hfam : let hT : IsSplitTorusOver T :=
        ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
      ∀ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
      letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
      let X := stableMapEquivariantChowStack Y T hT (n + 1) β (𝟙 T)
      let M := X.toStackOver
      let act := (torusStableMapPostcompositionAction Y T hT (n + 1) β).descendedAction
      let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
      let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
      let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
      let hGS := (groupSchemeActionProduct_isDeligneMumford T base
        (schemeStack_isDeligneMumford S)).isAlgebraicStack
      letI := (torusReparametrizations_isFiltered hT).1
      ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
      let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
      (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
        (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
      ∀ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
        (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
        (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
        (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS
          (inferInstance : Flat (T).X.hom)),
      IsNaturalStableMapObstructionTheory Y T hT (𝟙 T) (n + 1) β E →
      ∀ (I : ∀ c : ConnectedComponents (StackPoints R.stackOver.X),
          FixedComponentLocalizationInclusion X R.toOriginalOver c)
        (χ : ULift.{0} (Fin 1) →₀ ℤ),
      (b.val ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ))) =
        TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ →
      let ev := fun (m : Fin (n + 1)) (c : ConnectedComponents (StackPoints R.stackOver.X)) =>
        (I c).component.left.vcomp (R.toOriginalOver.left.vcomp
          (stableMapMarkedEvaluationOver Y T hT (n + 1) β (𝟙 T) m).left)
      ∃ d, Stack.IsClosedImmersion (ev 0 d) ∧
        (∀ (Z : Scheme.{0}) (h : Z ⟶ Y.scheme),
          (∃ v, (((ev 0 d).app ⟨op Z⟩).toFunctor.obj v).down.as = h) ↔
            ∃ l : Z ⟶ F.scheme, l ≫ (i 0).left = h) ∧
        (∀ v, ∃ l : S ⟶ F.scheme, ∀ m,
          (((ev m d).app ⟨op S⟩).toFunctor.obj v).down.as = l ≫ (i m).left) ∧
        bigJFixedMovingData 1 (I d).stack (I d).isDM X.stack X.isDM.1 X.action
          (degreeStableMapStrictSliceAction Y T hT (n + 1) β) act hGX (I d).equivariant
          (K := DerivedCategory.Q.obj E.underlying.resolution) E.sourceDescent.descentIso
          (bigJFixedMovingPresentation (I d).stack (I d).isDM F (i 0) V χ (ev 0 d)) ∧
        ∀ c ≠ d, ∀ (A : TopCat.{0}),
          letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
          letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
          Nonempty A →
          ∀ (g : Fin (n + 1) → C(A, ComplexPoint Y.over))
            (hg : ∀ m (t : ℂˣ) (u : A), g m (t • u) = t • g m u),
          (∀ u, ∃ v, ∀ m,
            (g m u : ComplexPoint Y.over).left = (((ev m c).app ⟨op S⟩).toFunctor.obj v).down.as) →
          (∀ (m) (F₁ F₂ : Over S) (i₁ : F₁ ⟶ Y.over) (i₂ : F₂ ⟶ Y.over)
            [IsClosedImmersion i₁.left] [IsClosedImmersion i₂.left],
            (∀ q₁ q₂, Point.map i₁ q₁ ≠ Point.map i₂ q₂) →
            (∀ u, (∃ q, Point.map i₁ q = g m u) ∨ ∃ q, Point.map i₂ q = g m u) →
            (∀ u, ∃ q, Point.map i₁ q = g m u) ∨ ∀ u, ∃ q, Point.map i₂ q = g m u) →
          (List.ofFn fun m => borelCohomologyRingPullback (R := ℂ) (g m) (hg m) (ins m)).prod = 0) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    ∀ (hi : ∀ m (t : ℂˣ) (x : ComplexPoint F.over),
        Point.continuousMap (i m) (t • x) = t • Point.continuousMap (i m) x)
      (q : Polynomial (QRR.CohomologyRing F)),
      q.toLaurent = gradedBundleEquivariantEulerClass F Wt V →
    ∀ u : QRR.CohomologyRing F,
      u * q.eval 1 = ((List.ofFn fun m =>
        (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)).symm
          (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap (i m)) (hi m)
            (ins m))).prod).eval 1 →
      LaurentPolynomial.eval₂ (RingHom.id ℂ) 1 t = QRR.cohomologyForm F u := by
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro hi q hq u hu
  obtain ⟨b,ht⟩ := ht
  let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  let hT : IsSplitTorusOver T :=
    ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let _ := (torusReparametrizations_isFiltered hT).1
  obtain ⟨R,hR,actS,ha,m,E,r₁,r₀,hE,hrank,hv,fin,I,x,coeff,χ,hx,hχ,hco,summand,hsum,hs⟩ := ht
  let X := stableMapEquivariantChowStack Y T hT (n + 1) β (𝟙 T)
  let act := (torusStableMapPostcompositionAction Y T hT (n + 1) β).descendedAction
  let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
  let hGX := groupSchemeActionProduct_isDeligneMumford T X.toStackOver X.isDM.1
  obtain ⟨d,hcl,him,hpt,hmov,hz⟩ := hfam b R hR actS ha m E hE I χ hχ
  let mark := fun m : Fin (n + 1) => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
    R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT (n + 1) β (𝟙 T) m)
  let f := fun c m => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
    (I c).component (mark m)
  have hconn (c) : ConnectedSpace (StackPoints
      (StackOver.ofSlice (I c).stack.val (I c).stack.property.1 (I c).stack.property.2).X) :=
    fixedComponent_connectedSpace (I c).component.left c (I c).isComponent
  let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
  let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
  rw [hsum, map_sum, Finset.sum_eq_single d]
  · obtain ⟨proper,U,π,hc,he,hse⟩ := hs d
    let A := complexAlgebraicSpaceRealization.obj U
    let : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
    let : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
    have := hconn d
    obtain ⟨-,hlift,-⟩ := fixedComponent_coarse_points (I d).isDM π hc Y.over (f d)
    obtain ⟨r,hr0⟩ := bigJFixed_coarse_factor (I d).isDM π hc (i 0) (f d 0)
      (fun v => (him S _).mp ⟨v,rfl⟩)
    have hrr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v := fun _ _ => rfl
    let ev := fun m => cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver (I d).isDM π hc (f d m)).val).hom
    have hev (m) : ev m = (Point.continuousMap (i m)).comp r := by
      refine ContinuousMap.ext fun u => Over.OverMorphism.ext ?_
      obtain ⟨v,hv⟩ := hlift u
      obtain ⟨l,hl⟩ := hpt v
      have h0 : (r u).left ≫ (i 0).left = l ≫ (i 0).left := by
        rw [← hl 0]
        exact (congrArg CommaMorphism.left (DFunLike.congr_fun hr0 u)).symm.trans (hv 0)
      have hlr : (r u).left = l := (cancel_mono (i 0).left).mp h0
      refine (hv m).trans ((hl m).trans ?_)
      rw [← hlr]
      rfl
    let EF := borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
    let EA := borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)
    let P := (List.ofFn fun m => EF.symm
      (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap (i m)) (hi m) (ins m))).prod
    have hpull (g : C(A, ComplexPoint Y.over)) (hg : ∀ (t : ℂˣ) (u : A), g (t • u) = t • g u) (m)
        (h : g = (Point.continuousMap (i m)).comp r) :
        borelCohomologyRingPullback (R := ℂ) g hg (ins m) =
          borelCohomologyRingPullback (R := ℂ) r hrr
            (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap (i m)) (hi m) (ins m)) := by
      subst h
      exact borelCohomologyRingPullback_comp _ (hi m) r hrr hg (ins m)
    have hprod : (List.ofFn fun m => EA.symm
        (borelCohomologyRingPullback (R := ℂ) (ev m) (he m) (ins m))).prod =
        EA.symm (borelCohomologyRingPullback (R := ℂ) r hrr (EF P)) := by
      rw [map_list_prod EF, map_list_prod (borelCohomologyRingPullback (R := ℂ) r hrr),
        map_list_prod EA.symm, List.map_ofFn, List.map_ofFn, List.map_ofFn]
      congr 2
      funext m
      change _ = EA.symm (borelCohomologyRingPullback (R := ℂ) r hrr (EF (EF.symm _)))
      rw [EF.apply_symm_apply, hpull (ev m) (he m) m (hev m)]
    have hcap := fixedFamily_pairing F (i 0) (I d).stack (I d).isDM proper π hc coeff (f d 0) hcl him
      X.stack X.isDM hS E.underlying hrank X.action
      (degreeStableMapStrictSliceAction Y T hT (n + 1) β) act hGX (I d).equivariant
      E.sourceDescent.descentIso (x d) (hx d) V χ hco (hv.trans hdim) hmov r hrr hr0 q hq
    refine (congrArg _ (hse.trans (congrArg _ hprod))).trans ?_
    exact fixedFamily_value F hw V (fun _ _ => rfl) A (fun _ _ => rfl) r hrr _ q hq hcap P u hu
  · intro c _ hne
    obtain ⟨proper,U,π,hc,he,hse⟩ := hs c
    let A := complexAlgebraicSpaceRealization.obj U
    let : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
    let : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
    have := hconn c
    obtain ⟨hne',hlift,hsep⟩ := fixedComponent_coarse_points (I c).isDM π hc Y.over (f c)
    let ev := fun m => cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver (I c).isDM π hc (f c m)).val).hom
    have h0 := hz c hne A hne' ev he hlift hsep
    let EA := borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)
    have hprod : (List.ofFn fun m => EA.symm
        (borelCohomologyRingPullback (R := ℂ) (ev m) (he m) (ins m))).prod =
        EA.symm (borelCohomologyRingPullback (R := ℂ) (ev 0) (he 0) 0) := by
      rw [map_zero (borelCohomologyRingPullback (R := ℂ) (ev 0) (he 0)), ← h0,
        map_list_prod EA.symm, List.map_ofFn]
      rfl
    refine (congrArg _ (hse.trans (congrArg _ hprod))).trans ?_
    refine (congrArg _ (bigJFixed_component_zero A (fun _ _ => rfl) (ev 0) (he 0) _ 0
      (map_zero _))).trans (map_zero _)
  · exact fun h => (h (Finset.mem_univ d)).elim

end HodgeAtoms
