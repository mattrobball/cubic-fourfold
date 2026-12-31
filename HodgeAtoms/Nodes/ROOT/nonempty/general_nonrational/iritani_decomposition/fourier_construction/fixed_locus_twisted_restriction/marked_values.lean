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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transferred_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mapped_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_maps
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_point
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections.api
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.coarse_lift.api
import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage.obj.api
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.change_group_total
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.action_at_point.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.trivial_cells
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.atlas
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_eval_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_values_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_values_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_values_translate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_values_coarse
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
def bigJFixed_marked_points
    (ρ : T ⟶ T) (X₀ : AffineEquivariantDMStack ℂ 1)
    (F : FppfSliceStack S) (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) desc)
    (X : AffineEquivariantDMStack ℂ 1) (inc : (trivialEquivariantDMStack F hF 1).action.action ⟶ X.action.action)
    (_hi : IsProperMorphismDMStacks hF X.isDM
      (coherentActionUnderlyingMap T F (trivialEquivariantDMStack F hF 1).action X.stack X.action inc))
    (k0 s : ℕ) (hc : X₀.toStackOver.chowDimension - (k0 : ℤ) < ((s+1 : ℕ) : ℤ))
    {U : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (StackOver.ofSlice F.val F.property.1 F.property.2) (StackOver.ofAlgSpace U))
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    {n : ℕ} (D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
      (borelApproximation Y s) (borelApproximation PUnit.{1} s))
    (ev : Fin n → C(complexAlgebraicSpaceRealization.obj U,Y)) : Prop :=
    let FF := trivialEquivariantDMStack F hF 1
    let a₀ := mkStandardStablePair (k := ℂ) (r := 1) (k0 : ℤ) X₀.toStackOver.chowDimension (s+1) hc
    ∀ heq : a₀.mixed (qMap X₀) = D.M PUnit.unit,
    let W := a₀.mixed (qMap X₀)
    ∀ (a : EdidinGrahamStablePair (K := ℂ) 1 (k0 : ℤ) X.toStackOver.chowDimension)
      (hs : (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension - (k0 : ℤ) < (a.codim : ℤ))
      (_hr : 1 ≤ a.pair.dimension),
    let aF : EdidinGrahamStablePair (K := ℂ) 1 (k0 : ℤ) (StackOver.ofSlice F.val F.property.1 F.property.2).chowDimension :=
      ⟨a.codim, hs, a.pair, a.classifying, a.classifies⟩
    let M := a.mixed (stackActionQuotientForget T X.stack X.action)
    let f := stackActionMixedQuotientMapAlong T F (trivialEquivariantDMStack F hF 1).action a.classifying X.stack X.action inc
    ∀ q : StackOver.Hom M W,
      (∃ (c : X₀.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
          (stackActionQuotientSliceStack T X₀.stack X₀.action).val).action)
        (D : StackOver.Hom (stackActionQuotient T X.stack X.action)
          (stackActionQuotient T X₀.stack X₀.action)),
        IsTorsorQuotientCoconeEvaluationId T X₀.stack
          (stackActionQuotientSliceStack T X₀.stack X₀.action) X₀.action c (𝟙 _) ∧
        HEq (stackActionQuotientChangeGroupMap T ρ X₀.stack X₀.action c) D ∧
        Nonempty ((q.left ≫ (a₀.toQuotient (qMap X₀)).left :
          M.X.toSchPseudofunctor ⟶ (stackActionQuotient T X₀.stack X₀.action).X.toSchPseudofunctor) ≅
          (a.toQuotient (qMap X)).left ≫ D.left)) →
    let MF := aF.mixed (qMap FF)
    let ρF := trivialActionMixedProjection 1 F hdesc aF
    let fP : StackOver.Hom MF Rep(D.P) :=
      ((f ≫ q) ≫ eqToHom (congrArg StackOver.toOver heq)) ≫ D.ev PUnit.unit
    ∀ (Z : Over S) (u : StackOver.Hom Rep(Z) MF) (c : Z ⟶ D.P)
      (a : (Over.post AlgSpace.ofScheme).obj Z ⟶ U),
      schemeStackMap c.left = u.left.vcomp fP.left →
      HodgeAtoms.Stack.ofPresheafHom a.left.hom = (u.left.vcomp ρF.left).vcomp π.left →
      ∀ i (w : ComplexPoint Z), ∃ v : {v : Fin (s+1) → ℂ // v ≠ 0},
        D.pr i (Point.map c w) = Quotient.mk _ (v, ev i ((complexAlgebraicSpaceSchemeMap Z a).hom w)) ∧
        D.p (Point.map c w) = Quotient.mk _ (v, PUnit.unit)

open Opposite
theorem bigJFixed_marked_values (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y.over] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (hd : d ≠ 0 ∨ 3 ≤ n)
    (j : representedStableMapNumericalFiber Y d) [orig : ModObj (T).X Y.over] :
    letI : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
    orig = liftedTorusModObj Y.over →
    let β := j.val.2
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let good := fun (s : ℕ) (stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)) =>
      IsGeometricStableMapBorelStage Y n β s stage
    ∀ b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b},
    let hres := bigJFixed_restrict_action Y b.val n β
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
        let C := ConnectedComponents (StackPoints R.stackOver.X)
    ∀ (incl : ∀ c : C, FixedComponentLocalizationInclusion X R.toOriginalOver c) (c : C),
      let I := incl c
      let F := trivialEquivariantDMStack I.stack I.isDM 1
      let G := F.toStackOver
       ∀ (proper : dmFiniteTypeProperStacks.IsProperStack G)
          (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
          (hcoarse : coarseModuliSpaceDMStack G I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left),
        let A : TopCat.{0} := complexAlgebraicSpaceRealization.obj U
        letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
        letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
        let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
        let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
        let ev := fun i : Fin n =>
          let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
            R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i)
          let f := (coarseModuliFactorOver I.isDM π hcoarse
            (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark)).val
          cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
        ∀ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
        ∀ (i : LocalizedTrivialActionBettiIndex 1 I.stack) (s : ℕ)
          (hc : X₀.toStackOver.chowDimension - (i.2.1 : ℤ) < ((s+1 : ℕ) : ℤ)),
            ∀ D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
          (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s),
        good s D → bigJFixed_marked_points b.val X₀ I.stack I.isDM i.1.2 X I.equivariant I.proper
          i.2.1 s hc π D ev := by
  classical
  intro hOrigEq β hT X₀ good b hres X R C incl c I F G proper U π hcoarse A p cmp ev he i s hc D hgood
  let _ : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X)
      (ComplexPoint Y.over) := CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  have hgood' : IsGeometricStableMapBorelStage Y n β s D := hgood
  obtain ⟨actS, -, mmorph, Eob, r₁, r₀, Aob, Hcone, -, -, -, -, -, hB, H', -, hassoc⟩ :=
    @IsGeometricStableMapBorelStage.unfold Y orig _ n β s D hgood'
  obtain ⟨hori, Yb, eB, eY, coordinates, labels, cover, rep, yr, hcoord, hchart, hAlg, hMix,
    hInt, hNoeth, hProj, hFT, hP, br, evS, marks, lines, inv, hstage⟩ :=
    @IsStableMapAssociatedBorelStage.unfold Y T hT orig _ _ _ _ (𝟙 T) n β _ _ _ s D _ _ _ _ _ _ _ _ hassoc
  let astd : EdidinGrahamStablePair (K := ℂ) 1 (X₀.toStackOver.chowDimension + 1)
      X₀.toStackOver.chowDimension :=
    mkStandardStablePair (k := ℂ) (r := 1) (X₀.toStackOver.chowDimension + 1)
      X₀.toStackOver.chowDimension (s + 1) (by omega)
  let q₀ := stackActionQuotientForget T X₀.stack X₀.action
  let Bbase := astd.pair.quotient
  have hchart' := (borelAssociatedBundleChart_iff s astd.pair.torsorObject.E Y.over Bbase Yb
    astd.pair.torsorObject.π cover coordinates eB eY).mp hchart
  have heB : ∀ u : ComplexPoint astd.pair.torsorObject.E,
      eB (Point.map astd.pair.torsorObject.π u) =
        TauCeti.BalancedProduct.mk ℂˣ (coordinates u) PUnit.unit :=
    fun u => (hchart'.2 u).1
  have hMΔ : IsSeparatedDMFiniteType (astd.mixed q₀) :=
    (X₀.comparisons (X₀.toStackOver.chowDimension + 1)).mixedDM astd
  have hbr_id : br.left = 𝟙 (schemeStack Bbase.left).toSchPseudofunctor := by
    apply strongTrans_eq_of_pt
    intro V b
    rcases b with ⟨⟨b'⟩⟩
    have hb := mixedAssociatedBundleQuotientChart_br_eq_id Y T (𝟙 T) astd Yb cover rep br yr
      hAlg hMix marks.1 marks.2.1 marks.2.2.1 V ⟨⟨b'⟩⟩
    congr 1
    apply ULift.ext
    apply Discrete.ext
    exact hb
  have hev_base : evS.left.vcomp (schemeStackMap (∏ᶜ (fun _ : Fin n => Yb)).hom) =
      (StackOver.twoFibreProductSnd q₀ astd.classifying).left := by
    rw [marks.2.2.2.2.1, hbr_id]
    apply strongTrans_eq_of_pt
    intro V x
    rfl
  unfold bigJFixed_marked_points
  intro FF a₀ heq W a hs _hr aF M f q hcellD MF ρF fP Z u c aZ hcell ha iidx w
  let mF := ((u.left.app ⟨op S⟩).toFunctor.obj ⟨⟨w.left⟩⟩)
  have hmF : MF.str mF = 𝟙 S := by
    have h := StackOver.Hom.str_app u S ⟨⟨w.left⟩⟩
    refine h.trans ?_
    change w.left ≫ Z.hom = 𝟙 S
    exact w.w
  let gW₁ : StackOver.Hom MF (D.M PUnit.unit) :=
    (f ≫ q) ≫ eqToHom (congrArg StackOver.toOver heq)
  let ptD := ((gW₁.left.app ⟨op S⟩).toFunctor.obj mF)
  have hptD : (D.M PUnit.unit).str ptD = 𝟙 S := (StackOver.Hom.str_app gW₁ S mF).trans hmF
  obtain ⟨m'eq, hm'eq, hPeq, hMeq, hpr_t, hp_t, hev_t, hm'eq_cast⟩ :=
    @stableMapFiniteBorelStage_point_transport PUnit.{1} Y T hT orig _ _ _ (𝟙 T) n β _ _ astd _ _ _ s
      D.hausdorff D.compact D.charts D.orientation Bbase Yb eB eY hInt hNoeth hProj hFT
      hP hMΔ _ hB _ _ r₁ r₀ _ br yr evS marks lines inv D hstage PUnit.unit ptD hptD
  let m' := m'eq
  have hm' : (astd.mixed q₀).str m' = 𝟙 S := hm'eq
  have hx'0 : (Point.map c w).left =
      (((D.ev PUnit.unit).left.app ⟨op S⟩).toFunctor.obj ptD).down.as := by
    have h := congrArg (fun t => ((t.app ⟨op S⟩).toFunctor.obj ⟨⟨w.left⟩⟩).down.as) hcell
    simp only [schemeStackMap_point_down_as] at h
    exact h
  have hx' : (Point.map (eqToHom hPeq) (Point.map c w)).left =
      (((evS.left.app ⟨op S⟩).toFunctor.obj m').down.as) := by
    show (Point.map c w).left ≫ (eqToHom hPeq).left = _
    rw [hx'0]
    exact hev_t
  have hCuniv : ∀ qq : borelApproximation PUnit.{1} s, ∃ v ∈ Set.univ,
      qq = TauCeti.BalancedProduct.mk ℂˣ v PUnit.unit := by
    intro qq
    obtain ⟨⟨v, uu⟩, hv⟩ := Quotient.exists_rep qq
    exact ⟨v, trivial, by rw [← hv]⟩
  obtain ⟨u0, hu0C, hu0left, t₀, hproji, hprojij⟩ :=
    @bigJFixed_stage_mark Y orig _ _ n β s _ _ astd iidx iidx Yb eB eY coordinates cover rep yr
      hchart hMix hMΔ hP br evS marks m' hm' (Point.map (eqToHom hPeq) (Point.map c w)) hx'
      Set.univ hCuniv
  let PX := stackActionQuotientSlicePresentation T X₀.stack X₀.action
  let cX := Pseudofunctor.CoGrothendieck.map (Over.Hom.left (astd.toQuotient q₀))
  let WG := cX ⋙ sliceExtensionTotalComparison PX.1 ⋙ PX.2.val.functor
  let wX := WG.obj ⟨S, m'⟩
  let ξ := coherentEquivariantMap_at T X₀.action ((torsorTotalSpace T).obj wX.base)
    (Over.mk (𝟙 S)) t₀ wX.fiber
  have hmark : (show ComplexPoint Y.over from markedMapMark n iidx ξ.obj) =
      ev iidx ((complexAlgebraicSpaceSchemeMap Z aZ).hom w) := by
    let := (torusReparametrizations_isFiltered hT).1
    let := degreeStableMapProperty_isClosed Y n β
    let aPt : A := (complexAlgebraicSpaceSchemeMap Z aZ).hom w
    obtain ⟨x,hx⟩ := markedValuesMk I.stack.val ((ρF.left.app ⟨op S⟩).toFunctor.obj mF)
      ((StackOver.Hom.str_app ρF S mF).trans hmF)
    let y : X.stack.val.obj ⟨op (Over.mk (𝟙 S))⟩ :=
      (I.equivariant.app ⟨(yonedaGrp.obj T).singleObjSection.toFunctor.obj
        (op (Over.mk (𝟙 S)))⟩).toFunctor.obj x
    have hevA : (show ComplexPoint Y.over from markedMapMark n iidx y.obj) = ev iidx aPt :=
      @markedValuesCoarse Y hT (CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over)
        n β iidx R.stackOver R.toOriginalOver _ I U π hcoarse MF ρF Z u aZ ha w x hx y HEq.rfl
    have hfix : ∀ g : Over.mk (𝟙 S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X,
        g • ev iidx aPt = ev iidx aPt := by
      intro g
      have hh := (he iidx (ClosedPointAction.pointsEquiv g) aPt).symm
      change (ClosedPointAction.pointsEquiv.symm (ClosedPointAction.pointsEquiv g)) •
        ev iidx aPt = ev iidx aPt at hh
      rw [MulEquiv.symm_apply_apply] at hh
      exact hh
    have hR : X.action = X₀.action.restrictGroup (yonedaGrp.map b.val) := by
      have hact : ∀ (W₁ W₂ : AffineEquivariantDMStack ℂ 1), W₁ = W₂ → HEq W₁.action W₂.action := by
        intro W₁ W₂ h
        subst h
        exact HEq.rfl
      have hEq : (X₀.restrictGroup b.val).action = X.action := eq_of_heq (hact _ _ hres)
      exact hEq.symm
    have hz : m' = (q.left.app ⟨op S⟩).toFunctor.obj
        ((f.left.app ⟨op S⟩).toFunctor.obj mF) :=
      hm'eq_cast.trans (markedValuesCast W (D.M PUnit.unit) heq hMeq
        ((q.left.app ⟨op S⟩).toFunctor.obj ((f.left.app ⟨op S⟩).toFunctor.obj mF)))
    have hL := markedValuesLiftTrivial I.stack i.1.1 i.1.2 aF mF x hx hmF
    have hM := markedValuesMixedImage T I.stack X₀.stack FF.action X.action X₀.action
      I.equivariant b.val hR (F := MF) (M := M) (W := W) f q (aF.toQuotient (qMap FF))
      (a.toQuotient (qMap X)) (a₀.toQuotient q₀)
      (stackActionMixedQuotientMapAlong_isTwoCartesian T I.stack FF.action
        a.classifying X.stack X.action I.equivariant)
      hcellD mF m' hz x x HEq.rfl y HEq.rfl hL
    exact @markedValuesTranslate Y hT orig n β iidx
      (((astd.toQuotient q₀).left.app ⟨op S⟩).toFunctor.obj m')
      ((StackOver.Hom.str_app (astd.toQuotient q₀) S m').trans hm') y hM t₀
      (ev iidx aPt) hevA (@markedValuesFixed Y.over _ orig hOrigEq _ hfix)
  have hproji' : (geometricBorelEvaluationProjections s n Bbase Yb eB eY).2 iidx
        (Point.map (eqToHom hPeq) (Point.map c w)) =
      TauCeti.BalancedProduct.mk ℂˣ (coordinates u0)
        (show ComplexPoint Y.over from markedMapMark n iidx ξ.obj) := hproji
  refine ⟨⟨(coordinates u0).val, (coordinates u0).property⟩, ?_, ?_⟩
  · rw [hpr_t, hproji', hmark]
    rfl
  · rw [hp_t, geometricBorelEvaluationProjections_fst_apply]
    have hpt : Point.map (Over.homMk (∏ᶜ (fun _ : Fin n => Yb)).hom rfl :
          (Over.map Bbase.hom).obj (∏ᶜ (fun _ : Fin n => Yb)) ⟶ Bbase)
          (Point.map (eqToHom hPeq) (Point.map c w)) =
        Point.map astd.pair.torsorObject.π u0 := by
      apply Over.OverMorphism.ext
      show (Point.map (eqToHom hPeq) (Point.map c w)).left ≫
          (∏ᶜ (fun _ : Fin n => Yb)).hom =
        u0.left ≫ astd.pair.torsorObject.π.left
      rw [hx', hu0left]
      have h := congrArg (fun t => ((t.app ⟨op S⟩).toFunctor.obj m').down.as) hev_base
      exact h
    rw [hpt, heB u0]
    rfl

end HodgeAtoms
