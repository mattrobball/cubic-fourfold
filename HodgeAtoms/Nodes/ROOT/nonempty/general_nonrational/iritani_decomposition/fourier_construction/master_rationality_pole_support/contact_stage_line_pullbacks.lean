module

public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
public import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_lambda_chow_bridge
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_eval_comparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.pullback_trans
import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S0" => Spec (CommRingCat.of ℂ)
local notation "G1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S0)
local notation "Hβ(" X ")" =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

/-- Identify the target line at the identity and its étale pullback along evaluation. -/
def ContactLinePullback {M P : StackInGroupoids.{0}} (ev : StackInGroupoids.Hom M P)
    (hm : IsDeligneMumford M) (hp : IsDeligneMumford P)
    (N : SheafOfModules.{1} (structureSheaf M.toSchPseudofunctor))
    (D : StackFiniteLocallyFreeModule P) (x : P.toSchPseudofunctor.CoGrothendieck)
    (E : InvertibleSheaf x.base) : Prop :=
  Nonempty ((D.pullback x).obj ≅ E.obj) ∧
    Nonempty (N ≅ rationalSectionPullbackTarget ev hm hp (stackFiniteLocallyFree_toEtale D))

/-- The two comparison isomorphisms supplied by a line pullback. -/
theorem contactLinePullback_iff {M P : StackInGroupoids.{0}} (ev : StackInGroupoids.Hom M P)
    (hm : IsDeligneMumford M) (hp : IsDeligneMumford P)
    (N : SheafOfModules.{1} (structureSheaf M.toSchPseudofunctor))
    (D : StackFiniteLocallyFreeModule P) (x : P.toSchPseudofunctor.CoGrothendieck)
    (E : InvertibleSheaf x.base) :
    ContactLinePullback ev hm hp N D x E ↔
  Nonempty ((D.pullback x).obj ≅ E.obj) ∧
    Nonempty (N ≅ rationalSectionPullbackTarget ev hm hp (stackFiniteLocallyFree_toEtale D)) := Iff.rfl

/-- Pulling back a Cartesian finite locally free module on `schemeStack Y` along `schemeStackMap f`
and evaluating at `⟨X, 𝟙 X⟩` recovers the scheme pullback along `f` of the evaluation at
`⟨Y, 𝟙 Y⟩`. -/
theorem Stack.stackFiniteLocallyFree_pullback_schemeStackMap_id_iso
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : StackFiniteLocallyFreeModule (schemeStack Y))
    (L_Y : InvertibleSheaf Y)
    (eY : (M.pullback ⟨Y, ⟨⟨𝟙 Y⟩⟩⟩).obj ≅ L_Y.obj) :
    Nonempty (((stackFiniteLocallyFree_pullback (schemeStackMap f) M).pullback
        ⟨X, ⟨⟨𝟙 X⟩⟩⟩).obj ≅
      ((InvertibleSheaf.pullback f).obj L_Y).obj) := by
  rw [stackFiniteLocallyFree_pullback_pullback (schemeStackMap f) M ⟨X, ⟨⟨𝟙 X⟩⟩⟩]
  let x' : (schemeStack Y).toSchPseudofunctor.CoGrothendieck :=
    (Pseudofunctor.CoGrothendieck.map (schemeStackMap f)).obj ⟨X, ⟨⟨𝟙 X⟩⟩⟩
  let x : (schemeStack Y).toSchPseudofunctor.CoGrothendieck := ⟨Y, ⟨⟨𝟙 Y⟩⟩⟩
  have hfib : pt (yoneda.obj Y) x'.fiber =
      pt (yoneda.obj Y) (((schemeStack Y).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x.fiber) := by
    change 𝟙 X ≫ f = f ≫ 𝟙 Y
    simp
  let a : x' ⟶ x := ⟨f, homOfEq (yoneda.obj Y) hfib⟩
  obtain ⟨trans, -, -⟩ := stackFiniteLocallyFree_pullback_trans M
  let e1 : (M.pullback x').obj ≅ (Scheme.Modules.pullback f).obj (M.pullback x).obj :=
    (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso (trans a).symm ≪≫
      eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj f (M.pullback x))
  let e2 : (Scheme.Modules.pullback f).obj (M.pullback x).obj ≅
      (Scheme.Modules.pullback f).obj L_Y.obj :=
    (Scheme.Modules.pullback f).mapIso eY
  exact ⟨e1 ≪≫ e2⟩

/-- Parametric stage evaluation compatibility for any rank-1 equivariant line bundle `L_Z` on
`[X/G1]` whose pullback to the mixed target `a.mixed z` agrees via `yr` with `B_Y` on `Rep Y`:
at any marking `i`, pulling `L_Z` back along the quotient evaluation map and then to `a.mixed q`
matches `rationalSectionPullbackTarget ev` of `B_E := (schemeStackMap π_i)^* B_Y`, and the complex
first Chern class of `L_E := π_i^* L_Y` on `P = ∏_B Y` matches the pullback along the `i`-th
analytic Borel projection. -/
theorem stage_evaluation_line_pullback_compat
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S0)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [AlgebraicGeometry.Flat T.X.hom]
    [LocallyOfFinitePresentation T.X.hom]
    [MulAction ℂˣ (ComplexPoint X.over)]
    (ρ : G1 ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d) (s : ℕ)
    (B : Over S0) (Y : Over B.left)
    (eB : ComplexPoint B ≃ₜ borelApproximation PUnit s)
    (eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X.over) s)
    (hM : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget G1
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)))
    (hP : IsSeparatedDMFiniteType (Rep ((Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y)))))
    (br : StackOver.Hom (Rep a.pair.quotient) (Rep B))
    (yr : StackOver.Hom
      (a.mixed (stackActionQuotientForget G1
        (schemeActionEquivariantChowStack T X.over ρ).stack
        (schemeActionEquivariantChowStack T X.over ρ).action))
      (Rep ((Over.map B.hom).obj Y)))
    (ev : StackOver.Hom
      (a.mixed (stackActionQuotientForget G1
        (stableMapEquivariantChowStack X T hT n β ρ).stack
        (stableMapEquivariantChowStack X T hT n β ρ).action))
      (Rep ((Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y)))))
    (marks : IsStableMapMixedEvaluationProduct X T hT ρ n β a B Y hM hP br yr ev)
    (i : Fin n)
    (L_Z : StackFiniteLocallyFreeModule (stackActionQuotient G1
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action).X)
    (B_Y : StackFiniteLocallyFreeModule (Rep ((Over.map B.hom).obj Y)).X)
    (hBY : ∀ (x : (Rep ((Over.map B.hom).obj Y)).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B_Y.pullback x).rank t = 1)
    (L_Y : InvertibleSheaf ((Over.map B.hom).obj Y).left)
    (e_Y : (B_Y.pullback ⟨((Over.map B.hom).obj Y).left, ⟨⟨𝟙 _⟩⟩⟩).obj ≅ L_Y.obj)
    (hYZ : Nonempty ((stackFiniteLocallyFree_pullback
        (a.toQuotient (stackActionQuotientForget G1
          (schemeActionEquivariantChowStack T X.over ρ).stack
          (schemeActionEquivariantChowStack T X.over ρ).action)).left L_Z).carrier ≅
      (stackFiniteLocallyFree_pullback yr.left B_Y).carrier))
    (dP dY : ℕ)
    [SmoothOfRelativeDimension dP ((Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y))).hom]
    [SmoothOfRelativeDimension dY ((Over.map B.hom).obj Y).hom]
    [T2Space (ComplexPoint ((Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y))))]
    [SecondCountableTopology (ComplexPoint ((Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y))))]
    [T2Space (ComplexPoint ((Over.map B.hom).obj Y))]
    [SecondCountableTopology (ComplexPoint ((Over.map B.hom).obj Y))]
    (c_Y : Hβ(TopCat.of (borelApproximation (ComplexPoint X.over) s)) 2)
    (hcY : complexIntegralClass (TopCat.of (ComplexPoint ((Over.map B.hom).obj Y))) 2
        (algebraicLineBundleFirstChernClass ((Over.map B.hom).obj Y) dY L_Y) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom eY.toContinuousMap) 2).hom c_Y) :
    let Mstack := stableMapEquivariantChowStack X T hT n β ρ
    let Zstack := schemeActionEquivariantChowStack T X.over ρ
    let q := stackActionQuotientForget G1 Mstack.stack Mstack.action
    let P := (Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y))
    let πi : P ⟶ (Over.map B.hom).obj Y := (Over.map B.hom).map (Pi.π (fun _ : Fin n => Y) i)
    let B_E : StackFiniteLocallyFreeModule (Rep P).X :=
      stackFiniteLocallyFree_pullback (schemeStackMap πi.left) B_Y
    let L_E : InvertibleSheaf P.left := (InvertibleSheaf.pullback πi.left).obj L_Y
    let evQ := stackActionQuotientMap G1 Mstack.stack Zstack.stack Mstack.action Zstack.action
      (stableMapChowEvaluation X T hT n β ρ i)
    let N_E := stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback (a.toQuotient q).left
        (stackFiniteLocallyFree_pullback evQ.left L_Z))
    (∀ (x : (Rep P).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B_E.pullback x).rank t = 1) ∧
    ContactLinePullback ev.left hM.1 hP.1 N_E B_E ⟨P.left, ⟨⟨𝟙 P.left⟩⟩⟩ L_E ∧
        complexIntegralClass (TopCat.of (ComplexPoint P)) 2
        (algebraicLineBundleFirstChernClass P dP L_E) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        ((geometricBorelEvaluationProjections s n B Y eB eY).2 i) 2).hom c_Y := by
  intro Mstack Zstack q P πi B_E L_E evQ N_E
  refine ⟨stackFiniteLocallyFree_pullback_rank (schemeStackMap πi.left) B_Y 1 hBY,
    ⟨Stack.stackFiniteLocallyFree_pullback_schemeStackMap_id_iso πi.left B_Y L_Y e_Y, ?_⟩, ?_⟩
  · let z := stackActionQuotientForget G1 Zstack.stack Zstack.action
    let ε := stackActionMixedQuotientMapAlong G1 Mstack.stack Mstack.action a.classifying
      Zstack.stack Zstack.action (stableMapChowEvaluation X T hT n β ρ i)
    have hcart := stackActionMixedQuotientMapAlong_isTwoCartesian G1 Mstack.stack Mstack.action
      a.classifying Zstack.stack Zstack.action (stableMapChowEvaluation X T hT n β ρ i)
    obtain ⟨sq, hapex, hfst, hsnd⟩ := hcart
    have hcomm : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ε.left.vcomp (a.toQuotient z).left) ((a.toQuotient q).left.vcomp evQ.left)) := by
      cases sq with
      | mk _ _ _ apex fst snd comm _ =>
        dsimp only at hapex hfst hsnd
        subst hapex
        cases hfst
        cases hsnd
        exact ⟨comm⟩
    obtain ⟨σ₁⟩ := hcomm
    obtain ⟨e1⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso
      (a.toQuotient q).left evQ.left (ε.left.vcomp (a.toQuotient z).left) σ₁.symm L_Z
    let e2 := (stackFiniteLocallyFree_pullbackCompIso ε.left (a.toQuotient z).left L_Z).symm
    obtain ⟨eYZ⟩ := hYZ
    let e3 := stackFiniteLocallyFree_pullbackCarrierIso ε.left eYZ
    let e4 := stackFiniteLocallyFree_pullbackCompIso ε.left yr.left B_Y
    have hmarks_i : ev.left.vcomp (schemeStackMap πi.left) = ε.left.vcomp yr.left :=
      marks.2.2.2.2.2 i
    obtain ⟨e5⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso
      ev.left (schemeStackMap πi.left) (ε.left.vcomp yr.left)
      (eqToIso hmarks_i) B_Y
    let eCarr : (stackFiniteLocallyFree_pullback (a.toQuotient q).left
        (stackFiniteLocallyFree_pullback evQ.left L_Z)).carrier ≅
      (stackFiniteLocallyFree_pullback ev.left B_E).carrier :=
      e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5.symm
    let eEt : N_E ≅ stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ev.left B_E) :=
      stackFiniteLocallyFree_toEtaleIso_of_carrierIso eCarr
    obtain ⟨ePull⟩ := stackFiniteLocallyFree_toEtale_pullback_iso ev.left hP.1 hM.1 B_E
    exact ⟨eEt ≪≫ ePull.symm⟩
  · have hproj : (geometricBorelEvaluationProjections s n B Y eB eY).2 i =
        TopCat.ofHom (Point.continuousMap πi) ≫ TopCat.ofHom eY.toContinuousMap := by
      ext pt
      exact geometricBorelEvaluationProjections_snd_apply s n B Y eB eY i pt
    rw [hproj, TopCat.singularCohomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      ← hcY, complexIntegralClass_singularCohomologyMap,
      algebraicLineBundleFirstChernClass_pullback P ((Over.map B.hom).obj Y) dP dY πi L_Y]

/-- Stage character-line pullback compatibility for a rank-1 standard stable pair `a`:
pulling back `torusCharacterLine` from `[M/G1]` to `a.mixed q` matches
`rationalSectionPullbackTarget ev` of `B_lam := (schemeStackMap p_B)^* E_B` on `Rep P`, and the
complex first Chern class of `L_lam := p_B^* L_B` matches the pullback of `weightOneChernClass s`
along the analytic base projection composed with `finiteModelProjectiveProjection`. -/
theorem stage_character_line_pullback_compat
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S0)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [AlgebraicGeometry.Flat T.X.hom]
    [LocallyOfFinitePresentation T.X.hom]
    [MulAction ℂˣ (ComplexPoint X.over)]
    (ρ : G1 ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (s : ℕ) (v d : ℤ) (hc : d - v < (s + 1 : ℤ)) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    let Mstack := stableMapEquivariantChowStack X T hT n β ρ
    let Zstack := schemeActionEquivariantChowStack T X.over ρ
    let q := stackActionQuotientForget G1 Mstack.stack Mstack.action
    let z := stackActionQuotientForget G1 Zstack.stack Zstack.action
    let B := a.pair.quotient
    let U := a.pair.torsorObject.E
    letI := a.pair.action
    ∀ (Y : Over B.left)
      (eB : ComplexPoint B ≃ₜ borelApproximation PUnit s)
      (eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X.over) s)
      (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (cover : U ⊗ X.over ⟶ (Over.map B.hom).obj Y)
      (rep : Zstack.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over)),
      (∀ u : ComplexPoint U, ∀ j : Fin (s + 1),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ a.pair.openTorsor.eps).left.appTop (AffineSpace.coord S0 (labels.symm (⟨0⟩, ⟨j⟩))))) →
      BorelAssociatedBundleChart s U X.over B Y a.pair.torsorObject.π
        cover coordinates eB eY →
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (G1).X) (X := U))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over))
        a.pair.torsorObject.π Y cover →
      ∀ (hM : IsSeparatedDMFiniteType (a.mixed q))
        (hP : IsSeparatedDMFiniteType (Rep ((Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y)))))
        (br : StackOver.Hom (Rep B) (Rep B))
        (yr : StackOver.Hom (a.mixed z) (Rep ((Over.map B.hom).obj Y))),
        MixedAssociatedBundleQuotientChart a Zstack.stack Zstack.action X.over
          ((Over.map B.hom).obj Y) rep cover yr →
        ∀ (ev : StackOver.Hom (a.mixed q) (Rep ((Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y))))),
          IsStableMapMixedEvaluationProduct X T hT ρ n β a B Y hM hP br yr ev →
          ∀ (dP : ℕ)
      [SmoothOfRelativeDimension dP ((Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y))).hom]
      [SmoothOfRelativeDimension s B.hom]
      [T2Space (ComplexPoint ((Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y))))]
      [SecondCountableTopology (ComplexPoint ((Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y))))]
      [T2Space (ComplexPoint B)]
      [SecondCountableTopology (ComplexPoint B)],
      let split := (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm
      let χB := torusCharacterLine split (Finsupp.single ⟨0⟩ 1)
      let E_B := stackFiniteLocallyFree_pullback a.classifying.left χB
      let P := (Over.map B.hom).obj (∏ᶜ (fun _ : Fin n => Y))
      let pB : P ⟶ B := Over.homMk (∏ᶜ (fun _ : Fin n => Y)).hom rfl
      let B_lam : StackFiniteLocallyFreeModule (Rep P).X :=
        stackFiniteLocallyFree_pullback (schemeStackMap pB.left) E_B
      let χQ := stackFiniteLocallyFree_pullback q.left χB
      let N_lam := stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback (a.toQuotient q).left χQ)
      ∃ (L_lam : InvertibleSheaf P.left),
        (∀ (x : (Rep P).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (B_lam.pullback x).rank t = 1) ∧
        ContactLinePullback ev.left hM.1 hP.1 N_lam B_lam ⟨P.left, ⟨⟨𝟙 P.left⟩⟩⟩ L_lam ∧
        complexIntegralClass (TopCat.of (ComplexPoint P)) 2
            (algebraicLineBundleFirstChernClass P dP L_lam) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
            ((geometricBorelEvaluationProjections s n B Y eB eY).1 ≫
              TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} s)) 2).hom
            (weightOneChernClass s) := by
  intro a Mstack Zstack q z B U Y eB eY coordinates labels cover rep hcoord hBorel hAss
    hM hP br yr hChart ev marks dP instSmP instSmB instT2P instSCP instT2B instSCB
    split χB E_B P pB B_lam χQ N_lam
  have hχ_rank : ∀ (x : (quotientStackOver (G1).X (Over.mk (𝟙 S0))).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (χB.pullback x).rank t = 1 :=
    torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ 1)
  have hEB_rank : ∀ (x : (Rep B).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E_B.pullback x).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank a.classifying.left χB 1 hχ_rank
  have hBlam_rank : ∀ (x : (Rep P).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B_lam.pullback x).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank (schemeStackMap pB.left) E_B 1 hEB_rank
  let idB : (Rep B).X.toSchPseudofunctor.CoGrothendieck := ⟨B.left, ⟨⟨𝟙 B.left⟩⟩⟩
  let L_B : InvertibleSheaf B.left :=
    ⟨(E_B.pullback idB).obj,
      (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one (E_B.pullback idB)).mpr
        (hEB_rank idB)⟩
  let L_lam : InvertibleSheaf P.left := (InvertibleSheaf.pullback pB.left).obj L_B
  refine ⟨L_lam, hBlam_rank,
    ⟨Stack.stackFiniteLocallyFree_pullback_schemeStackMap_id_iso pB.left E_B L_B (Iso.refl _),
    ?_⟩, ?_⟩
  · have hbr_obj := mixedAssociatedBundleQuotientChart_br_eq_id X T ρ a Y cover rep br yr
      hAss hChart marks.1 marks.2.1 marks.2.2.1
    have hbr_id : br.left = Pseudofunctor.StrongTrans.id (Rep B).X.toSchPseudofunctor :=
      strongTrans_eq_of_pt (fun W x => hbr_obj W x)
    let bM := StackOver.twoFibreProductSnd q a.classifying
    have hev_base : ev.left.vcomp (schemeStackMap pB.left) = bM.left := by
      have h1 : ev.left.vcomp (schemeStackMap pB.left) = bM.left.vcomp br.left :=
        marks.2.2.2.2.1
      rw [h1, hbr_id]
      exact strongTrans_eq_of_pt (fun _ _ => rfl)
    obtain ⟨e1⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso
      (a.toQuotient q).left q.left (bM.left.vcomp a.classifying.left)
      (twoFibreProductComm q.left a.classifying.left) χB
    let e2 := (stackFiniteLocallyFree_pullbackCompIso bM.left a.classifying.left χB).symm
    obtain ⟨e3⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso
      ev.left (schemeStackMap pB.left) bM.left (eqToIso hev_base) E_B
    let eCarr : (stackFiniteLocallyFree_pullback (a.toQuotient q).left χQ).carrier ≅
        (stackFiniteLocallyFree_pullback ev.left B_lam).carrier :=
      e1 ≪≫ e2 ≪≫ e3.symm
    let eEt : N_lam ≅
        stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ev.left B_lam) :=
      stackFiniteLocallyFree_toEtaleIso_of_carrierIso eCarr
    obtain ⟨ePull⟩ := stackFiniteLocallyFree_toEtale_pullback_iso ev.left hP.1 hM.1 B_lam
    exact ⟨eEt ≪≫ ePull.symm⟩
  · have hBorel' := (borelAssociatedBundleChart_iff s U X.over B Y a.pair.torsorObject.π
      cover coordinates eB eY).mp hBorel
    have hB_chern := standardPair_characterLine_firstChern_eq_weightOne s v d hc eB coordinates
      labels hcoord (fun u => (hBorel'.2 u).1) L_B ⟨Iso.refl _⟩
    have hbase : (geometricBorelEvaluationProjections s n B Y eB eY).1 =
        TopCat.ofHom (Point.continuousMap pB) ≫ TopCat.ofHom eB.toContinuousMap := by
      ext pt
      exact geometricBorelEvaluationProjections_fst_apply s n B Y eB eY pt
    rw [hbase, Category.assoc, TopCat.singularCohomologyMap_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply, ← hB_chern, complexIntegralClass_singularCohomologyMap,
      algebraicLineBundleFirstChernClass_pullback P B dP s pB L_B]

end HodgeAtoms
