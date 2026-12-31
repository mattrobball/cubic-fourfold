module
public import HodgeAtoms.Nodes.def.stack_layer.of_alg_space.api

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_bf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Classes.classes.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_differential

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.lift_pair.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_differential_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.smooth_vanish
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.conormal_transport.normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.finite_simultaneous_subproduct_refinement.etale_fibre_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_lift_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_intrinsic_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_second_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_boundary_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.transported_boundary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.overlap_splittings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pulled_trace_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_coevaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.class_coevaluation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tensor_lift_match
public noncomputable section
namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g



attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
  Sheaf.modulePullbackDirectImageAdjunction ringedToposTotalLeftPullback
  dmDerivedPullbackCompIso dmEtaleDerivedTwoMorphism
set_option cleanup.letToHave false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)


attribute [local instance_reducible] StackOver.toOver StackOver.ofAlgSpace schemeStack AlgSpace.ofScheme schemeStackMap in
theorem traceKernel_test_formula_obstruction
    {S Y : Scheme.{0}} (z : Y ⟶ S) [Smooth z] (moduli : StackOver S)
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack S)) :
    let M := moduli.X
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
    let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
    let y := schemeStackMap z
    ∀ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
      (_hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
      (b : StackInGroupoids.Hom B (schemeStack S))
      (F : StackInGroupoids.Hom U (schemeStack Y))
      (eF : Cell(U, schemeStack S; F.vcomp y, ρ.vcomp h))
      (hρ : IsRepresentableWith (fun _ _ _ => True) ρ),
      Nonempty (Cell(C, schemeStack S; q.vcomp b, h)) →
      let Ω := (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism y (SDM S) (SDM Y)).structureMap).1
      let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y)))
    ∀ (a' : SmoothAtlas C.toSchPseudofunctor)
      (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor),
        let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a'
        let d := (smoothTargetRelativeDifferential z (SDM Y) (SDM S)
          aS hU hC ρ hρ a' h F eF).val
    ∀ (hΩ : SheafOfModules.isFiniteLocallyFree
                (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Ω)
              (hTY : SheafOfModules.isFiniteLocallyFree
                (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) TY),
    let pairY := (traceKernel_single_pairing (X := schemeStack Y) Ω hΩ hTY).choose
    ∀ (t : SquareZeroLiftingTest p b)
      (model : StableMapCurveModel z p q F t.T t.g)
      (w : StableMapLiftWitness z p q b F hM hU TY t model),
    let P := twoFibreProductStack π t.g.left
    let πP : StackInGroupoids.Hom P (schemeStack t.T.left) :=
       TauCeti.Stack.twoFiberProduct.snd.{1, 0} π t.g.left
    let fP : StackInGroupoids.Hom P (schemeStack Y) :=
       (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π t.g.left).vcomp F
    let hP := dmStackFibreProduct_isDeligneMumford π t.g.left hU hM (SDM t.T.left)
    let J := comparisonIdeal t.i
    let hf := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm)
    letI : HasExt.{1} (Sheaf (Et model.X) AddCommGrpCat.{1}) :=
       hasExt_of_enoughInjectives _
    let FModule := fixedSourceChartCoefficientModule t.i t.b' z model.X model.π model.f hf
    let _FJ := (SheafOfModules.toSheaf (O model.X)).obj FModule
    let coeff := (SheafOfModules.toSheaf (O model.X)).mapIso w.coeffModule
    isEvaluationCoefficientIso z t.i t.b' hP fP πP model.X model.π model.f hf
                model.r model.ef model.eπ w.coeffModule →
    ∀ (Bpres : RelativeDmCotangentPresentation (schemeStackMap t.i))
      (x : dmCohomGroup (SDM Y) (SDM t.T.left) hP fP πP TY J 1),
    (
    let hX := algebraicSpace_isDeligneMumford model.X
    let hX' := algebraicSpace_isDeligneMumford w.X'
    let jS := algebraicSpaceStackMap w.j
    let j := inducedEtaleRingedToposMorphism jS hX' hX
    let ax := hX'.isAlgebraicStack.nonempty_smoothAtlas.some
    let DX := RelativeDmCotangentPresentation.ofSmoothAtlas (f := jS) hX hX'.isAlgebraicStack ax
    let rP : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π t.g.left
    let Q := twoFibreProductStack q t.h'
    let q₁ : StackInGroupoids.Hom Q C := TauCeti.Stack.twoFiberProduct.fst q t.h'
    let k := model.r.vcomp rP
    let c₁ := w.r'.vcomp q₁
    let ε₁ : Cell(ofAlgSpace model.X, C; k.vcomp ρ, jS.vcomp c₁) :=
      Pseudofunctor.StrongTrans.associator model.r rP ρ ≪≫ w.eC.symm ≪≫
        Pseudofunctor.StrongTrans.associator jS w.r' q₁
    let q₂ : StackInGroupoids.Hom Q (schemeStack t.T') := TauCeti.Stack.twoFiberProduct.snd q t.h'
    let sqIso : Cell(ofAlgSpace model.X, schemeStack t.T';
        (algebraicSpaceStackMap model.π).vcomp (schemeStackMap t.i), jS.vcomp (algebraicSpaceStackMap w.π')) :=
      algebraicSpaceStackMapCompIso model.π (AlgSpace.ofScheme.map t.i) ≪≫
        eqToIso (congrArg algebraicSpaceStackMap w.sq.w.symm) ≪≫
        (algebraicSpaceStackMapCompIso w.j w.π').symm
    let δ₁ : Cell(ofAlgSpace model.X, schemeStack t.T';
        (model.r.vcomp πP).vcomp (schemeStackMap t.i), jS.vcomp (w.r'.vcomp q₂)) :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) model.eπ (schemeStackMap t.i) ≪≫
        sqIso ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) jS w.eπ'.symm
    let μ := (traceKernel_curve_coefficient t.i t.hi w.j model.π w.π' w.sq w.flat
      (model.r.vcomp πP) (w.r'.vcomp q₂) model.eπ w.eπ' δ₁ Bpres DX).choose
    let hT := schemeStack_isDeligneMumford t.T.left
    let J' := cotangentKernelInQuotientRing.{1} j.structureMap
    let hjq := squareZeroEtaleQuotient_fullSpace t.i t.hi w.j model.π w.π' w.sq
      (traceKernel_space_flat w.π' w.flat)
    let trunc := cotangentSquareZeroQuotientTruncation.{1} j.structureMap hjq.1 hjq.2.1
    let dX := (RelativeDmCotangentDescent hU hX hC hX'.isAlgebraicStack ρ jS k c₁ ε₁ I' DX).val
    let δX := (dmCotangentPresentationIso hX hX' jS DX).inv ≫ conormalTruncationMap trunc
    let D₀ := (DerivedCategory.singleFunctor (Modules (schemeStack Y)) 0).obj Ω
    let K₀ := dmStackDerivedPullback k hU hX
    let p₀ := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F (SDM Y) hU) 0 Ω
    let κ := Bicategory.associator (B := SchPseudofunctor.{0}) model.r rP F
    let F₂ := model.r.vcomp fP
    let G := dmStackDerivedPullback F₂ (SDM Y) hX
    let H := dmStackDerivedPullback model.r hP hX
    let φ := inducedEtaleRingedToposMorphism model.r hP hX
    let R := modulePullback (Ret[P]) (Ret[ofAlgSpace model.X]) φ
    letI hlax := moduleDirectImageLaxMonoidal (Ret[P]) (Ret[ofAlgSpace model.X]) φ
    letI hmono := modulePullbackMonoidal (Ret[P]) (Ret[ofAlgSpace model.X]) φ
    letI : H.Braided := pullback_symmetric_monoidal _ _ φ
    letI gbr : G.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism F₂ (SDM Y) hX)
    let V := (DerivedCategory.singleFunctor (Modules (schemeStack Y)) 0).obj TY
    letI := pairY
    letI := @Functor.mapExactPairing (Der (schemeStack Y)) _ _ (Der (ofAlgSpace model.X)) _ _ G gbr.toMonoidal V D₀ pairY
    let W := dmModulePullbackObj (SDM Y) hP fP TY
    let N := dmModulePullbackObj hT hP πP J
    let W' := dmModulePullbackObj (SDM Y) hX F₂ TY
    let a₁ := (etaleModuleCompIso fP model.r (SDM Y) hP hX).inv.app TY
    let l := (etaleModuleCompIso πP model.r hT hP hX).inv.app J ≫ μ
    let p' := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F₂ (SDM Y) hX) 0 TY
    let S₁ := DerivedCategory.singleFunctor (Modules (ofAlgSpace model.X)) (-1)
    ∃ (hW : _root_.Flat.{1} (Ret[ofAlgSpace model.X]) W') (m : G.obj D₀ ⟶ S₁.obj J'),
      (dmEtaleDerivedTwoMorphism (SDM Y) hX κ).hom.app D₀ ≫ m =
        (dmDerivedPullbackCompIso F k (SDM Y) hU hX).hom.app D₀ ≫ K₀.map p₀ ≫ K₀.map d ≫ dX ≫ δX ∧
      Functor.LaxMonoidal.ε H ≫ H.map x ≫ ringedToposSinglePullbackComparison φ (-1) (W ⊗ N) ≫
        S₁.map (Functor.OplaxMonoidal.δ R W N ≫ (a₁ ⊗ₘ l)) =
      η_ (G.obj V) (G.obj D₀) ≫ (p' ⊗ₘ m) ≫
        (flatSingleTensorComparison (Ret[ofAlgSpace model.X]) W' hW (-1)).choose_spec.choose.hom.app J') →
      dmCohomClassInFixedSource (SDM Y) (SDM t.T.left) hP fP πP model.X model.r TY J coeff 1 x =
        fixedSourceObstructionClass t.i t.hi t.b' z w.j model.π w.π' w.sq w.flat model.f hf := by
  intro M U π ρ y hM hU hB hC b F eF hρ hq Ω TY a' aS I' d hΩ hTY pairY
    t model w P πP fP hP J hf FModule FJ coeff heval Bpres x hform
  let hX := algebraicSpace_isDeligneMumford model.X
  let hX' := algebraicSpace_isDeligneMumford w.X'
  let jS := algebraicSpaceStackMap w.j
  have hjS : IsRepresentableWith (fun _ _ _ => True) jS := by
    refine ⟨(ofAlgSpace model.X).isGroupoid, (ofAlgSpace w.X').isGroupoid, ?_⟩
    intro V t₁
    obtain ⟨R, _, _⟩ := exists_spaceRep_toBase_eq (X := model.X) (Y := w.X')
      (m := ofPresheafHom w.j.hom) (t := t₁)
      (isAlgebraicSpace_pullback w.j.hom (homOfStrongTrans t₁) model.X.property
        (AlgSpace.ofScheme.obj V).property w.X'.property)
      (IsPullback.of_hasPullback _ _)
    exact ⟨R, trivial⟩
  let ax := hX'.isAlgebraicStack.nonempty_smoothAtlas.some
  let DX := RelativeDmCotangentPresentation.ofSmoothAtlas (f := jS) hX hX'.isAlgebraicStack ax
  let rP : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π t.g.left
  let Q := twoFibreProductStack q t.h'
  let q₁ : StackInGroupoids.Hom Q C := TauCeti.Stack.twoFiberProduct.fst q t.h'
  let k := model.r.vcomp rP
  let c₁ := w.r'.vcomp q₁
  let ε₁ : Cell(ofAlgSpace model.X, C; k.vcomp ρ, jS.vcomp c₁) :=
    Pseudofunctor.StrongTrans.associator model.r rP ρ ≪≫ w.eC.symm ≪≫
      Pseudofunctor.StrongTrans.associator jS w.r' q₁
  let F₁ := k.vcomp F
  let j := inducedEtaleRingedToposMorphism jS hX' hX
  have hjq := squareZeroEtaleQuotient_fullSpace t.i t.hi w.j model.π w.π' w.sq
    (traceKernel_space_flat w.π' w.flat)
  have hv := traceKernel_curve_extension z (SDM Y) (SDM S) aS hU hC ρ hρ a' h F eF
    hX hX' jS hjS ax c₁ k ε₁ hΩ hjq.1 hjq.2.1
  refine hv.elim fun E aE => aE.elim fun iE aE => aE.elim fun qE aE =>
    aE.elim fun hzero aE => aE.elim fun hD aE => ?_
  have hlift := aE.1
  let q₂ : StackInGroupoids.Hom Q (schemeStack t.T') := TauCeti.Stack.twoFiberProduct.snd q t.h'
  let sqIso : Cell(ofAlgSpace model.X, schemeStack t.T';
      (algebraicSpaceStackMap model.π).vcomp (schemeStackMap t.i), jS.vcomp (algebraicSpaceStackMap w.π')) :=
    algebraicSpaceStackMapCompIso model.π (AlgSpace.ofScheme.map t.i) ≪≫
      eqToIso (congrArg algebraicSpaceStackMap w.sq.w.symm) ≪≫
      (algebraicSpaceStackMapCompIso w.j w.π').symm
  let δ₁ : Cell(ofAlgSpace model.X, schemeStack t.T';
      (model.r.vcomp πP).vcomp (schemeStackMap t.i), jS.vcomp (w.r'.vcomp q₂)) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) model.eπ (schemeStackMap t.i) ≪≫
      sqIso ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) jS w.eπ'.symm
  let hμ := traceKernel_curve_coefficient t.i t.hi w.j model.π w.π' w.sq w.flat
    (model.r.vcomp πP) (w.r'.vcomp q₂) model.eπ w.eπ' δ₁ Bpres DX
  let μ := hμ.choose
  let J' := cotangentKernelInQuotientRing.{1} j.structureMap
  let hT := schemeStack_isDeligneMumford t.T.left
  let κ := Bicategory.associator (B := SchPseudofunctor.{0}) model.r rP F
  let l₀ := (etaleModuleCompIso πP model.r hT hP hX).inv.app J ≫ μ
  refine hform.elim fun hW hm => hm.elim fun m hmatch => ?_
  have hneg := hmatch.1.trans hlift
  let r := inducedEtaleRingedToposMorphism (X := P) model.r hP hX
  let R := modulePullback (Ret[P]) (Ret[ofAlgSpace model.X]) r
  letI hlax := moduleDirectImageLaxMonoidal (Ret[P]) (Ret[ofAlgSpace model.X]) r
  letI hmono := modulePullbackMonoidal (Ret[P]) (Ret[ofAlgSpace model.X]) r
  let a₁ := (etaleModuleCompIso fP model.r (SDM Y) hP hX).inv.app TY
  let W₀ := dmModulePullbackObj (X := schemeStack Y) (SDM Y) hP fP TY
  let N₀ := dmModulePullbackObj hT hP πP J
  let c₀ := Functor.OplaxMonoidal.δ R W₀ N₀ ≫ (a₁ ⊗ₘ l₀)
  letI : IsIso μ := hμ.choose_spec.2.1
  letI : IsIso l₀ := by unfold l₀; infer_instance
  letI : IsIso a₁ := by unfold a₁; infer_instance
  letI hc₀ : IsIso c₀ := by unfold c₀; infer_instance
  refine traceKernel_signed_lift_match t.i t.hi t.b' z w.j model.π w.π' w.sq w.flat model.f hf
    (Z := schemeStack Y) (T₀ := schemeStack t.T.left) (P := P)
    (SDM Y) hT hP fP πP model.r Ω J hΩ hTY x coeff (f₁ := F₁) κ iE qE hzero hD hW m
    (asIso c₀) ?_ ?_ ?_
  · dsimp only [Ω, y, DifferentialStackModules, κ, F₁, k, rP, P, π, ρ, jS, j, hX, hX', fP, ofAlgSpace, AlgSpace.ofScheme,
      AlgSpace.toPresheaf, ObjectProperty.lift, ObjectProperty.ι, inducedFunctor,
      schemeStack, twoFibreProductStack, dmModulePullbackObj] at hneg ⊢
    exact hneg
  · have hx := hmatch.2
    dsimp only [TY, dmStackDerivedPullback, jS, hX, hX', c₀, W₀, N₀, a₁, l₀, R, r, μ, hT, πP, fP, π, rP, P, J, asIso,
      ofAlgSpace, AlgSpace.ofScheme, AlgSpace.toPresheaf, ObjectProperty.lift,
      ObjectProperty.ι, inducedFunctor, schemeStack, twoFibreProductStack, dmModulePullbackObj] at hx ⊢
    with_reducible_and_instances exact hx
  have hcand := traceKernel_overlap_splittings z moduli p q h hM hU b F eF hq t model w heval Bpres iE qE
  dsimp +instances only [hmono, hlax, hμ, δ₁, q₂, sqIso, DX, ax, hP, U, M, TY, jS, hX, hX',
    c₀, W₀, N₀, a₁, l₀, R, r, μ, hT, πP, fP, π, rP, P, J, F₁, k, κ, Ω, y, hf, coeff, FModule] at hcand hc₀ ⊢
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances refine @hcand ?_ hc₀
  intro I₀ A hsh hw hc
  have hvv := aE.2 A
  dsimp +instances only [ε₁,c₁,q₁,Q,F₁,k,rP,P,π,ρ,jS,j,hX,hX',U,M] at hvv ⊢
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact hvv

end HodgeAtoms.Stack
