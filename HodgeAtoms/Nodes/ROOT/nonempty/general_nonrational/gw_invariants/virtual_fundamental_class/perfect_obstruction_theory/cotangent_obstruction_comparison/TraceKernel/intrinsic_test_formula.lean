module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.explicit_coevaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_factorization

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_bf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Classes.classes.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_intrinsic_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pulled_trace_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_boundary_factor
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

/-- Pullback of the intrinsic trace to the curve model is contraction with the descended differential followed by the conormal truncation. -/
theorem traceKernel_intrinsic_test_formula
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
      (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
      (b : StackInGroupoids.Hom B (schemeStack S))
      (F : StackInGroupoids.Hom U (schemeStack Y))
      (eF : Cell(U, schemeStack S; F.vcomp y, ρ.vcomp h))
      (hp : HasSeparatedUnramifiedDiagonal p)
      (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
      (hc : hasAffineNodalSchemeCharts π),
      Nonempty (Cell(C, schemeStack S; q.vcomp b, h)) →
      Nonempty (Cell(M, schemeStack S; p.vcomp b, moduli.toBase)) →
      let Ω := (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism y (SDM S) (SDM Y)).structureMap).1
      let ΩU := (modulePullback (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism F (SDM Y) hU)).obj Ω
      let _A := (DerivedCategory.singleFunctor (Modules U) 0).obj ΩU
      let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y)))
      ∀ (a : SmoothAtlas B.toSchPseudofunctor)
        (a' : SmoothAtlas C.toSchPseudofunctor)
        (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor),
        let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a
        let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a'
        let d := (smoothTargetRelativeDifferential z (SDM Y) (SDM S)
          aS hU hC ρ hρ a' h F eF).val
        let c := (RelativeDmCotangentDescent hM hU hB hC p ρ π q
          (twoFibreProductComm p q) I I').val
        let K := I.cotangentObject hM hB
        ∀ (_hbc : IsIso c),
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
    isGammaCoherentLiftSquare p q t.i t.g.left t.h' t.γ w.j model.π w.π' w.sq
                model.r w.r' model.eπ w.eπ' w.eC →
    let Z := twoFibreProductStack p t.h'
    let z₀ : StackInGroupoids.Hom Z (schemeStack t.T') :=
       TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t.h'
    let D := twoFibreProductStack z₀ z₀
    let J := comparisonIdeal t.i
    ∀ (A' : RelativeDmCotangentPresentation (X := Z) (S := schemeStack t.T') z₀)
       (Bpres : RelativeDmCotangentPresentation (schemeStackMap t.i))
       (AΔ : RelativeDmCotangentPresentation (X := Z) (S := D)
         (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) z₀)),
    let ops := bfSquareZeroPulledClasses hM hB t.i t.hi p hp t.g.left t.h' t.γ I A' Bpres AΔ (𝟙 (I.cotangentObject hM hB))
    let x := @dmTraceKernelClass S moduli U (schemeStack Y) π F hU hM (SDM Y) Ω TY K
      hΩ hTY pairY hc (d ≫ inv c) t.T t.g J 1 ops.1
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
    letI := moduleDirectImageLaxMonoidal (Ret[P]) (Ret[ofAlgSpace model.X]) φ
    letI := modulePullbackMonoidal (Ret[P]) (Ret[ofAlgSpace model.X]) φ
    letI : H.Braided := pullback_symmetric_monoidal _ _ φ
    letI : G.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism F₂ (SDM Y) hX)
    let V := (DerivedCategory.singleFunctor (Modules (schemeStack Y)) 0).obj TY
    letI := pairY
    letI := G.mapExactPairing V D₀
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
        (flatSingleTensorComparison (Ret[ofAlgSpace model.X]) W' hW (-1)).choose_spec.choose.hom.app J' := by
  intro M U π ρ y hM hU hB hC b F eF hp hρ hc hq hb Ω ΩU A TY a a' aS I I' d c K hbc hΩ hTY
  intro pairY t model w P πP fP hP hγ Z z₀ D J A' Bpres AΔ ops x
  intro hX hX' jS j ax DX rP Q q₁ k c₁ ε₁ q₂ sqIso δ₁ μ hT J' hjq trunc dX δX D₀ K₀ p₀ κ F₂ G H φ R
  intro V W N W' a₁ l p' S₁
  let C₀ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := t.g.left.vcomp p) hT hB a
  have hi := traceKernel_curve_intrinsic_coefficient p q t.i t.hi t.g.left t.h' t.γ
    w.j model.π w.π' w.sq w.flat hp model.r w.r' model.eπ w.eπ' w.eC hγ
    hM hU hB hC I I' Bpres C₀ A' AΔ DX d
  dsimp only at hi
  have hz := traceKernel_explicit_coevaluation moduli π F hU hM (SDM Y) Ω K hΩ hTY hc
    (d ≫ inv c) t.T t.g J 1 ops.1
  dsimp only at hz
  have hW := (dmTraceKernel_tensorComparison (T' := schemeStack t.T.left) π F t.g.left
    hM hU (SDM Y) hT TY hTY hc 1).choose
  have he := traceKernel_test_factorization (Y := ofAlgSpace (AlgSpace.ofScheme.obj Y)) (T := schemeStack t.T.left) (P := P) (SDM Y) hU hP hT hX F rP πP model.r
    Ω J J' (-1) μ TY hΩ hTY (pairY := pairY) _ _ hi hW x hz
  dsimp only [x, V, W, N, W', a₁, l, p', S₁, D₀, K₀, p₀, κ, F₂, G, H, φ, R, dX, δX,
    k, c₁, ε₁, rP, fP, πP, J, π, ρ, jS, q₁, trunc, j, hX, hX', hT, P, dmModulePullbackObj] at he ⊢
  set_option backward.isDefEq.respectTransparency true in
    dsimp only [ofAlgSpace, AlgSpace.ofScheme, AlgSpace.toPresheaf, ObjectProperty.lift,
      ObjectProperty.ι, inducedFunctor, schemeStack, twoFibreProductStack] at he ⊢
  with_reducible exact he

end HodgeAtoms.Stack
