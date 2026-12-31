module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
local notation "Der" X => DerivedCategory (Modules X)

/-- Expose the group family and the testwise witnesses on the universal square. -/
theorem cotangentObstructionComparisonOnTests_iff
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
          (tautologicalCurve Y n β).1))
    (eAbs : HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
        (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}) :
    cotangentObstructionComparisonOnTests Y n β p q h iU eAbs ↔
    let S : Scheme := Spec (.of ℂ)
    let moduli := stableMapDMRealization Y n β
    let M := moduli.X
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
    let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
    let y := schemeStackMap Y.structureMap
    ∃ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
      (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
      (b : StackInGroupoids.Hom B (schemeStack S))
      (F : StackInGroupoids.Hom U (schemeStack Y.scheme))
      (eF : Cell(U, schemeStack S; F.vcomp y, ρ.vcomp h))
      (hp : HasSeparatedUnramifiedDiagonal p)
      (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
      (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr)
      (hc : hasAffineNodalSchemeCharts π),
      IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F ∧
      IsUniversalStableMapTargetAbsoluteLift Y n β p q h F ∧
      Nonempty (Cell(C, schemeStack S; q.vcomp b, h)) ∧
      Nonempty (Cell(M, schemeStack S; p.vcomp b, moduli.toBase)) ∧
      IsNormalizedSchemeTraceFamily tr ∧
      nodalTraceOnCompositeSchemeTests π p hU hM hc system ∧
      CotangentMorphismDescentOnSquare Y.structureMap p q π ρ
        (twoFibreProductComm p q) hM hU hB hC (SDM Y.scheme) (SDM S) hρ h F eF system hc ∧
      let P := inducedEtaleRingedToposMorphism π hM hU
      let R := unboundedTotalDirectImage P
      let D := (system.descent π hU hM hc).data
      let Ω := (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism y (SDM S) (SDM Y.scheme)).structureMap).1
      let ΩU := dmModulePullbackObj (SDM Y.scheme) hU F Ω
      let A := (DerivedCategory.singleFunctor (Modules U) 0).obj ΩU
      let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj D.line
      let E := R.obj (A ⊗ H)
      Nonempty (E ≅ relativeMapObstructionComplex F π (SDM Y.scheme) hU hM Ω) ∧
      let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y.scheme)))
      let trace := @NodalTraceData.trace U M π hU hM tr D ≫ (etaleDerivedTensorUnitIso M).inv
      ∀ (a : SmoothAtlas B.toSchPseudofunctor)
        (a' : SmoothAtlas C.toSchPseudofunctor) (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor),
        let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a
        let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a'
        let d := (smoothTargetRelativeDifferential Y.structureMap (SDM Y.scheme) (SDM S)
          aS hU hC ρ hρ a' h F eF).val
        let c := (RelativeDmCotangentDescent hM hU hB hC p ρ π q
          (twoFibreProductComm p q) I I').val
        let K := I.cotangentObject hM hB
        ∃ hbc : IsIso c,
        let composite := fun hproj => @universalCotangentMorphismComposite U M π hU hM A H
          (I'.cotangentObject hU hC) K d c hbc trace hproj
        ∃ hproj,
        let φ := composite hproj
        bfSquareZeroLiftNaturality hM hB p hp I φ ∧
        dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU
          (SDM Y.scheme) E TY (some (fun e =>
            ∀ t : SquareZeroLiftingTest p b,
              ∃ (model : StableMapCurveModel Y.structureMap p q F t.T t.g)
                (w : StableMapLiftWitness Y.structureMap p q b F hM hU TY t model),
                stableMapEvaluateFormula Y.structureMap p q b F hM hU TY t model w ∧
                stableMapCotangentComparisonClasses Y.structureMap p q b F hM hB hU hp I E φ TY t model w e)) := by rfl

/-- Witnesses and atlaswise comparison families on the given universal comparison. -/
theorem cotangentObstructionComparisonOnSquare_iff
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
          (tautologicalCurve Y n β).1))
    (eAbs : HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension
        (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}) :
    cotangentObstructionComparisonOnSquare Y n β p q h iU eAbs ↔
    let S : Scheme := Spec (.of ℂ)
    let moduli := stableMapDMRealization Y n β
    let M := moduli.X
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
    let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
    let y := schemeStackMap Y.structureMap
    ∃ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
      (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
      (b : StackInGroupoids.Hom B (schemeStack S))
      (F : StackInGroupoids.Hom U (schemeStack Y.scheme))
      (eF : Cell(U, schemeStack S; F.vcomp y, ρ.vcomp h))
      (hp : HasSeparatedUnramifiedDiagonal p)
      (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
      (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr)
      (hc : hasAffineNodalSchemeCharts π),
      IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F ∧
      IsUniversalStableMapTargetAbsoluteLift Y n β p q h F ∧
      Nonempty (Cell(C, schemeStack S; q.vcomp b, h)) ∧
      Nonempty (Cell(M, schemeStack S; p.vcomp b, moduli.toBase)) ∧
      IsNormalizedSchemeTraceFamily tr ∧
      nodalTraceOnCompositeSchemeTests π p hU hM hc system ∧
      CotangentMorphismDescentOnSquare Y.structureMap p q π ρ
        (twoFibreProductComm p q) hM hU hB hC (SDM Y.scheme) (SDM S) hρ h F eF system hc ∧
      let P := inducedEtaleRingedToposMorphism π hM hU
      let R := unboundedTotalDirectImage P
      let D := (system.descent π hU hM hc).data
      let Ω := (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism y (SDM S) (SDM Y.scheme)).structureMap).1
      let ΩU := dmModulePullbackObj (SDM Y.scheme) hU F Ω
      let A := (DerivedCategory.singleFunctor (Modules U) 0).obj ΩU
      let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj D.line
      let E := R.obj (A ⊗ H)
      Nonempty (E ≅ relativeMapObstructionComplex F π (SDM Y.scheme) hU hM Ω) ∧
      let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y.scheme)))
      let trace := @NodalTraceData.trace U M π hU hM tr D ≫ (etaleDerivedTensorUnitIso M).inv
      ∀ (a : SmoothAtlas B.toSchPseudofunctor)
        (a' : SmoothAtlas C.toSchPseudofunctor) (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor),
        let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a
        let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a'
        let d := (smoothTargetRelativeDifferential Y.structureMap (SDM Y.scheme) (SDM S)
          aS hU hC ρ hρ a' h F eF).val
        let c := (RelativeDmCotangentDescent hM hU hB hC p ρ π q
          (twoFibreProductComm p q) I I').val
        let K := I.cotangentObject hM hB
        ∃ hbc : IsIso c,
        let composite := fun hproj => @universalCotangentMorphismComposite U M π hU hM A H
          (I'.cotangentObject hU hC) K d c hbc trace hproj
        ∃ hproj,
        let φ := composite hproj
        bfSquareZeroLiftNaturality hM hB p hp I φ ∧
        dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU
          (SDM Y.scheme) E TY (some (fun e =>
            stableMapCotangentComparisonFamily Y.structureMap p q b F hM hB hU hp I E φ TY rfl e))
    := by rfl

open CategoryTheory.Limits CategoryTheory.Abelian Opposite

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)

attribute [local instance] HasDerivedCategory.standard

/-- Unfolding characterization of `stableMapEvaluateFormula`. -/
theorem stableMapEvaluateFormula_iff
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (TY : Modules (schemeStack Y))
    (t : SquareZeroLiftingTest p b)
    (model : StableMapCurveModel y p q F t.T t.g)
    (w : StableMapLiftWitness y p q b F hM hU TY t model) :
    stableMapEvaluateFormula y p q b F hM hU TY t model w ↔
      let liftCat := squareZeroLiftCategory t.i p
        ((t.g.left.app ⟨op t.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t.T.left))))
        ((t.h'.app ⟨op t.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t.T'))))
        (squareZeroFibreComparison t.i p t.g.left t.h' t.γ)
      ∀ (a : liftCat.α) (V : Scheme.{u}) (x : w.X'.obj.obj (op V)),
        let tv := (⟨op V⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)
        let wx := (w.r'.app tv).toFunctor.obj (ULift.up (Discrete.mk x))
        let v : V ⟶ t.T' := wx.snd.down.as
        let restrictM := (moduli.X.toSchPseudofunctor.map v.op.toLoc).toFunctor
        let restrictB := (B.toSchPseudofunctor.map v.op.toLoc).toFunctor
        let idT' : (schemeStack t.T').toSchPseudofunctor.obj ⟨op t.T'⟩ :=
          ULift.up (Discrete.mk (𝟙 t.T'))
        let η : (p.app ⟨op t.T'⟩).toFunctor.obj a.fst ≅ (t.h'.app ⟨op t.T'⟩).toFunctor.obj idT' :=
          Functor.mapIso
            (CategoricalPullback.π₂ (F := (p.app ⟨op t.T.left⟩).toFunctor)
              (G := (B.toSchPseudofunctor.map t.i.op.toLoc).toFunctor)) a.iso
        let ept : ((schemeStack t.T').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj idT' ≅ wx.snd :=
          eqToIso (congrArg (fun u : V ⟶ t.T' => ULift.up (Discrete.mk u)) (Category.comp_id v))
        let cell := (Cat.Hom.toNatIso (p.naturality v.op.toLoc)).app a.fst ≪≫
          restrictB.mapIso η ≪≫
          ((Cat.Hom.toNatIso (t.h'.naturality v.op.toLoc)).app idT').symm ≪≫
          (t.h'.app tv).toFunctor.mapIso ept ≪≫ wx.iso.symm
        let point : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p q).obj tv := ⟨restrictM.obj a.fst, wx.fst, cell⟩
        (F.app tv).toFunctor.obj point =
          ULift.up (Discrete.mk
            ((w.evaluate (Quotient.mk (isIsomorphicSetoid liftCat.α) a)).val.hom.app (op V) x)) := by
  rfl

/-- Unfolding characterization of `stableMapCotangentComparisonPointwise`. -/
theorem stableMapCotangentComparisonPointwise_iff
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    (E : Der moduli.X) (φ : E ⟶ A.cotangentObject hM hB)
    (TY : Modules (schemeStack Y))
    (hTY : TY = (ihom (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1).obj
        (𝟙_ (Modules (schemeStack Y))))
    (t : SquareZeroLiftingTest p b)
    (model : StableMapCurveModel y p q F t.T t.g)
    (w : StableMapLiftWitness y p q b F hM hU TY t model)
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY) :
    stableMapCotangentComparisonPointwise y p q b F hM hB hU hp A E φ TY hTY t model w e ↔
      let U := twoFibreProductStack p q
      let πU : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
      let P := twoFibreProductStack πU t.g.left
      let πP : StackInGroupoids.Hom P (schemeStack t.T.left) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t.g.left
      let fP : StackInGroupoids.Hom P (schemeStack Y) := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t.g.left).vcomp F
      let hP := dmStackFibreProduct_isDeligneMumford πU t.g.left hU hM (SDM t.T.left)
      let hf := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm)
      let coeff' := eqToIso (congrArg (fun M =>
          dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM t.T.left) hP fP πP model.X model.r M
            (comparisonIdeal t.i)) hTY.symm) ≪≫ w.coeffModule
      isGammaCoherentLiftSquare p q t.i t.g.left t.h' t.γ w.j model.π w.π' w.sq
        model.r w.r' model.eπ w.eπ' w.eC ∧
      isEvaluationCoefficientIso y t.i t.b' hP fP πP model.X model.π model.f hf
        model.r model.ef model.eπ coeff' ∧
      stableMapEvaluateFormula y p q b F hM hU TY t model w ∧
      stableMapCotangentComparisonClasses y p q b F hM hB hU hp A E φ TY t model w e := by
  rfl

/-- Unfolding characterization of `stableMapCotangentComparisonFamily`. -/
theorem stableMapCotangentComparisonFamily_iff
    {A : Type u} [CommRing A]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of A)) [Smooth y]
    {moduli : StackOver (Spec (CommRingCat.of A))}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of A))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hp : HasSeparatedUnramifiedDiagonal p)
    (A_pres : RelativeDmCotangentPresentation p)
    (E : Der moduli.X) (φ : E ⟶ A_pres.cotangentObject hM hB)
    (TY : Modules (schemeStack Y))
    (hTY : TY = (ihom (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y)
        (SDM (Spec (CommRingCat.of A))) (SDM Y)).structureMap).1).obj
        (𝟙_ (Modules (schemeStack Y))))
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY) :
    stableMapCotangentComparisonFamily y p q b F hM hB hU hp A_pres E φ TY hTY e ↔
      ∃ (models : ∀ (T : Over (Spec (CommRingCat.of A))) [IsAffine T.left]
          (g : StackOver.Hom (schemeOverStack T) moduli), StableMapCurveModel y p q F T g)
        (witnesses : ∀ t : SquareZeroLiftingTest p b,
          StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g)),
        (∀ t : SquareZeroLiftingTest p b,
          stableMapCotangentComparisonPointwise y p q b F hM hB hU hp A_pres E φ TY hTY t
            (models t.T t.g) (witnesses t) e) ∧
        stableMapCotangentComparisonBaseChangeNaturality y p q b F hM hU E TY models witnesses e ∧
        stableMapCotangentComparisonChangeIdealNaturality y p q b F hM hU E TY models witnesses e := by
  rfl

end HodgeAtoms.Stack
