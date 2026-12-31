module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_single_coevaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.ordinary_section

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

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "S₀[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

/-- At a single module the test tensor comparison is pullback comparison on the ideal followed by flat left tensor comparison, with both coefficients viewed as stack module pullbacks. -/
theorem dmTraceKernel_tensorComparison_app
    {U M Y' T' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y')
    (g' : StackInGroupoids.Hom T' M)
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hY : IsDeligneMumford Y') (hT : IsDeligneMumford T')
    (A : DifferentialStackModules Y')
    (hAfin : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) A)
    (hCharts : hasAffineNodalSchemeCharts π)
    (i : ℤ) (J : Modules T') :
    let P := twoFibreProductStack π g'
    let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
    let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
    let f : StackInGroupoids.Hom P Y' := (TauCeti.Stack.twoFiberProduct.fst π g').vcomp F
    let C := dmTraceKernel_tensorComparison π F g' hM hU hY hT A hAfin hCharts i
    let W := dmModulePullbackObj hY hP f A
    let j := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism πT hT hP) (-i) J
    let c := (flatSingleTensorComparison (Ret[P]) W C.choose (-i)).choose_spec.choose
    C.choose_spec.choose.hom.app J =
      (S₀[P]).obj W ◁ j ≫ c.hom.app (dmModulePullbackObj hT hP πT J) := by
  exact (dmTraceKernel_tensorComparison π F g' hM hU hY hT A hAfin hCharts i).choose_spec.choose_spec J

/-- For a degree-zero test class, the single tensor comparison in the trace splits into the single pullback of the ideal and the flat tensor comparison for the pulled dual. -/
theorem dmTraceKernelClass_zero_tensor
    {S : Scheme.{0}} (moduli : StackOver S) {U Y : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford moduli.X)
    (hY : IsDeligneMumford Y) (Ω : Modules Y) (K : Der moduli.X)
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) Ω) :
    let TY := (ihom Ω).obj (𝟙_ (Modules Y))
    ∀ (hTY : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) TY)
      (hc : hasAffineNodalSchemeCharts π)
      (k : (DerivedCategory.singleFunctor (Modules U) 0).obj (dmModulePullbackObj hY hU F Ω) ⟶
        (dmStackDerivedPullback π hM hU).obj K)
      (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli)
      (J : Modules (schemeStack T.left)) (x : dmExtGroup hM (schemeStack_isDeligneMumford T.left) g.left K J 0),
    let hT := schemeStack_isDeligneMumford T.left
    let P := twoFibreProductStack π g.left
    let hP := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
    let fP := (TauCeti.Stack.twoFiberProduct.fst π g.left).vcomp F
    let πP : StackInGroupoids.Hom P (schemeStack T.left) := TauCeti.Stack.twoFiberProduct.snd π g.left
    let pairY := (traceKernel_single_pairing (X := Y) Ω hΩ hTY).choose
    let W := dmModulePullbackObj hY hP fP TY
    let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g.left
    let e := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hT hP g.left πP).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM hP (twoFibreProductComm π g.left)).symm ≪≫
      dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hU hP π r
    let Lr := dmStackDerivedPullback r hU hP
    let Lt := dmStackDerivedPullback πP hT hP
    let β := ((dmStackDerivedPullback r hU hP).map k ≫ e.inv.app K) ≫
      (dmStackDerivedPullback πP hT hP).map x
    let C := dmTraceKernel_tensorComparison (T' := schemeStack T.left) π F g.left hM hU hY hT TY hTY hc 0
    let A := (S₀[U]).obj (dmModulePullbackObj hY hU F Ω)
    letI := (@traceKernel_test_pairing Y U P F r hY hU hP Ω TY hΩ hTY pairY).choose
    let z := tensorLeftHomEquiv (𝟙_ (Der P)) ((S₀[P]).obj W) (Lr.obj A) (Lt.obj ((DerivedCategory.singleFunctor (Modules (schemeStack T.left)) (-(0 : ℤ))).obj J))
      ((ρ_ (Lr.obj A)).hom ≫ β)
    let j := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism πP hT hP) (-(0 : ℤ)) J
    let c := (flatSingleTensorComparison (Ret[P]) W C.choose (-(0 : ℤ))).choose_spec.choose
    @dmTraceKernelClass S moduli U Y π F hU hM hY Ω TY K hΩ hTY pairY hc k T g J 0 x =
      z ≫ (S₀[P]).obj W ◁ j ≫ c.hom.app (dmModulePullbackObj hT hP πP J) := by
  refine fun hTY hc k T g J x => ?_
  have he := @dmTraceKernel_tensorComparison_app U moduli.X Y (schemeStack T.left)
    π F g.left hM hU hY (schemeStack_isDeligneMumford T.left) _ hTY hc 0 J
  simp only [dmTraceKernelClass, Iso.app_hom, id_eq, he]

/-- For the canonical pairing, the degree-zero trace of a test class is the single of ordinary pulled-back coevaluation contracted with the test differential, under the tensor unit identification. -/
theorem dmTraceKernelClass_zero
    {S : Scheme.{0}} (moduli : StackOver S) {U Y : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford moduli.X)
    (hY : IsDeligneMumford Y) (Ω : Modules Y) (K : Der moduli.X)
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) Ω) :
    let TY := (ihom Ω).obj (𝟙_ (Modules Y))
    ∀ (hTY : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) TY)
      (hc : hasAffineNodalSchemeCharts π)
      (k : (DerivedCategory.singleFunctor (Modules U) 0).obj (dmModulePullbackObj hY hU F Ω) ⟶
        (dmStackDerivedPullback π hM hU).obj K)
      (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli)
      (J : Modules (schemeStack T.left)) (x : dmExtGroup hM (schemeStack_isDeligneMumford T.left) g.left K J 0),
    let hT := schemeStack_isDeligneMumford T.left
    let P := twoFibreProductStack π g.left
    let hP := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
    let fP := (TauCeti.Stack.twoFiberProduct.fst π g.left).vcomp F
    let pairY := (traceKernel_single_pairing (X := Y) Ω hΩ hTY).choose
    let G := modulePullback (Ret[Y]) (Ret[P]) (inducedEtaleRingedToposMorphism fP hY hP)
    letI := modulePullbackMonoidal (Ret[Y]) (Ret[P]) (inducedEtaleRingedToposMorphism fP hY hP)
    let φ := dmTraceKernel_test_differential π F g.left hM hU hY hT Ω J K hΩ k x
    let coe (p : ExactPairing TY Ω) :=
      Functor.LaxMonoidal.ε G ≫ G.map (@ExactPairing.coevaluation _ _ _ TY Ω p) ≫
        Functor.OplaxMonoidal.δ G TY Ω
    let W := dmModulePullbackObj hY hP fP TY
    let N := dmModulePullbackObj hY hP fP Ω
    let u (p : ExactPairing TY Ω) : 𝟙_ (Modules P) ⟶ W ⊗ N := coe p
    let sec (p : ExactPairing TY Ω) := u p ≫ W ◁ φ
    ∃ p : ExactPairing TY Ω, @ExactPairing.evaluation _ _ _ TY Ω p =
        (ihom.ev Ω).app (𝟙_ (Modules Y)) ∧
      @dmTraceKernelClass S moduli U Y π F hU hM hY Ω TY K hΩ hTY pairY hc k T g J 0 x =
        (etaleDerivedTensorUnitIso P).hom ≫ (S₀[P]).map (sec p) := by
  refine fun hTY hc k T g J x => ?_
  refine (dmTraceKernel_ordinary_section hY hU
    (dmStackFibreProduct_isDeligneMumford π g.left hU hM (schemeStack_isDeligneMumford T.left))
    (schemeStack_isDeligneMumford T.left) F
    (TauCeti.Stack.twoFiberProduct.fst π g.left) (TauCeti.Stack.twoFiberProduct.snd π g.left)
    Ω J hΩ hTY).imp ?_
  intro p hp
  refine ⟨hp.1, ?_⟩
  refine (dmTraceKernelClass_zero_tensor moduli π F hU hM hY Ω K hΩ hTY hc k T g J x).trans ?_
  refine (hp.2 _ (dmTraceKernel_tensorComparison (T' := schemeStack T.left) π F g.left hM hU hY
      (schemeStack_isDeligneMumford T.left) _ hTY hc 0).choose).trans ?_
  rw [dmTraceKernel_test_differential_spec]

end HodgeAtoms.Stack
