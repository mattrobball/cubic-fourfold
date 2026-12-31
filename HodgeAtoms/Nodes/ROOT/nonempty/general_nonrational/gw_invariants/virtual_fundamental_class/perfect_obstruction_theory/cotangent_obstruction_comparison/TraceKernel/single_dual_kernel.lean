module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.stable_map_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.trace_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.paired_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso



public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)


/-- Construct the trace kernel using the single-dual comparison and dualizability. -/
theorem dmTraceKernel_of_singleDualComparison
    {S : Scheme.{0}} (moduli : StackOver S) {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford moduli.X)
    (hY : IsDeligneMumford Y') (Ω : DifferentialStackModules Y') :
    let M := moduli.X
    let Ω₀ := (DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω
    letI := derivedSheafMonoidalClosedData (Ret[Y'])
    let V := (dmStackDerivedPullback F hY hU).obj ((ihom Ω₀).obj (𝟙_ Der[Y']))
    let Pπ := inducedEtaleRingedToposMorphism π hM hU
    let R := unboundedTotalDirectImage Pπ
    let L := dmStackDerivedPullback π hM hU
    let P := modulePullback (Ret[Y']) (Ret[U]) (inducedEtaleRingedToposMorphism F hY hU)
    let A := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj (P.obj Ω)
    (∃ B' : Der[U], Nonempty (ExactPairing B' V)) →
    ((∃ Z : Der[M], Nonempty (ExactPairing Z (R.obj V))) ∧
      ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
        let hT := schemeStack_isDeligneMumford T.left
        let hP := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
        IsIso ((dmDerivedBaseChangeComparison π g.left hU hM hT hP).app V)) →
    ∀ (H : Der[U])
      (trace : R.obj H ⟶ (DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj
        (SheafOfModules.unit (ringCatSheaf (Ret[M])))),
      EtaleSingleDualComparison F π hY hU hM Ω H trace →
      let E := R.obj (A ⊗ H)
      ∃ k : A ⟶ L.obj E,
        (∀ (N : Der[U]) (K : Der[M]) (d : A ⟶ N) (c : L.obj K ⟶ N)
          [hc' : IsIso c]
          (_hV : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U]) Pπ).1 V K))
          (hp : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U]) Pπ).1 H K)),
          k ≫ L.map (@universalCotangentMorphismComposite U M π hU hM A H N K d c hc'
            (trace ≫ (etaleDerivedTensorUnitIso M).inv) hp) = d ≫ inv c) ∧
        ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
          let X := schemeStack T.left
          let hT := schemeStack_isDeligneMumford T.left
          let D := twoFibreProductStack π g.left
          let hD := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
          let r : StackInGroupoids.Hom D U := TauCeti.Stack.twoFiberProduct.fst π g.left
          let t : StackInGroupoids.Hom D X := TauCeti.Stack.twoFiberProduct.snd π g.left
          let e := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hT hD g.left t).symm ≪≫
            (dmEtaleDerivedTwoMorphism hM hD (twoFibreProductComm π g.left)).symm ≪≫
            dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hM hU hD π r
          let Lr := dmStackDerivedPullback r hU hD
          let Lt := dmStackDerivedPullback t hT hD
          let Lg := dmStackDerivedPullback g.left hM hT
          ∀ (J : Der[X]), IsIso ((canonicalProjectionMorphism (Ret[X]) (Ret[D])
            (inducedEtaleRingedToposMorphism t hT hD)).1 (Lr.obj V) J) →
            Function.Bijective (fun x : Lg.obj E ⟶ J =>
              (Lr.map k ≫ e.inv.app E) ≫ Lt.map x) := by
  intro M Ω₀ V Pπ R L P A hv hw H trace htr
  let closedU := derivedSheafMonoidalClosedData (Ret[U])
  let closedM := derivedSheafMonoidalClosedData (Ret[M])
  let braided : L.Braided := pullback_symmetric_monoidal _ _ Pπ
  let W := R.obj V
  let Z := hw.1.choose
  let pairW : ExactPairing Z W := hw.1.choose_spec.some
  have hχ : IsIso (monoidalInternalDualComparison L W) := monoidalInternalDualComparison_isIso L W Z
  let B' := hv.choose
  let pairV : ExactPairing B' V := hv.choose_spec.some
  obtain ⟨ha, ib, il, hid⟩ := cotangentTraceKernel_identity F π hY hU hM Ω H trace htr
  exact @dmTraceKernel_exists_of_pairings S moduli U π hU hM A V H B' Z
    (trace ≫ (etaleDerivedTensorUnitIso M).inv) pairV pairW _ ib _ il hχ hw.2
    (@hid B' pairV hχ)

end HodgeAtoms.Stack
