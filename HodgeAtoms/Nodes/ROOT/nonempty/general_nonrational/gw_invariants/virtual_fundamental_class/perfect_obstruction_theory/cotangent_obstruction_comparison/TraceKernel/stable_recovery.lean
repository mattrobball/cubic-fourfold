module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.stable_map_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.recovered_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tangent_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tangent_pairing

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


/-- The universal stable map supplies pairing, projection, and test base change
for recovery against any bounded-above quasicoherent cotangent object. -/
theorem stableMapTraceKernel_recovery
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hY : IsDeligneMumford (schemeStack Y.scheme))
    (hS : IsDeligneMumford (schemeStack (Spec (.of ℂ))))
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hFull : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (hc : hasAffineNodalSchemeCharts (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q)) :
    let S : Scheme := Spec (.of ℂ)
    let moduli := stableMapDMRealization Y n β
    let M := moduli.X
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
    let Y' := schemeStack Y.scheme
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap Y.structureMap) hS hY).structureMap).1
    let Pπ := inducedEtaleRingedToposMorphism π hM hU
    let R := unboundedTotalDirectImage Pπ
    let L := dmStackDerivedPullback π hM hU
    let P := modulePullback (Ret[Y']) (Ret[U]) (inducedEtaleRingedToposMorphism F hY hU)
    let A := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj (P.obj Ω)
    ∀ (TY : DifferentialStackModules Y')
      (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) Ω)
      (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) TY)
      [pairY : ExactPairing ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj TY)
        ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω)]
      {tr : SchemeNodalTraceFamily.{0}} (_system : NodalTraceDescentSystem tr),
    ∀ (H : Der[U])
      (trace : R.obj H ⟶ (DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj
        (SheafOfModules.unit (ringCatSheaf (Ret[M])))),
      EtaleSingleDualComparison F π hY hU hM Ω H trace →
      let E := R.obj (A ⊗ H)
      ∀ (N : Der[U]) (K : Der[M]) (d : A ⟶ N) (c : L.obj K ⟶ N)
        [hc' : IsIso c] (_hK : K.IsLE 0)
        (_hqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent)
        (hp : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U]) Pπ).1 H K)),
      let φ := @universalCotangentMorphismComposite U M π hU hM A H N K d c hc'
        (trace ≫ (etaleDerivedTensorUnitIso M).inv) hp
      ∃ (k : A ⟶ L.obj E) (a : DmObstructionGroupEquivalences (moduli := moduli)
          π F hM hU hY E TY),
        k ≫ L.map φ = d ≫ inv c ∧
        IsTraceKernelFamily moduli π F hU hM hY Ω TY E hΩ hTY hc k a := by
  intro S moduli M U π Y' Ω Pπ R L P A TY hΩ hTY pairY tr system
  exact dmTraceKernel_recovered_family (pairY := pairY) moduli (U := U) (Y' := Y')
    π F hU hM hY Ω TY hΩ hTY hc
    (traceKernel_tangent_pairing Y hU hY hS F)
    (stableMapTraceKernel_pushforward Y n β p q hM hU hY hS h F hFull hc)
    (traceKernel_tangent_projection Y π hU hM hY hS F hc system)

end HodgeAtoms.Stack
