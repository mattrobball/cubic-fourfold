module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.stable_map_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.dm_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.trace_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.recover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.all_tests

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


/-- The dual counit gives a single kernel for recovery and all scheme tests. -/
theorem dmTraceKernel_exists_of_pairings
    {S : Scheme.{0}} (moduli : StackOver S) {U : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford moduli.X)
    (A V H B' : Der[U]) (Z : Der[moduli.X]) :
    let M := moduli.X
    let Pπ := inducedEtaleRingedToposMorphism π hM hU
    let R := unboundedTotalDirectImage Pπ
    let E := R.obj (A ⊗ H)
    let L := dmStackDerivedPullback π hM hU
    let a := (derivedPullbackDirectImageAdjunction (Ret[M]) (Ret[U]) Pπ).derivedAdj
    let W := (unboundedTotalDirectImage Pπ).obj V
    letI := derivedSheafMonoidalClosedData (Ret[U])
    letI := derivedSheafMonoidalClosedData (Ret[M])
    letI : L.Braided := pullback_symmetric_monoidal _ _ Pπ
    ∀ (tr : R.obj H ⟶ 𝟙_ Der[M]) [ExactPairing B' V] [ExactPairing Z W]
      (b : A ⟶ (ihom V).obj (𝟙_ Der[U])) [IsIso b]
      (l : E ⟶ (ihom W).obj (𝟙_ Der[M])) [IsIso l]
      [IsIso (monoidalInternalDualComparison L W)],
      (∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
        let hX := schemeStack_isDeligneMumford T.left
        let hD := dmStackFibreProduct_isDeligneMumford π g.left hU hM hX
        IsIso ((dmDerivedBaseChangeComparison π g.left hU hM hX hD).app V)) →
      let k : A ⟶ L.obj E := b ≫ (MonoidalClosed.pre (a.counit.app V)).app _ ≫
        inv (monoidalInternalDualComparison L W) ≫ L.map (inv l)
      (∀ (K : Der[M]) (s : A ⟶ L.obj K)
        (_hV : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U]) Pπ).1 V K))
        (hp : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U]) Pπ).1 H K)),
        k ≫ L.map (@universalCotangentMorphismComposite U M π hU hM A H (L.obj K) K s
          (𝟙 _) (by infer_instance) tr hp) = s) →
      ∃ k : A ⟶ L.obj E,
        (∀ (N : Der[U]) (K : Der[M]) (d : A ⟶ N) (c : L.obj K ⟶ N)
          [hc' : IsIso c]
          (_hV : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U]) Pπ).1 V K))
          (hp : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U]) Pπ).1 H K)),
          k ≫ L.map (@universalCotangentMorphismComposite U M π hU hM A H N K d c hc'
            tr hp) = d ≫ inv c) ∧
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

  intro M Pπ R E L a W tr pairV pairW b ib l il hχ hbc k hid
  have hrec := traceKernel_recover π hU hM A V H tr k hid
  have ht := @dmTraceKernel_bijective_of_pairings S moduli U π hU hM A V B' E Z
    pairV pairW b ib l il hχ hbc
  exact ⟨k, hrec, ht⟩

end HodgeAtoms.Stack
