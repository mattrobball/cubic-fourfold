module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.stable_map_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.trace_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_dual_kernel


import StacksFrontier.AlgebraicGeometry.Perfect.SingleDegreeRankOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc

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

/-- Use bounded quasi-coherent projection to recover all shifted module tests. -/
theorem dmTraceKernel_on_quasicoherent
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
    ((∀ K : Der[M], (∃ n : ℤ, K.IsLE n) →
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent) →
      IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
        (inducedEtaleRingedToposMorphism π hM hU)).1 V K)) ∧
    ∀ (X : StackInGroupoids.{0}) (g : StackInGroupoids.Hom X M)
      (hX : IsDeligneMumford X) (hD : IsDeligneMumford (twoFibreProductStack π g)),
      let D := twoFibreProductStack π g
      let r : StackInGroupoids.Hom D U := TauCeti.Stack.twoFiberProduct.fst π g
      let t : StackInGroupoids.Hom D X := TauCeti.Stack.twoFiberProduct.snd π g
      ∀ J : Der[X], (∃ n : ℤ, J.IsLE n) →
        (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj J).IsQuasicoherent) →
        IsIso ((canonicalProjectionMorphism (Ret[X]) (Ret[D])
          (inducedEtaleRingedToposMorphism t hX hD)).1
          ((dmStackDerivedPullback r hU hD).obj V) J)) →
    ∀ (H : Der[U])
      (trace : R.obj H ⟶ (DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj
        (SheafOfModules.unit (ringCatSheaf (Ret[M])))),
      EtaleSingleDualComparison F π hY hU hM Ω H trace →
      let E := R.obj (A ⊗ H)
      ∃ k : A ⟶ L.obj E,
        (∀ (N : Der[U]) (K : Der[M]) (d : A ⟶ N) (c : L.obj K ⟶ N)
          [hc' : IsIso c]
          (_hK : K.IsLE 0)
          (_hqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent)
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
          ∀ (J : DifferentialStackModules X), J.IsQuasicoherent → ∀ i : ℤ,
            Function.Bijective (fun x : Lg.obj E ⟶
                (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i)).obj J =>
              (Lr.map k ≫ e.inv.app E) ≫ Lt.map x) := by
  intro M Ω₀ V Pπ R L P A hv hw proj H trace htr E
  obtain ⟨k, hrec, hbij⟩ :=
    dmTraceKernel_of_singleDualComparison moduli π F hU hM hY Ω hv hw H trace htr
  refine ⟨k, ?_, ?_⟩
  · intro N K d c ic hK hqc hp
    exact @hrec N K d c ic (proj.1 K ⟨0, hK⟩ hqc) hp
  · intro T g X hT D hD r t e Lr Lt Lg J hJ i
    let J' := (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i)).obj J
    have hqc : ∀ j : ℤ, ((DerivedCategory.homologyFunctor _ j).obj J').IsQuasicoherent := by
      intro j
      by_cases hj : j = -i
      · subst j
        exact (SheafOfModules.isQuasicoherent (ringCatSheaf (Ret[X]))).prop_of_iso
          ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-i)).app J).symm hJ
      · exact isQuasicoherent_of_zero_object.{1,1,1} (R := ringCatSheaf (Ret[X]))
          ((DerivedCategory.homologyFunctor (DifferentialStackModules X) j).obj J')
          (Stacks.AlgebraicGeometry.Scheme.Modules.isZero_homologyFunctor_singleFunctor_obj J hj)
    exact hbij T g J' (proj.2 X g.left hT hD J' ⟨-i, inferInstance⟩ hqc)

end HodgeAtoms.Stack
