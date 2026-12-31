module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.canonical_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.qc_tests

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false


local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)



open TauCeti.SheafOfModules (ringCatSheaf)

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

/-- The testwise evaluation identity for the equivalences induced by a single
kernel, with the transported pairing and the flat tensor comparison fixed. -/
structure IsTraceKernelFamily
    {S : Scheme.{0}} (moduli : StackOver S) {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford moduli.X)
    (hY : IsDeligneMumford Y')
    (Ω TY : DifferentialStackModules Y') (E : Der[moduli.X])
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) TY)
    [pairY : ExactPairing ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj TY)
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω)]
    (hc : hasAffineNodalSchemeCharts π)
    (k : (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
      (dmModulePullbackObj hY hU F Ω) ⟶ (dmStackDerivedPullback π hM hU).obj E)
    (a : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU hY E TY) : Prop where
  formula :
    let A := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
      (dmModulePullbackObj hY hU F Ω)
    let pair : ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
      let hT := schemeStack_isDeligneMumford T.left
      let D := twoFibreProductStack π g.left
      let hD := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
      let r : StackInGroupoids.Hom D U := TauCeti.Stack.twoFiberProduct.fst π g.left
      let V := (DerivedCategory.singleFunctor (DifferentialStackModules D) 0).obj
        (dmModulePullbackObj hY hD (r.vcomp F) TY)
      ExactPairing V ((dmStackDerivedPullback r hU hD).obj A) :=
      fun T g =>
        let g' : StackInGroupoids.Hom (schemeStack T.left) moduli.X := g.left
        let D := twoFibreProductStack π g'
        let r : StackInGroupoids.Hom D U := TauCeti.Stack.twoFiberProduct.fst π g'
        let hD := dmStackFibreProduct_isDeligneMumford π g' hU hM
          (schemeStack_isDeligneMumford T.left)
        (@traceKernel_test_pairing Y' U D F r hY hU hD Ω TY hΩ hTY pairY).choose
    let c : ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
      let X := schemeStack T.left
      let hT := schemeStack_isDeligneMumford T.left
      let D := twoFibreProductStack π g.left
      let hD := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
      let r : StackInGroupoids.Hom D U := TauCeti.Stack.twoFiberProduct.fst π g.left
      let t : StackInGroupoids.Hom D X := TauCeti.Stack.twoFiberProduct.snd π g.left
      let W := dmModulePullbackObj hY hD (r.vcomp F) TY
      let V := (DerivedCategory.singleFunctor (DifferentialStackModules D) 0).obj W
      let G := modulePullback (Ret[X]) (Ret[D]) (inducedEtaleRingedToposMorphism t hT hD)
      ∀ i : ℤ, (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i) ⋙
        dmStackDerivedPullback t hT hD) ⋙ tensorLeft V ≅
          G ⋙ tensorLeft W ⋙ DerivedCategory.singleFunctor (DifferentialStackModules D) (-i) :=
      fun T g i =>
        (@dmTraceKernel_tensorComparison U moduli.X Y' (schemeStack T.left)
          π F g.left hM hU hY (schemeStack_isDeligneMumford T.left) TY hTY hc i).choose_spec.choose
    ∀ (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli),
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
      let V := (DerivedCategory.singleFunctor (DifferentialStackModules D) 0).obj
        (dmModulePullbackObj hY hD (r.vcomp F) TY)
      ∀ (J : DifferentialStackModules X) (hJ : J.IsQuasicoherent) (i : ℤ),
      let B := (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i)).obj J
      let W := (DerivedCategory.singleFunctor (DifferentialStackModules D) (-i)).obj
        (dmModulePullbackObj hY hD (r.vcomp F) TY ⊗ dmModulePullbackObj hT hD t J)
      letI : ExactPairing V (Lr.obj A) := pair T g
      ∀ x : Lg.obj E ⟶ B, (a.equivAt T g J hJ i) x =
        (show 𝟙_ Der[D] ⟶ W from tensorLeftHomEquiv (𝟙_ Der[D]) V (Lr.obj A) (Lt.obj B)
          ((ρ_ (Lr.obj A)).hom ≫ (Lr.map k ≫ e.inv.app E) ≫ Lt.map x) ≫
            ((c T g i).app J).hom)

/-- The trace comparison recovers a given differential and yields a family
whose values on all affine tests are computed from that same kernel. -/
theorem dmTraceKernel_recovered_family
    {S : Scheme.{0}} (moduli : StackOver S) {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford moduli.X)
    (hY : IsDeligneMumford Y')
    (Ω TY : DifferentialStackModules Y')
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) TY)
    [pairY : ExactPairing ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj TY)
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω)]
    (hc : hasAffineNodalSchemeCharts π) :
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
  intro M Ω₀ V Pπ R L P A hpair hpush hprojection H trace hdual E
    N K d c hc' hK hqc hp φ
  obtain ⟨k, hrec, hbij⟩ := dmTraceKernel_on_quasicoherent moduli π F hU hM hY Ω
    hpair hpush hprojection H trace hdual
  obtain ⟨a, ha⟩ := dmTraceKernel_canonical_family moduli π F hU hM hY Ω TY E
    hΩ hTY hc k hbij
  exact ⟨k, a, hrec N K d c hK hqc hp, ⟨ha⟩⟩

end HodgeAtoms.Stack
