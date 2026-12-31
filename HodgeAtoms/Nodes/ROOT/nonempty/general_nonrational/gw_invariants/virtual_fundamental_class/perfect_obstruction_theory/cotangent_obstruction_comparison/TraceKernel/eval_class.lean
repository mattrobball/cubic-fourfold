module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.recovered_family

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

/-- Contract a pulled-back class against a prescribed morphism on the curve.
No invertibility or choice of obstruction-group equivalences is needed. -/
def dmTraceKernelClass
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
    (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli)
    (J : DifferentialStackModules (schemeStack T.left)) (i : ℤ)
    (x : dmExtGroup hM (schemeStack_isDeligneMumford T.left) g.left E J i) :
    dmCohomGroup hY (schemeStack_isDeligneMumford T.left)
      (dmStackFibreProduct_isDeligneMumford π g.left hU hM (schemeStack_isDeligneMumford T.left))
      ((TauCeti.Stack.twoFiberProduct.fst π g.left).vcomp F)
      (TauCeti.Stack.twoFiberProduct.snd π g.left) TY J i := by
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
  let B := (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i)).obj J
  letI : ExactPairing V (Lr.obj A) :=
    pair T g
  change 𝟙_ Der[D] ⟶ (DerivedCategory.singleFunctor (DifferentialStackModules D) (-i)).obj
    (dmModulePullbackObj hY hD (r.vcomp F) TY ⊗ dmModulePullbackObj hT hD t J)
  exact tensorLeftHomEquiv (𝟙_ Der[D]) V (Lr.obj A) (Lt.obj B)
    ((ρ_ (Lr.obj A)).hom ≫ (Lr.map k ≫ e.inv.app E) ≫ Lt.map x) ≫ ((c T g i).app J).hom

/-- Recovery lets one evaluate on the cotangent object instead of the obstruction complex. -/
theorem IsTraceKernelFamily.precomp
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
    (a : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU hY E TY)
    (h : IsTraceKernelFamily moduli π F hU hM hY Ω TY E hΩ hTY hc k a)
    {K : Der[moduli.X]} (φ : E ⟶ K)
    (s : (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
      (dmModulePullbackObj hY hU F Ω) ⟶ (dmStackDerivedPullback π hM hU).obj K)
    (hk : k ≫ (dmStackDerivedPullback π hM hU).map φ = s)
    (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli)
    (J : DifferentialStackModules (schemeStack T.left)) (hJ : J.IsQuasicoherent) (i : ℤ)
    (x : dmExtGroup hM (schemeStack_isDeligneMumford T.left) g.left K J i) :
    a.equivAt T g J hJ i
      ((dmStackDerivedPullback g.left hM (schemeStack_isDeligneMumford T.left)).map φ ≫ x) =
      dmTraceKernelClass moduli π F hU hM hY Ω TY K hΩ hTY hc s T g J i x := by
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
  let B := (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i)).obj J
  letI : ExactPairing V (Lr.obj A) :=
    pair T g
  have hn : Lr.map ((dmStackDerivedPullback π hM hU).map φ) ≫ e.inv.app K =
      e.inv.app E ≫ Lt.map (Lg.map φ) := e.inv.naturality φ
  have eq : (Lr.map k ≫ e.inv.app E) ≫ Lt.map (Lg.map φ ≫ x) =
      (Lr.map s ≫ e.inv.app K) ≫ Lt.map x := by
    rw [← hk, Lr.map_comp, Lt.map_comp, Category.assoc, Category.assoc,
      ← Category.assoc (e.inv.app E), ← hn]
    simp only [Category.assoc]
  let W := (DerivedCategory.singleFunctor (DifferentialStackModules D) (-i)).obj
    (dmModulePullbackObj hY hD (r.vcomp F) TY ⊗ dmModulePullbackObj hT hD t J)
  let ev : (Lr.obj A ⟶ Lt.obj B) → (𝟙_ Der[D] ⟶ W) := fun z =>
    tensorLeftHomEquiv (𝟙_ Der[D]) V (Lr.obj A) (Lt.obj B) ((ρ_ (Lr.obj A)).hom ≫ z) ≫
      ((c T g i).app J).hom
  have hf : a.equivAt T g J hJ i (Lg.map φ ≫ x) =
      ev ((Lr.map k ≫ e.inv.app E) ≫ Lt.map (Lg.map φ ≫ x)) :=
    h.formula T g J hJ i (Lg.map φ ≫ x)
  exact hf.trans (congrArg ev eq)

end HodgeAtoms.Stack
