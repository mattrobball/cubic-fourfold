module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.stable_map_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.recovered_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tangent_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tangent_pairing

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.qc_tests
public section
namespace HodgeAtoms
open CategoryTheory
/-- Invertible change of the source complex preserves the bijection on tests. -/
theorem seidelKernelTransport
    {C D X Z : Type*} [Category* C] [Category* D] [Category* X] [Category* Z]
    (L : C ⥤ D) (G : C ⥤ X) (R : D ⥤ Z) (F : X ⥤ Z)
    (bc : G ⋙ F ≅ L ⋙ R) {A : D} {E E' : C} (j : E' ≅ E) (k : A ⟶ L.obj E) (B : X)
    (h : Function.Bijective (fun x : G.obj E ⟶ B =>
      (R.map k ≫ bc.inv.app E) ≫ F.map x)) :
    Function.Bijective (fun x : G.obj E' ⟶ B =>
      (R.map (k ≫ L.map j.inv) ≫ bc.inv.app E') ≫ F.map x) := by
  let e : (G.obj E' ⟶ B) ≃ (G.obj E ⟶ B) := Iso.homCongr (G.mapIso j) (Iso.refl B)
  have he : ∀ x, e x = G.map j.inv ≫ x := fun x => by simp [e]
  suffices (fun x : G.obj E' ⟶ B => (R.map (k ≫ L.map j.inv) ≫ bc.inv.app E') ≫ F.map x) =
      (fun x : G.obj E ⟶ B => (R.map k ≫ bc.inv.app E) ≫ F.map x) ∘ e by
    rw [this]
    exact h.comp e.bijective
  funext x
  have nat : R.map (L.map j.inv) ≫ bc.inv.app E' = bc.inv.app E ≫ F.map (G.map j.inv) :=
    bc.inv.naturality j.inv
  simp only [Function.comp_apply, he, R.map_comp, F.map_comp, Category.assoc]
  rw [← Category.assoc (R.map (L.map j.inv)), nat, Category.assoc]

theorem seidelKernelRecovery
    {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    {A N : D} {E R K : C} (c : L.obj K ⟶ N) [IsIso c] (d : A ⟶ N)
    (e : R ≅ E) {φ : E ⟶ K} {ψ : R ⟶ K} (he : e.hom ≫ φ = ψ)
    (k : A ⟶ L.obj E) (hk : k ≫ L.map φ = d ≫ inv c) :
    (k ≫ L.map e.inv) ≫ L.map ψ ≫ c = d := by
  rw [← he, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, hk, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end HodgeAtoms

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


/-- Recovery and the bijection on all pulled-back quasicoherent module tests for the same kernel. -/
theorem stableMapTraceKernel_tests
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
    ∀ {tr : SchemeNodalTraceFamily.{0}} (_system : NodalTraceDescentSystem tr),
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
      ∀ (E' : Der[M]) (j : E' ≅ E) (ψ : E' ⟶ K), j.hom ≫ φ = ψ →
      ∃ k : A ⟶ L.obj E', k ≫ L.map ψ ≫ c = d ∧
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
            Function.Bijective (fun x : Lg.obj E' ⟶
                (DerivedCategory.singleFunctor (DifferentialStackModules X) (-i)).obj J =>
              (Lr.map k ≫ e.inv.app E') ≫ Lt.map x) := by
  intro S moduli M U π Y' Ω Pπ R L P A tr system H trace dual E N K d c hc' hK hqc hp φ E' j ψ he
  obtain ⟨k,hrec,hbij⟩ := dmTraceKernel_on_quasicoherent moduli (U := U) (Y' := Y')
    π F hU hM hY Ω
    (traceKernel_tangent_pairing Y hU hY hS F)
    (stableMapTraceKernel_pushforward Y n β p q hM hU hY hS h F hFull hc)
    (traceKernel_tangent_projection Y π hU hM hY hS F hc system) H trace dual
  refine ⟨k ≫ L.map j.inv, seidelKernelRecovery L c d j he k (hrec N K d c hK hqc hp), ?_⟩
  intro T g X hT Z hD r t e Lr Lt Lg J hJ i
  exact seidelKernelTransport L Lg Lr Lt e j k _ (hbij T g J hJ i)

end HodgeAtoms.Stack
