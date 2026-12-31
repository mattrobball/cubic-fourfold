module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.stable_map_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.dm_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
import TauCeti.CategoryTheory.Monoidal.Rigid.Functor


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


/-- Global pairings and base change give the kernel bijection simultaneously on all tests. -/
theorem dmTraceKernel_bijective_of_pairings
    {S : Scheme.{0}} (moduli : StackOver S) {U : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford moduli.X)
    (A V B' : Der[U]) (E Z : Der[moduli.X]) :
    let M := moduli.X
    let Pπ := inducedEtaleRingedToposMorphism π hM hU
    let L := dmStackDerivedPullback π hM hU
    let a := (derivedPullbackDirectImageAdjunction (Ret[M]) (Ret[U]) Pπ).derivedAdj
    let W := (unboundedTotalDirectImage Pπ).obj V
    letI := derivedSheafMonoidalClosedData (Ret[U])
    letI := derivedSheafMonoidalClosedData (Ret[M])
    letI : L.Braided := pullback_symmetric_monoidal _ _ Pπ
    ∀ [ExactPairing B' V] [ExactPairing Z W]
      (b : A ⟶ (ihom V).obj (𝟙_ Der[U])) [IsIso b]
      (l : E ⟶ (ihom W).obj (𝟙_ Der[M])) [IsIso l]
      [IsIso (monoidalInternalDualComparison L W)],
      (∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
        let hX := schemeStack_isDeligneMumford T.left
        let hD := dmStackFibreProduct_isDeligneMumford π g.left hU hM hX
        IsIso ((dmDerivedBaseChangeComparison π g.left hU hM hX hD).app V)) →
      let k : A ⟶ L.obj E := b ≫ (MonoidalClosed.pre (a.counit.app V)).app _ ≫
        inv (monoidalInternalDualComparison L W) ≫ L.map (inv l)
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
  intro M Pπ L a W pairV pairW b ib l il hχ hbc k
  let closedU := derivedSheafMonoidalClosedData (Ret[U])
  let closedM := derivedSheafMonoidalClosedData (Ret[M])
  let braided : L.Braided := pullback_symmetric_monoidal _ _ Pπ
  intro T g X hX D hD r t e Lr Lt Lg J hp
  let closedX := derivedSheafMonoidalClosedData (Ret[X])
  let G : Der[M] ⥤ Der[X] := Lg
  let br : G.Braided := pullback_symmetric_monoidal _ _
    (inducedEtaleRingedToposMorphism g.left hM hX)
  let pZ := G.mapExactPairing Z W
  have hG := monoidalInternalDualComparison_isIso G W Z
  have ht : IsIso ((dmDerivedBaseChangeComparison π g.left hU hM hX hD).app V) := hbc T g
  have hk : k ≫ L.map l ≫ monoidalInternalDualComparison L W =
      b ≫ (MonoidalClosed.pre (a.counit.app V)).app (𝟙_ Der[U]) := by
    dsimp only [k]
    rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc (L.map (inv l)),
      ← L.map_comp, IsIso.inv_hom_id, L.map_id, Category.id_comp, IsIso.inv_hom_id, Category.comp_id]
  exact @dmTraceKernel_bijective U M X π g.left hU hM hX hD E A V B' pairV J
    b ib l il k hk (G.obj Z) pZ hG ht hp

end HodgeAtoms.Stack
