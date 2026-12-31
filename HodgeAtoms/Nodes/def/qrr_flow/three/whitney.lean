module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.three.push
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_eq
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_chern_character.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.whitney_transport
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_nonempty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.nodal_universal
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsExactness
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposPullbackLowerShriek

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
attribute [local irreducible] Sheaf.modulePullback
set_option backward.isDefEq.respectTransparency false

/-- Transport an exact sequence of modules through the structure ring comparison. -/
theorem qrrFlowZero_restrict (X : StackInGroupoids.{0}) (S : ShortComplex (ModEt[X]))
    (hS : S.ShortExact) (A B C : StackFiniteLocallyFreeModule X) :
    let F := SheafOfModules.restrictScalars.{1} (structureSheafComparison X).hom
    ∀ (_ : F.obj (stackFiniteLocallyFree_toEtale A) ≅ S.X₁)
      (_ : F.obj (stackFiniteLocallyFree_toEtale B) ≅ S.X₂)
      (_ : F.obj (stackFiniteLocallyFree_toEtale C) ≅ S.X₃),
    ∃ (f : stackFiniteLocallyFree_toEtale A ⟶ stackFiniteLocallyFree_toEtale B)
      (g : stackFiniteLocallyFree_toEtale B ⟶ stackFiniteLocallyFree_toEtale C)
      (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact := by
  intro F eA eB eC
  have : F.IsEquivalence := Stacks.SheafOfModules.isEquivalence_restrictScalars _
  obtain ⟨a, b, z, hz⟩ := HodgeAtoms.exists_shortExact_of_iso hS eA eB eC
  let f := F.preimage a
  let g := F.preimage b
  have hf : F.map f = a := F.map_preimage _
  have hg : F.map g = b := F.map_preimage _
  have w : f ≫ g = 0 := F.map_injective (by rw [F.map_comp, hf, hg, z, F.map_zero])
  refine ⟨f, g, w, Stacks.SheafOfModules.ChangeOfRings.shortExact_of_shortExact_map_restrictScalars
    (structureSheafComparison X).hom (S := ShortComplex.mk f g w) ?_⟩
  let iso : ShortComplex.mk a b z ≅ (ShortComplex.mk f g w).map F :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by change 𝟙 _ ≫ F.map f = a ≫ 𝟙 _; rw [hf, Category.id_comp, Category.comp_id])
    (by change 𝟙 _ ≫ F.map g = b ≫ 𝟙 _; rw [hg, Category.id_comp, Category.comp_id])
  exact ShortComplex.shortExact_of_iso iso hz

/-- In degree zero the index character is the Chow character of any Cartesian
realization of the bundle pulled back by evaluation. -/
theorem qrrFlowZero_character (Y : SmoothProjectiveComplexVariety) (n : ℕ) (i : Fin n)
    (V : ModEt[schemeStack Y.scheme])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) V)
    (E : StackFiniteLocallyFreeModule (stableMapDMRealization Y n 0).X)
    (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r) :
    let M := stableMapDMRealization Y n 0
    let hM := stableMapDMRealization_dm Y n 0
    let ev : StackInGroupoids.Hom M.X (schemeStack Y.scheme) :=
      (evaluationProductMorphism Y n 0).left ≫
        schemeStackMap (Limits.WidePullback.π (fun _ : Fin n => Y.over.hom) i)
    let φ := inducedEtaleRingedToposMorphism ev (schemeStack_isDeligneMumford Y.scheme) hM.1
    ∀ (_ : (SheafOfModules.restrictScalars (structureSheafComparison M.X).hom).obj
        (stackFiniteLocallyFree_toEtale E) ≅ (Sheaf.modulePullback _ _ φ).obj V) (k : ℕ) (m : ℤ),
      stableMapIndexChernCharacter n 0 V hV k m = (dmStackChernCharacter M hM).1 E r hr k m := by
  intro M hM ev φ e k m
  obtain ⟨U, hc⟩ := exists_stableMapUniversalCurve_nodal Y n 0
  obtain ⟨R⟩ := stableMapIndexResolution_nonempty U hM.1 V hV
  let P := Sheaf.modulePullback.{1} _ _ φ
  have : P.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  let S := ShortComplex.mk R.a R.b R.w
  have hs : (S.map P).ShortExact :=
    modulePullback_shortExact_of_finiteLocallyFree _ _ φ S R.shortExact hV
      R.finiteLocallyFree_A R.finiteLocallyFree_B
  obtain ⟨f, g, w, hex⟩ := qrrFlowZero_restrict M.X (S.map P) hs E R.EA R.EB e
    (R.represents_A.some ≪≫ (qrrFlowZero_pushPull Y n U hc i R.A R.finiteLocallyFree_A).some)
    (R.represents_B.some ≪≫ (qrrFlowZero_pushPull Y n U hc i R.B R.finiteLocallyFree_B).some)
  have heq := ((chernOperations_whitney M hM).2 E R.EA R.EB r R.rankA R.rankB
    hr R.rank_A R.rank_B f g w hex).2 k m
  rw [stableMapIndexChernCharacter_eq U V hV R, StableMapIndexResolution.chernCharacter_def,
    heq, add_sub_cancel_right]

end HodgeAtoms.Stack
