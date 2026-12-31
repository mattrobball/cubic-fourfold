module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_total
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
public import HodgeAtoms.Nodes.«def».scheme_grr.line_operator
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.NonconstantRankRelations

import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_line
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».qrr_flow.three.scheme
import HodgeAtoms.Nodes.«def».qrr_flow.three.native.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.separated_of_stack_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.quasi_compact_of_stack_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.line_twist_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.dual_map_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.TensorHomAdjunction
import Hironaka.Scheme.ProjectiveBundle.Proper

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFree IsFiniteLocallyFreeOfRank)
open scoped TensorProduct MonoidalCategory
namespace HodgeAtoms
open Stack
local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
set_option quotPrecheck false in
local notation "CS[" s "]" => DirectSum ℤ (fun j : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ s j)

set_option backward.isDefEq.respectTransparency false

/-- Dualizing the tautological inclusion gives a quotient onto the twisting line. -/
theorem qrrFlowGRRScheme_pointQuotient (Y : StackOver B₀)
    (hY : IsDeligneMumford Y.X) (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ x t, (F.pullback x).rank t = ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    let τ := stackTautologicalLineSubbundle Y hY F hF
    let π := stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
    ∃ q : (ihom ((stackFiniteLocallyFree_pullback π.left F).pullback y).obj).obj
        (𝟙_ y.base.Modules) ⟶ (τ.twisting.pullback y).obj, Epi q := by
  intro τ π
  erw [τ.twisting_pullback_eq, τ.line_eq, tautologicalLineModule_pullback Y hY F hF y,
    stackFiniteLocallyFree_pullback_proj_pullback Y hY F hF π.left rfl F y]
  exact ⟨(projTautDualMap Y hY F hF y).hom, projTautDualMap_epi Y hY F hF y⟩

/-- Identify the source of the quotient at the chart identity by base change. -/
theorem qrrFlowGRRScheme_chartQuotient {X Z : Over B₀} (f : X ⟶ Z)
    (hZ : IsDeligneMumford (schemeOverStack Z).X)
    (E : StackFiniteLocallyFreeModule (schemeOverStack Z).X) {r : ℕ}
    (hr : ∀ x t, (E.pullback x).rank t = r) (N : Z.left.Modules)
    (e : Nonempty ((E.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ N)) :
    let A := stackFiniteLocallyFree_toEtale E
    let hA := stackFiniteLocallyFree_toEtale_hasRank hZ E r hr
    let π := stackProjectiveBundleProj (schemeOverStack Z) hZ A hA
    ∀ (q : StackInGroupoids.Hom (schemeStack X.left)
      (stackProjectiveBundleStack (schemeOverStack Z) hZ A hA).X)
      (_ : q.vcomp π.left = schemeStackMap f.left),
    let B := stackFiniteLocallyFree_pullback q
      (stackTautologicalLineSubbundle (schemeOverStack Z) hZ E hr).twisting
    ∃ p : (ihom ((Scheme.Modules.pullback f.left).obj N)).obj (𝟙_ X.left.Modules) ⟶
      (B.pullback ⟨X.left, ⟨⟨𝟙 X.left⟩⟩⟩).obj, Epi p := by
  intro A hA π q hq B
  let z : (schemeStack X.left).toSchPseudofunctor.CoGrothendieck := ⟨X.left, ⟨⟨𝟙 X.left⟩⟩⟩
  let y := (Pseudofunctor.CoGrothendieck.map q).obj z
  obtain ⟨p, hp⟩ := qrrFlowGRRScheme_pointQuotient (schemeOverStack Z) hZ E hr y
  obtain ⟨eX⟩ := qrrFlowModelBaseChange f.left E N e.some
  have he : (stackFiniteLocallyFree_pullback π.left E).pullback y =
      (stackFiniteLocallyFree_pullback (schemeStackMap f.left) E).pullback z := by
    rw [← hq]
    exact (stackFiniteLocallyFree_pullback_pullback π.left E y).trans
      (stackFiniteLocallyFree_pullback_pullback (q.vcomp π.left) E z).symm
  let j := eqToIso (congrArg (fun V : FiniteLocallyFreeSheaf X.left => V.obj) he) ≪≫ eX
  let i := (Stacks.CategoryTheory.MonoidalClosed.preIso j).app (𝟙_ X.left.Modules)
  dsimp only [B]
  rw [stackFiniteLocallyFree_pullback_pullback]
  exact ⟨i.hom ≫ p, epi_comp _ _⟩

/-- The comparison with scheme Chow carries every iterate to a power of the line cap. -/
theorem qrrFlowGRRScheme_iter (X : Over B₀) [IsLocallyNoetherian X.left]
    [LocallyOfFiniteType X.hom] (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (B : StackFiniteLocallyFreeModule (schemeOverStack X).X)
    (hB : ∀ x t, (B.pullback x).rank t = 1)
    (hi : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (schemeOverStack X).X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale B))
    (L : X.left.Modules) [IsFiniteLocallyFree.{0,0,0} L]
    (e : Nonempty ((B.pullback ⟨X.left, ⟨⟨𝟙 X.left⟩⟩⟩).obj ≅ L))
    (k : ℤ) (y : rationalChowGroup (schemeOverStack X).X k) (j : ℕ) :
    qrrFlowGRRScheme X X.hom rfl (DirectSum.lof ℚ ℤ _ (k - (j : ℤ))
      (firstChernChowOperationIter (schemeOverStack X) hX (stackFiniteLocallyFree_toEtale B) j k y)) =
      (SchemeGRR.lineCap C₀ X.hom L ^ j)
        (qrrFlowGRRScheme X X.hom rfl (DirectSum.lof ℚ ℤ _ k y)) := by
  rw [firstChernChowOperationIter_lof (schemeOverStack X) hX _ (qrrFlowGRRLineTotal hX _ hi)
    (qrrFlowGRRLineTotal_lof hX _ hi)]
  induction j with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      qrrFlowGRRScheme_line X X.hom rfl hX _ hi B hB ⟨Iso.refl _⟩ L e, ih]


/-- The raw Segre powers of a bundle over a scheme stack come from powers
of one quotient line on a proper scheme above it, acting on a common lift. -/
theorem qrrFlowGRRScheme_rawPowers (Z : Over B₀) [IsLocallyNoetherian Z.left]
    [LocallyOfFiniteType Z.hom] (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
    (E : StackFiniteLocallyFreeModule (schemeOverStack Z).X) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hr' : 1 ≤ r) (N : Z.left.Modules)
    (e : Nonempty ((E.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ N))
    (m : ℤ) (x : rationalChowGroup (schemeOverStack Z).X m) :
    ∃ (X : Over B₀) (_ : IsLocallyNoetherian X.left) (_ : LocallyOfFiniteType X.hom)
    (f : X ⟶ Z) (_ : IsProper f.left) (L : X.left.Modules) (_ : IsFiniteLocallyFree.{0,0,0} L)
    (hL : IsFiniteLocallyFreeOfRank.{0,0,0} L 1)
    (q : (ihom ((Scheme.Modules.pullback f.left).obj N)).obj (𝟙_ X.left.Modules) ⟶ L)
    (_ : Epi q) (y : CS[X.hom]), ∀ j : ℕ,
      qrrFlowGRRScheme Z Z.hom rfl (DirectSum.lof ℚ ℤ _ (m + (r : ℤ) - 1 - (j : ℤ))
        ((segreOperationsDMStacks (schemeOverStack Z) hZ E r hr).1 j m x)) =
        Stacks.Chow.rationalProperChowPushforward C₀ X.hom Z.hom (f := f.left) (Over.w f)
          ((SchemeGRR.lineCap C₀ X.hom L ^ j) y) := by
  let Y := schemeOverStack Z
  let A := stackFiniteLocallyFree_toEtale E
  have hA := stackFiniteLocallyFree_toEtale_hasRank hZ.1 E r hr
  let a := Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor
  let M := (projectiveBundleTestModule hZ.1 A hA a).dual
  let D : SheafOfModules Z.left.ringCatSheaf := M.obj
  have hloc : D.IsLocallyFree := M.property.1
  let : M.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
  let : M.obj.IsFinitePresentation := M.property.2
  let X : Over B₀ := Over.mk (M.obj.projectiveBundleπ ≫ Z.hom)
  let f : X ⟶ Z := Over.homMk M.obj.projectiveBundleπ rfl
  have : IsProper f.left := Scheme.Modules.isProper_projectiveBundleπ M.obj
  have : IsSeparated Z.hom := schemeStack_isSeparated_of_isSeparatedStack Z hZ.2.1
  have : QuasiCompact Z.hom := schemeStack_quasiCompact_of_isFiniteTypeStack Z hZ.2.2
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian f.left
  have : LocallyOfFiniteType X.hom := by rw [← Over.w f]; infer_instance
  have : IsSeparated X.hom := by rw [← Over.w f]; infer_instance
  have : QuasiCompact X.hom := by rw [← Over.w f]; infer_instance
  have hX : IsSeparatedDMFiniteType (schemeOverStack X) := schemeStackOver_dm_ft X
  obtain ⟨q, hq, hqp⟩ := qrrFlowProjectiveChart Z hZ.1 A hA
  let τ := stackTautologicalLineSubbundle Y hZ.1 E hr
  let B := stackFiniteLocallyFree_pullback q τ.twisting
  have hB : ∀ u t, (B.pullback u).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank q τ.twisting 1 τ.twisting_rank_eq
  have hi := etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank hX.1 B 1 hB)
  let L := (B.pullback ⟨X.left, ⟨⟨𝟙 X.left⟩⟩⟩).obj
  have hL : IsFiniteLocallyFreeOfRank.{0,0,0} L 1 :=
    isFiniteLocallyFreeOfRank_of_forall_rank_eq (B.pullback ⟨X.left, ⟨⟨𝟙 X.left⟩⟩⟩) 1 (hB _)
  have : IsFiniteLocallyFree.{0,0,0} L := hL.isFiniteLocallyFree
  obtain ⟨u, hu⟩ := qrrFlowGRRScheme_chartQuotient f hZ.1 E hr N e q hqp
  let P := stackProjectiveBundleStack Y hZ.1 A hA
  let p := stackProjectiveBundleProj Y hZ.1 A hA
  let q' : StackOver.Hom (schemeOverStack X) P := Over.homMk q (qrrFlowChartOver f P p q hqp)
  have hP : IsSeparatedDMFiniteType P := ⟨stackProjectiveBundle_isDeligneMumford hZ.1 _ _,
    stackProjectiveBundle_isSeparated hZ.1 hZ.2.1 _ _,
    stackProjectiveBundle_isFiniteType hZ.1 hZ.2.2 A hA⟩
  have hq' := (equiv_isProper_flat_pureDimensionZero hX hP q' hq).1
  have hp : IsProperMorphismDMStacks hP hZ p := stackProjectiveBundle_isProper hZ A hA
  let g : StackOver.Hom (schemeOverStack X) Y :=
    CategoryStruct.comp (X := (schemeOverStack X).toOver) (Y := P.toOver) (Z := Y.toOver) q' p
  have hg : IsProperMorphismDMStacks hX hZ g := dmStackProperComposition hX hP hZ q' p hq' hp
  obtain ⟨y, hy⟩ := qrrFlowSegreChart hX hZ E r hr hr' m x q' hq g hg rfl hi
  refine ⟨X, inferInstance, inferInstance, f, inferInstance, L, inferInstance, hL, u, hu,
    qrrFlowGRRScheme X X.hom rfl (DirectSum.lof ℚ ℤ _ _ y), fun j => ?_⟩
  rw [hy j, ← qrrFlowGRRPush_lof hX hZ g hg, qrrFlowGRRScheme_push X.hom rfl Z.hom rfl
    f.left (Over.w f) hX hZ g hqp hg]
  exact congrArg _ (qrrFlowGRRScheme_iter X hX B hB hi L ⟨Iso.refl _⟩ _ y j)

end HodgeAtoms
