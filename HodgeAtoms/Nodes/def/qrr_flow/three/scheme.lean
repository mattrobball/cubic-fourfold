module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.three.powers
public import HodgeAtoms.Nodes.«def».qrr_flow.three.chart
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

/-- A chart compatible with projection gives an arrow over the ground scheme. -/
theorem qrrFlowChartOver {K : Type} [Field K] {Z T : Over (Spec (.of K))}
    (f : Z ⟶ T) (P : StackOver (Spec (.of K)))
    (p : StackOver.Hom P ⟨schemeStack T.left, schemeStackMap T.hom⟩)
    (q : StackInGroupoids.Hom (schemeStack Z.left) P.X)
    (hq : q.vcomp p.left = schemeStackMap f.left) :
    q.vcomp P.toBase = schemeStackMap Z.hom := by
  have hw : p.left.vcomp (schemeStackMap T.hom) = P.toBase := Over.w p
  erw [← hw, ← strongTrans_vcomp_assoc, hq, ← schemeStackMap_comp_eq, Over.w f]

/-- Compute raw Segre powers in scheme Chow using the twisting line on
a presentation by a scheme over the same base. -/
theorem qrrFlowSchemePowers {K : Type} [Field K] {Z T : Over (Spec (.of K))}
    [IsLocallyNoetherian Z.left] [IsLocallyNoetherian T.left]
    [hZft : LocallyOfFiniteType Z.hom] [hTft : LocallyOfFiniteType T.hom]
    (f : Z ⟶ T) [IsProper f.left] :
    let X : StackOver (Spec (.of K)) := ⟨schemeStack Z.left, schemeStackMap Z.hom⟩
    let Y : StackOver (Spec (.of K)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
    ∀ (hX : DM X) (hY : DM Y) (E : StackFiniteLocallyFreeModule Y.X)
      (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r)
      (_ : 1 ≤ r) (m : ℤ) (x : rationalChowGroup Y.X m),
    let F := stackFiniteLocallyFree_toEtale E
    let hF := stackFiniteLocallyFree_toEtale_hasRank hY.1 E r hr
    let P := stackProjectiveBundleStack Y hY.1 F hF
    let p := stackProjectiveBundleProj Y hY.1 F hF
    let B := (stackTautologicalLineSubbundle Y hY.1 E hr).twisting
    ∀ (q : StackInGroupoids.Hom X.X P.X) (_ : q.IsFiberwiseEquiv)
        (_ : q.vcomp p.left = schemeStackMap f.left),
    letI : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
    letI : T.left.Over (Spec (.of K)) := ⟨T.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hZft
    letI : LocallyOfFiniteType (T.left ↘ Spec (.of K)) := hTft
    letI : f.left.IsOver (Spec (.of K)) := ⟨Over.w f⟩
    ∀ (_ : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q B))),
    ∃ y : rationalChowGroup X.X (m + (r : ℤ) - 1), ∀ j : ℕ,
      let k := m + (r : ℤ) - 1 - (j : ℤ)
      LinearMap.lTensor ℚ (chowGroupSchemeStackHom K T.left k).toIntLinearMap
          ((segreOperationsDMStacks Y hY E r hr).1 j m x) =
        LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map K f.left).toIntLinearMap
          (LinearMap.lTensor ℚ (chowGroupSchemeStackHom K Z.left k).toIntLinearMap
            (firstChernChowOperationIter X hX
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q B))
              j (m + (r : ℤ) - 1) y)) := by
  intro X Y hX hY E r hr hr' m x F hF P p B q hq hqp hi
  let q' : StackOver.Hom X P := Over.homMk q (qrrFlowChartOver f P p q hqp)
  let hP : DM P := ⟨stackProjectiveBundle_isDeligneMumford hY.1 _ _,
    HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 _ _,
    stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F hF⟩
  have hq' := (equiv_isProper_flat_pureDimensionZero hX hP q' hq).1
  have hp : IsProperMorphismDMStacks hP hY p := stackProjectiveBundle_isProper hY F hF
  let g : StackOver.Hom X Y := CategoryStruct.comp (X := X.toOver) (Y := P.toOver)
    (Z := Y.toOver) q' p
  have hg : IsProperMorphismDMStacks hX hY g := dmStackProperComposition hX hP hY q' p hq' hp
  obtain ⟨y, hy⟩ := qrrFlowSegreChart hX hY E r hr hr' m x q' hq g hg rfl hi
  refine ⟨y, fun j => ?_⟩
  rw [hy j]
  exact chowGroupSchemeStackHom_properPushforward K Z T f _ hX hY g hqp hg _
end HodgeAtoms.Stack
