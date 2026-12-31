module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_tensor_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareUniqueness.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_trace_pair

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.resolved_image
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Functor.LaxMonoidal
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option cleanup.letToHave false
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option quotPrecheck false
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
attribute [local instance] CategoryTheory.Sheaf.pullback_symmetric_monoidal
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "F[" f "," hS "," hX "]" => unboundedTotalDirectImage (E[f,hS,hX])

open Functor.OplaxMonoidal
/-- Trace-compatible action on the shifted dualizing line induces
the contragredient action on a resolution of the paired image. -/
theorem bigJFixed_arm_trace_system {U M Y T : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom U M} {r : StackInGroupoids.Hom Y T}
    {k k₂ : StackInGroupoids.Hom Y U} {g g₂ : StackInGroupoids.Hom T M}
    (p : Square[Y.toSchPseudofunctor; k, r; π, g])
    (a : Square[Y.toSchPseudofunctor; k₂, r; π, g₂])
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hGU : IsDeligneMumford Y) (hGM : IsDeligneMumford T)
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    (A : Der[U]) {V : Der[M]}
    (e : V ≅ (unboundedTotalDirectImage E[π,hM,hU]).obj
      (A ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
        (system.descent π hU hM hc).data.line))
    (N : Der[U]) (b : A ⟶ complexDual N) :
    letI := derivedSheafMonoidalClosedData (structureSheafCommRing U.toSchPseudofunctor)
    letI := derivedSheafMonoidalClosedData (structureSheafCommRing M.toSchPseudofunctor)
    let K := K[k,hU,hGU]
    let K₂ := K[k₂,hU,hGU]
    let L := K[g,hM,hGM]
    let L₂ := K[g₂,hM,hGM]
    let R := F[π,hM,hU]
    let R' := F[r,hGM,hGU]
    let D := (system.descent π hU hM hc).data
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj D.line
    let Θ := e.hom ≫ R.map (b ▷ H) ≫ traceDualityMorphism
      (derivedPullbackDirectImageAdjunction _ _ E[π,hM,hU]).derivedAdj
      (traceEvalPair N H) (D.trace ≫ (etaleDerivedTensorUnitIso M).inv)
    ∀ (hp : hasAffineNodalSchemeCharts r)
      (α : K.obj A ⟶ K₂.obj A) (η : K.obj H ⟶ K₂.obj H)
      (w : K.obj (A ⊗ H) ⟶ K₂.obj (A ⊗ H))
      (z : L.obj (R.obj (A ⊗ H)) ⟶ L₂.obj (R.obj (A ⊗ H)))
      (v : L.obj V ⟶ L₂.obj V)
      (χ : K₂.obj N ≅ K.obj N) (s : L₂.obj (R.obj N) ⟶ L.obj (R.obj N)),
      η ≫ shiftedLinePullback E[k₂,hU,hGU] _ _ (system.lineBaseChange a hU hM hGU hGM hc hp).hom =
        shiftedLinePullback E[k,hU,hGU] _ _ (system.lineBaseChange p hU hM hGU hGM hc hp).hom →
      μ K A H ≫ w = (α ⊗ₘ η) ≫ μ K₂ A H →
      z ≫ nodalCartesianDerivedComparison a hU hM hGU hGM (A ⊗ H) =
        nodalCartesianDerivedComparison p hU hM hGU hGM (A ⊗ H) ≫ R'.map w →
      z ≫ L₂.map e.inv = L.map e.inv ≫ v →
      α ≫ K₂.map b ≫ dualPullback hU hGU k₂ N ≫ complexDualMap χ.inv =
        K.map b ≫ dualPullback hU hGU k N →
      s ≫ nodalCartesianDerivedComparison p hU hM hGU hGM N =
        nodalCartesianDerivedComparison a hU hM hGU hGM N ≫ R'.map χ.hom →
      v ≫ L₂.map Θ ≫ dualPullback hM hGM g₂ (R.obj N) =
        L.map Θ ≫ dualPullback hM hGM g (R.obj N) ≫ complexDualMap s := by
  intro K K₂ L L₂ R R' D H Θ hp α η w z v χ s hl hw hz he hb hs
  let l := shiftedLinePullback E[k,hU,hGU] _ _ (system.lineBaseChange p hU hM hGU hGM hc hp).hom
  let l₂ := shiftedLinePullback E[k₂,hU,hGU] _ _ (system.lineBaseChange a hU hM hGU hGM hc hp).hom
  have ht := @bigJFixed_arm_tensor_face (Der[U]) (Der[Y]) _ _ _ _ K K₂
    (pullback_symmetric_monoidal _ _ E[k,hU,hGU]).toMonoidal
    (pullback_symmetric_monoidal _ _ E[k₂,hU,hGU]).toMonoidal
    A H _ _ α η w _ _ l l₂ hw hb hl
  have t := bigJFixed_arm_trace_pair p a hU hM hGU hGM N H _ b D.trace
    (system.descent r hGU hGM hp).data.trace l l₂ χ w z s
    (by have ht := (system.traceBaseChange p hU hM hGU hGM hc hp).2; rw [nodalCartesianTraceBaseChange_def, Category.assoc] at ht; exact ht)
    (by have ht := (system.traceBaseChange a hU hM hGU hGM hc hp).2; rw [nodalCartesianTraceBaseChange_def, Category.assoc] at ht; exact ht)
    ht hz hs

  have he' : v ≫ L₂.map e.hom = L.map e.hom ≫ z := by
    have aux := congrArg (fun f => L.map e.hom ≫ f ≫ L₂.map e.hom) he

    simp only [Category.assoc, ← Functor.map_comp, e.inv_hom_id] at aux
    rw [← Category.assoc (L.map e.hom) (L.map e.inv), ← Functor.map_comp, e.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp] at aux
    exact aux.symm
  dsimp only [Θ]
  rw [Functor.map_comp, Functor.map_comp L, Category.assoc, ← Category.assoc, he', Category.assoc]
  exact (congrArg (L.map e.hom ≫ ·) t).trans (by simp only [Category.assoc]; rfl)
end HodgeAtoms.Stack
