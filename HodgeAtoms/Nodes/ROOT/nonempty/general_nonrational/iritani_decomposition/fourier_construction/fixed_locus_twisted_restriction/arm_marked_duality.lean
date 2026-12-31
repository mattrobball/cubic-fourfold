module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_trace_descent.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_theta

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
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {U M : StackInGroupoids.{0}}
    {u₀ : StackInGroupoids.Hom U (schemeStack S)}
    {m₀ : StackInGroupoids.Hom M (schemeStack S)}
variable {π : StackInGroupoids.Hom U M}
variable {actU : DmStackGroupAction (G := G) U u₀}
variable {actM : DmStackGroupAction (G := G) M m₀}
variable (m : EquivariantDmStackMorphism U M u₀ m₀ π actU actM)

variable (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
variable (hGU : IsDeligneMumford (groupSchemeActionProduct G ⟨U, u₀⟩).X)
variable (hGM : IsDeligneMumford (groupSchemeActionProduct G ⟨M, m₀⟩).X)
variable (sq : DmActionCartesianSquares (C := ⟨U, u₀⟩) (M := ⟨M, m₀⟩) m)
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option quotPrecheck false
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
attribute [local instance] CategoryTheory.Sheaf.pullback_symmetric_monoidal
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "prU" => (groupSchemeActionProjectionPseudofunctor G ⟨U, u₀⟩ : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨U, u₀⟩).X U)
local notation "prM" => (groupSchemeActionProjectionPseudofunctor G ⟨M, m₀⟩ : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨M, m₀⟩).X M)
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "F[" f "," hS "," hX "]" => unboundedTotalDirectImage (E[f,hS,hX])

open Functor.OplaxMonoidal
local notation "GU" => (groupSchemeActionProduct G ⟨U, u₀⟩).X
local notation "GM" => (groupSchemeActionProduct G ⟨M, m₀⟩).X

/-- The marked duality used for evaluation intertwines the relative action
at the chosen point with the dual section operator on the actual pulled curve. -/
theorem bigJFixed_arm_marked_duality
    (hZ : IsDeligneMumford (tripDom (G := G) u₀))
    (hW : IsDeligneMumford (tripDom (G := G) m₀))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    (A : Der[U])
    (dA : EquivariantActionGroupoidDescent S G hU actU A
      hGU (smallEtaleHasDerivedCategory _) hZ (smallEtaleHasDerivedCategory _))
    {V : Der[M]}
    (e : V ≅ (unboundedTotalDirectImage E[π,hM,hU]).obj
      (A ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
        (system.descent π hU hM hc).data.line))
    (dV : EquivariantActionGroupoidDescent S G hM actM V
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (resolved : IsResolvedCotangentImage (U := U) (M := M) (π := π) (actU := actU) (actM := actM)
      m hU hM hGU hGM sq hZ hW system hc A dA e dV)
    (N : Der[U]) (b : A ⟶ complexDual N) :
    letI := derivedSheafMonoidalClosedData (structureSheafCommRing U.toSchPseudofunctor)
    letI := derivedSheafMonoidalClosedData (structureSheafCommRing M.toSchPseudofunctor)
    let K := K[prU,hU,hGU]
    let K₂ := K[actU.smul,hU,hGU]
    let L := dmStackDerivedPullback prM hM hGM
    let L₂ := dmStackDerivedPullback actM.smul hM hGM
    let R := F[π,hM,hU]
    let R' := F[m.onProduct,hGM,hGU]
    let D := (system.descent π hU hM hc).data
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj D.line
    let Θ₀ := e.hom ≫ R.map (b ▷ H) ≫ traceDualityMorphism
      (derivedPullbackDirectImageAdjunction _ _ E[π,hM,hU]).derivedAdj
      (traceEvalPair N H) (D.trace ≫ (etaleDerivedTensorUnitIso M).inv)
    ∀ (χ : K₂.obj N ≅ K.obj N) (s : L₂.obj (R.obj N) ⟶ L.obj (R.obj N)),
      dA.descentIso.hom ≫ K₂.map b ≫ dualPullback hU hGU actU.smul N ≫ complexDualMap χ.inv =
        K.map b ≫ dualPullback hU hGU prU N →
      s ≫ nodalCartesianDerivedComparison sq.projection hU hM hGU hGM N =
        nodalCartesianDerivedComparison sq.action hU hM hGU hGM N ≫ R'.map χ.hom →
      ∀ (Θ : V ≅ complexDual (R.obj N)), Θ.hom = Θ₀ →
      ∀ {W : StackInGroupoids.{0}} (hW₀ : IsDeligneMumford W)
        (j : StackInGroupoids.Hom W GM) (τ : StackInGroupoids.Hom W M)
        (ep : Cell[W,M;j.vcomp prM,τ]) (ea : Cell[W,M;j.vcomp actM.smul,τ]),
      let P := dmStackDerivedPullback τ hM hW₀
      let J := dmStackDerivedPullback j hGM hW₀
      let l := dmEtaleDerivedTriangleComparison (X := GM) («S» := M) (T := W) prM j τ ep hGM hM hW₀
      let r := dmEtaleDerivedTriangleComparison (X := GM) («S» := M) (T := W) actM.smul j τ ea hGM hM hW₀
      ∀ {Z : Der[W]} (i : P.obj (complexDual (R.obj N)) ≅ complexDual Z)
        (y : P.obj (R.obj N) ⟶ Z) [IsIso y],
        i.hom = dualPullback hM hW₀ τ (R.obj N) ≫ complexDualMap (inv y) →
        ∀ (t : Z ⟶ Z), (r.inv.app (R.obj N) ≫ J.map s ≫ l.hom.app (R.obj N)) ≫ y = y ≫ t →
        (l.inv.app V ≫ J.map dV.descentIso.hom ≫ r.hom.app V) ≫ (P.mapIso Θ ≪≫ i).hom =
          (P.mapIso Θ ≪≫ i).hom ≫ complexDualMap t := by
  intro K K₂ L L₂ R R' D H Θ₀ χ s hb hs Θ hΘ W hW₀ j τ ep ea P J l r Z i y hy hi t ht
  have h := bigJFixed_arm_trace_descent m hU hM hGU hGM sq hZ hW system hc A dA e dV resolved N b χ s hb hs
  refine bigJFixed_arm_theta hM hGM hW₀ prM actM.smul j τ ep ea Θ
    dV.descentIso.hom s ?_ i (inv y) hi t ?_
  · rw [hΘ]
    exact h
  · have u := congrArg (fun f => inv y ≫ f ≫ inv y) ht
    simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id, IsIso.inv_hom_id_assoc] at u
    exact u
end HodgeAtoms.Stack
