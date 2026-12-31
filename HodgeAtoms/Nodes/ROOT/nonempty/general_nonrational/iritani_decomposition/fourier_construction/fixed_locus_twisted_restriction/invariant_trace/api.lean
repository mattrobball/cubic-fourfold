module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.resolved_image
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.resolved_image
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Functor.LaxMonoidal
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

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

/-- Restrict the marked source descent to a fixed family with a trivial
action on the curve. The base change map intertwines its translation
with the coefficient translation on the curve. -/
theorem bigJFixed_invariant_trace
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
    {Z W : StackInGroupoids.{0}}
    (hZ₀ : IsDeligneMumford Z) (hW₀ : IsDeligneMumford W)
    {i : StackInGroupoids.Hom Z GU} {j : StackInGroupoids.Hom W GM}
    {r : StackInGroupoids.Hom Z W} (hr : hasAffineNodalSchemeCharts r)
    {kOuter : StackInGroupoids.Hom Z U} {gOuter : StackInGroupoids.Hom W M}
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; m.onProduct, j])
    (outer : Square[Z.toSchPseudofunctor; kOuter, r; π, gOuter])
    (curveCell : Cell[Z,U;i.vcomp prU,kOuter])
    (baseCell : Cell[W,M;j.vcomp prM,gOuter])
    (hcoh : IsNodalSquarePaste sq.projection sq₂ outer curveCell baseCell)
    (curveCell₂ : Cell[Z,U;i.vcomp actU.smul,kOuter])
    (baseCell₂ : Cell[W,M;j.vcomp actM.smul,gOuter])
    (hcoh₂ : IsNodalSquarePaste sq.action sq₂ outer curveCell₂ baseCell₂) :
    IsTraceTranslation (k := prU) (g := prM) (k₂ := actU.smul) (g₂ := actM.smul)
      (i := i) (j := j) outer curveCell baseCell curveCell₂ baseCell₂ hU hM hGU hGM hZ₀ hW₀
      (A := A) (H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj
        (system.descent π hU hM hc).data.line) e dA.descentIso.hom dV.descentIso.hom := by
  unfold IsResolvedCotangentImage at resolved
  refine resolved.elim fun dE hh => hh.2.elim fun hp hh₂ => hh₂.elim fun η hh₃ => hh₃.elim fun w hw => ?_
  refine bigJFixed_trace_translation (X := U) (S := M) (Y := GU) (T := GM) (Z := Z) (W := W)
    (k := prU) (g := prM) (k₂ := actU.smul) (g₂ := actM.smul)
    (i := i) (j := j) (r := r) (q := m.onProduct) (f := π)
    (gOuter := gOuter) (kOuter := kOuter)
    sq.projection sq₂ outer curveCell baseCell hcoh
    sq.action curveCell₂ baseCell₂ hcoh₂ system hU hM hGU hGM hZ₀ hW₀ hc hp hr
    A dA.descentIso.hom η.hom w.hom dE.descentIso.hom e dV.descentIso.hom hw.1 hw.2.1 hw.2.2
    ((isEquivariantDerivedHom_iff ..).mp hh.1).symm

end HodgeAtoms
