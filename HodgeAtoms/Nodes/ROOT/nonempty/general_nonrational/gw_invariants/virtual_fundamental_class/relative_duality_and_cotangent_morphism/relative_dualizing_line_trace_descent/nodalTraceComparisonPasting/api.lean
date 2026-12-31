module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineOnCompositeChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineOnCompositeChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- The composite-chart line morphism is the line homomorphism of the nodal scheme chart
built from the chart `V` and the outer square. -/
theorem NodalTraceDescent.lineOnCompositeChart_eq
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {a : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {p : StackInGroupoids.Hom Y T}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {tr : SchemeNodalTraceFamily.{u}} (D : NodalTraceDescent f hX hS tr)
    (V : NodalSchemeChart p)
    (outer : Square[(schemeStack V.curve).toSchPseudofunctor;
      V.toCurve.vcomp k, schemeStackMap V.family; f, V.toBase.vcomp a]) :
    D.lineOnCompositeChart V outer =
      (D.data.chart ⟨V.base, V.baseCompact, V.baseQuasiSeparated, V.curve,
        V.toBase.vcomp a, V.toCurve.vcomp k, V.family, V.prestable, outer⟩).line.hom := by
  rfl

unseal dmModulePullback in
/-- Associativity of the étale module composition comparisons as an isomorphism of functors. -/
theorem etaleModuleCompIso_assoc
    {X Y Z W₀ : StackInGroupoids.{u}} {k : StackInGroupoids.Hom Y X}
    {l : StackInGroupoids.Hom Z Y} {r : StackInGroupoids.Hom W₀ Z}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W₀) :
    etaleModuleCompIso k (r.vcomp l) hX hY hW ≪≫
        Functor.isoWhiskerLeft _ (etaleModuleCompIso l r hY hZ hW) ≪≫
        (Functor.associator _ _ _).symm =
      etaleModuleTwoIso (Pseudofunctor.StrongTrans.associator r l k) hX hW ≪≫
        etaleModuleCompIso (l.vcomp k) r hX hZ hW ≪≫
        Functor.isoWhiskerRight (etaleModuleCompIso k l hX hY hZ) _ := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Iso.symm_hom, Functor.associator_inv_app, Category.comp_id]
  have h := HodgeAtoms.Stack.etalePullbackCompIso_assoc
    (X := X) (Y := Y) (Z := Z) (W := W₀)
    (hX := hX) (hY := hY) (hZ := hZ) (hW := hW)
    (t := k) (r := l) (q := r) M
  rw [HodgeAtoms.etalePullbackTwoIso_eq] at h
  dsimp only [HodgeAtoms.Stack.etalePullback] at h
  rw [HodgeAtoms.etaleModuleTwoIso_eq]
  exact h

end HodgeAtoms
