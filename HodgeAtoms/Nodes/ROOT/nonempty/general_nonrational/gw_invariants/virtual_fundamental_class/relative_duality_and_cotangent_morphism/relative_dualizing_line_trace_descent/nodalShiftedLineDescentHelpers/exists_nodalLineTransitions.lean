module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalChartTransitionOnScheme_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalChartTransitionOnScheme_natural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalChartTransitionOnScheme_ofRefinement

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


/-- The scheme nodal lines admit compatible transitions on test schemes. -/
theorem exists_nodalLineTransitions
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S) :
    Nonempty (NodalLineTransitions f) := by
  refine ⟨⟨nodalChartTransitionOnScheme, ?_, nodalChartTransitionOnScheme_comp,
    nodalChartTransitionOnScheme_natural, fun r => nodalChartTransitionOnScheme_ofRefinement r⟩⟩
  intro U T k
  let e : Cell(schemeStack T, X; (schemeStackMap k).vcomp U.toCurve,
      (schemeStackMap k).vcomp U.toCurve) := Iso.refl _
  have h := nodalChartTransitionOnScheme_comp U U U T k k k e e
  have he : e ≪≫ e = e := by
    apply Iso.ext
    simp only [e, Iso.trans_hom, Iso.refl_hom, Category.id_comp]
  rw [he] at h
  exact (cancel_epi (nodalChartTransitionOnScheme U U T k k e).hom).mp
    (h.trans (Category.comp_id _).symm)

end HodgeAtoms
