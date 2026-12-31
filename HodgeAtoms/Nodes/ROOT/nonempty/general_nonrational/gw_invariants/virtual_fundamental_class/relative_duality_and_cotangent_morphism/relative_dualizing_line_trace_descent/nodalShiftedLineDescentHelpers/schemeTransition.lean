module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.commonCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.transitionPullback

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


variable {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}

/-- A common pullback with a comparison on all scheme points. -/
def nodalCommonPullbackOfCell (U V : NodalSchemeChart f)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve)) :
    {D : NodalCommonPullbackData U V T k_U k_V //
      ∀ (R : Scheme.{u}) (q : R ⟶ D.curve),
        nodalChartRelated U V (baseCellOfCurveCell U V k_U k_V e)
          (q ≫ D.proj) (q ≫ D.toU) (q ≫ D.toV)} := by
  apply Classical.choice
  obtain ⟨C, p, u, v, σ, su, sv, hu, hv, hp, h⟩ := exists_nodalCommonCurve U V k_U k_V e
  exact ⟨⟨⟨C, p, u, v, su, sv, σ, hu, hv, hp⟩, h⟩⟩

/-- Compare scheme nodal lines along a chosen common curve via its section. -/
def nodalChartTransitionOnScheme (U V : NodalSchemeChart f)
    (T : Scheme.{u}) (k_U : T ⟶ U.curve) (k_V : T ⟶ V.curve)
    (e : Cell(schemeStack T, X; (schemeStackMap k_U).vcomp U.toCurve,
      (schemeStackMap k_V).vcomp V.toCurve)) :
    (P(E[schemeStackMap k_U, DM[U.curve], DM[T]])).obj U.etaleLine ≅
      (P(E[schemeStackMap k_V, DM[V.curve], DM[T]])).obj V.etaleLine :=
  transitionOfCommonPullback (nodalCommonPullbackOfCell U V T k_U k_V e).val

end HodgeAtoms
