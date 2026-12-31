module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalRightUnitPasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalChartLineEqOfSameFamily

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁ w

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

theorem nodalChartLineIdentity {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {tr : SchemeNodalTraceFamily.{u}} (D : NodalTraceDescent f hX hS tr)
    (W : NodalSchemeChart f)
    (outer : Square[(schemeStack W.curve).toSchPseudofunctor;
      W.toCurve.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor),
      schemeStackMap W.family; f, W.toBase.vcomp (Pseudofunctor.StrongTrans.id S.toSchPseudofunctor)])
    (h : (cartesianSquareCell outer).hom =
      Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        ((Pseudofunctor.StrongTrans.leftUnitor f).hom ≫
          (Pseudofunctor.StrongTrans.rightUnitor f).inv) (cartesianSquareCell W.cartesian).hom) :
    (etaleModuleTwoIso (Pseudofunctor.StrongTrans.rightUnitor W.toCurve) hX
        (DM[W.curve])).hom.app D.data.line ≫ (D.data.chart W).line.hom =
      (D.data.chart ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve,
        W.toBase.vcomp (Pseudofunctor.StrongTrans.id S.toSchPseudofunctor),
        W.toCurve.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor),
        W.family, W.prestable, outer⟩).line.hom := by
  let U : NodalSchemeChart f := ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve,
    W.toBase.vcomp (Pseudofunctor.StrongTrans.id S.toSchPseudofunctor),
    W.toCurve.vcomp (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor),
    W.family, W.prestable, outer⟩
  have hc := nodalChartLineEqOfSameFamily D U W.toBase W.toCurve W.cartesian
    (Pseudofunctor.StrongTrans.rightUnitor W.toBase)
    (Pseudofunctor.StrongTrans.rightUnitor W.toCurve)
  dsimp only [U] at hc
  apply hc
  apply Iso.ext
  simp only [Iso.trans_hom, h]
  exact nodalRightUnitPasting (B := SchPseudofunctor.{u}) (x := W.toCurve)
    (t := W.toBase) (f := f) (q := schemeStackMap W.family) (cartesianSquareCell W.cartesian).hom

end HodgeAtoms
