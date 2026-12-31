module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSameChartLine.nodalSquarePastingChange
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
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

theorem nodalChartLineTwoCell {X S Y T : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {p : StackInGroupoids.Hom Y T}
    {k k' : StackInGroupoids.Hom Y X} {g g' : StackInGroupoids.Hom T S}
    {hX : IsDeligneMumford X} {hS : IsDeligneMumford S}
    {tr : SchemeNodalTraceFamily.{u}} (D : NodalTraceDescent f hX hS tr)
    (W : NodalSchemeChart p)
    (sq : Square[Y.toSchPseudofunctor; k, p; f, g])
    (sq' : Square[Y.toSchPseudofunctor; k', p; f, g'])
    (γ : Cell(T,S;g,g')) (κ : Cell(Y,X;k,k'))
    (h : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) κ f ≪≫ cartesianSquareCell sq' =
      cartesianSquareCell sq ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) p γ)
    (U : Square[(schemeStack W.curve).toSchPseudofunctor;
      W.toCurve.vcomp k, schemeStackMap W.family; f, W.toBase.vcomp g])
    (V : Square[(schemeStack W.curve).toSchPseudofunctor;
      W.toCurve.vcomp k', schemeStackMap W.family; f, W.toBase.vcomp g'])
    (hu : (cartesianSquareCell U).hom =
      Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq).hom (cartesianSquareCell W.cartesian).hom)
    (hv : (cartesianSquareCell V).hom =
      Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq').hom (cartesianSquareCell W.cartesian).hom) :
    (etaleModuleTwoIso (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.toCurve κ)
        hX (DM[W.curve])).hom.app D.data.line ≫
      (D.data.chart ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve,
        W.toBase.vcomp g', W.toCurve.vcomp k', W.family, W.prestable, V⟩).line.hom =
      (D.data.chart ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve,
        W.toBase.vcomp g, W.toCurve.vcomp k, W.family, W.prestable, U⟩).line.hom := by
  let A : NodalSchemeChart f := ⟨W.base, W.baseCompact, W.baseQuasiSeparated, W.curve,
    W.toBase.vcomp g, W.toCurve.vcomp k, W.family, W.prestable, U⟩
  have hc := nodalChartLineEqOfSameFamily D A (W.toBase.vcomp g') (W.toCurve.vcomp k') V
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.toBase γ)
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.toCurve κ)
  dsimp only [A] at hc
  apply hc
  apply Iso.ext
  simp only [Iso.trans_hom, hu, hv]
  exact nodalSquarePastingChange (B := SchPseudofunctor.{u}) (x := W.toCurve)
    (t := W.toBase) (f := f) (q := schemeStackMap W.family) (p := p)
    (cartesianSquareCell sq).hom (cartesianSquareCell sq').hom (cartesianSquareCell W.cartesian).hom
    κ.hom γ.hom (congrArg Iso.hom h)

end HodgeAtoms
