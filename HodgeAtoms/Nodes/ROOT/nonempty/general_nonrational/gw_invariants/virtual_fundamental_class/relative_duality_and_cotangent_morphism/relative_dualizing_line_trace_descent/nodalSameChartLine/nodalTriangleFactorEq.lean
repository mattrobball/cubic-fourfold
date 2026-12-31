module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api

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

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

theorem nodalTriangleFactorEq {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {hX : IsDeligneMumford X}
    (W : NodalSchemeChart f)
    (tC : StackInGroupoids.Hom (schemeStack W.curve) X)
    (cc : Cell(schemeStack W.curve, X;
      (schemeStackMap (𝟙 W.curve)).vcomp W.toCurve, tC))
    (ℓU : Cell(schemeStack W.curve, X;
      (schemeStackMap (𝟙 W.curve)).vcomp W.toCurve, W.toCurve))
    (κ : Cell(schemeStack W.curve, X; W.toCurve, tC))
    (hccEq : cc = ℓU ≪≫ κ) (ω : Mod[X]) :
    (dmEtaleDerivedTriangleComparison W.toCurve (schemeStackMap (𝟙 W.curve)) tC cc
        (DM[W.curve]) hX (DM[W.curve])).inv.app
        ((DerivedCategory.singleFunctor (Mod[X]) (-1)).obj ω) =
      (dmEtaleDerivedTwoMorphism hX (DM[W.curve]) κ).inv.app
          ((DerivedCategory.singleFunctor (Mod[X]) (-1)).obj ω) ≫
        (dmEtaleDerivedTriangleComparison W.toCurve (schemeStackMap (𝟙 W.curve))
          W.toCurve ℓU (DM[W.curve]) hX (DM[W.curve])).inv.app
          ((DerivedCategory.singleFunctor (Mod[X]) (-1)).obj ω) := by
  have hVert := (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec).2.2.1
    hX (DM[W.curve]) ℓU κ
  rw [← hccEq] at hVert
  have hEqT : dmEtaleDerivedTriangleComparison W.toCurve (schemeStackMap (𝟙 W.curve)) tC cc
        (DM[W.curve]) hX (DM[W.curve]) =
      dmEtaleDerivedTriangleComparison W.toCurve (schemeStackMap (𝟙 W.curve)) W.toCurve ℓU
        (DM[W.curve]) hX (DM[W.curve]) ≪≫ dmEtaleDerivedTwoMorphism hX (DM[W.curve]) κ := by
    rw [dmEtaleDerivedTriangleComparison_eq, dmEtaleDerivedTriangleComparison_eq,
      Iso.trans_assoc, hVert]
  have h := congrArg (fun α => α.inv.app
    ((DerivedCategory.singleFunctor (Mod[X]) (-1)).obj ω)) hEqT
  simpa using h

end HodgeAtoms
