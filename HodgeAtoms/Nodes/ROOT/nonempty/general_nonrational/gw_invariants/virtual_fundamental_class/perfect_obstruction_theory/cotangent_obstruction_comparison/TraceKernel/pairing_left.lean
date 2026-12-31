module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent.trianglePullbackCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false


local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open Functor.LaxMonoidal Functor.OplaxMonoidal

local notation "S₀[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_test_pairing_left"]
theorem dmTraceKernel_test_pairing_left
    {Y P P₁ : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hP : IsDeligneMumford P) (hP₁ : IsDeligneMumford P₁)
    (f : StackInGroupoids.Hom P Y) (f₁ : StackInGroupoids.Hom P₁ Y)
    (v : StackInGroupoids.Hom P₁ P) (ef : Cell(P₁, Y; v.vcomp f, f₁))
    (TY : DifferentialStackModules Y) :
    let φ := inducedEtaleRingedToposMorphism v hP hP₁
    let W := dmModulePullbackObj hY hP f TY
    let α := (etaleModuleCompIso f v hY hP hP₁).inv.app TY ≫
      (etaleModuleTwoIso ef hY hP₁).hom.app TY
    let σ := (dmDerivedPullbackCompIso f v hY hP hP₁).symm ≪≫ dmEtaleDerivedTwoMorphism hY hP₁ ef
    (dmStackDerivedPullback v hP hP₁).map (ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism f hY hP) 0 TY) ≫
      ringedToposSinglePullbackComparison φ 0 W ≫ (S₀[P₁]).map α =
    σ.hom.app ((S₀[Y]).obj TY) ≫ ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism f₁ hY hP₁) 0 TY := by
  have h := dmEtaleTriangle_singlePullbackComparison f v f₁ ef hP hY hP₁ TY
  rw [dmEtaleDerivedTriangleComparison_eq,
    dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2 hY hP hP₁ f v] at h
  exact h.symm

end HodgeAtoms.Stack
