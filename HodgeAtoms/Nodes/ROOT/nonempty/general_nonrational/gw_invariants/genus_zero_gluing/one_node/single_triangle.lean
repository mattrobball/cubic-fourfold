module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent.trianglePullbackCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data.dmTriangleApi.api

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory TauCeti.AlgebraicGeometry DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M
local notation "tri(" hX "," hY "," hZ "," a "," b "," α "," M ")" =>
  Iso.hom (dmModulePullbackCompIso hX hY hZ a b M).symm ≫ (dmModulePullbackTwoIso hX hZ α M).hom

/-- For a module in degree `0`, the comparison of its derived pullback with its pullback is compatible
with a triangle of maps. -/
theorem singlePullback_triangle {N M Y : StackInGroupoids.{0}} (hN : IsDeligneMumford N)
    (hM : IsDeligneMumford M) (hY : IsDeligneMumford Y) (g : StackInGroupoids.Hom N M)
    (t : StackInGroupoids.Hom M Y) {u : StackInGroupoids.Hom N Y} (eps : Cell(N, Y; g.vcomp t, u))
    (Ω : DifferentialStackModules Y) :
    (dmStackDerivedPullback g hM hN).map single(t,hY,hM,0,Ω) ≫
        single(g,hM,hN,0,(dmModulePullbackObj hY hM t Ω)) ≫
          (deg(N,0)).map tri(hY,hM,hN,t,g,eps,Ω) =
      ((dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN eps).hom.app
          ((deg(Y,0)).obj Ω) ≫ single(u,hY,hN,0,Ω) := by
  have hχ : dmEtaleDerivedTriangleComparison t g u eps hM hY hN =
      (dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN eps := by
    rw [dmEtaleDerivedTriangleComparison_eq]
    have hcomp := dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2
      hY hM hN t g
    rw [hcomp]
  have h := dmEtaleTriangle_singlePullbackComparison t g u eps hM hY hN Ω
  have htri : tri(hY,hM,hN,t,g,eps,Ω) =
      ((HodgeAtoms.etaleModuleCompIso t g hY hM hN).symm ≪≫
        HodgeAtoms.etaleModuleTwoIso eps hY hN).hom.app Ω := by
    rw [dmModulePullbackCompIso_eq, dmModulePullbackTwoIso_eq]
    rfl
  rw [hχ] at h
  rw [htri]
  exact h.symm

end HodgeAtoms.Stack
