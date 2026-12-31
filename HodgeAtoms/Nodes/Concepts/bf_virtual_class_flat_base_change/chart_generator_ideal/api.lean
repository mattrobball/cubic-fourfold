module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

theorem chartUnit_doubleAdjunction {C D E : Type*} [Category C] [Category D] [Category E]
    {F : C ⥤ D} {G : D ⥤ C} {L : D ⥤ E} {R : E ⥤ D}
    (a : F ⊣ G) (b : L ⊣ R) {M : C} {X : D} {Y : E} (i : M ⟶ G.obj X)
    (e : X ⟶ R.obj Y) :
    a.homEquiv M _ (b.homEquiv _ _ (𝟙 (L.obj (F.obj M)))) ≫
        G.map (R.map (L.map (F.map i) ≫ L.map (a.counit.app X) ≫ (b.homEquiv X Y).symm e)) =
      i ≫ G.map e := by
  rw [← a.homEquiv_naturality_right, ← b.homEquiv_naturality_right, Category.id_comp,
    b.homEquiv_naturality_left, b.homEquiv_naturality_left]
  change (a.homEquiv M (R.obj Y)) (F.map i ≫ a.counit.app X ≫ (b.homEquiv X Y)
    ((b.homEquiv X Y).symm e)) = _
  rw [Equiv.apply_symm_apply,
    a.homEquiv_naturality_left, a.homEquiv_naturality_right, a.homEquiv_unit,
    a.right_triangle_components, Category.id_comp]

end HodgeAtoms.Stack
