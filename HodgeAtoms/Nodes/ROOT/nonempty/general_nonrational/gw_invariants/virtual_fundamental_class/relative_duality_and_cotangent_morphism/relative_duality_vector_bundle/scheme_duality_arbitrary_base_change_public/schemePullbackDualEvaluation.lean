module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemePullbackDualComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemePullbackDualComparison.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false


/-- The evaluation of a sheaf against its dual is compatible with pullback and the comparison of
duals. -/
theorem schemePullbackDualComparison_evaluation {C C' : Scheme.{0}} (g : C' ⟶ C)
    (V : C.Modules) [V.IsQuasicoherent] :
    Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) V (SheafOfModules.dual V) ≫
        (𝟙 _ ⊗ₘ schemePullbackDualComparison g V) ≫
          (ihom.ev ((Scheme.Modules.pullback g).obj V)).app (𝟙_ C'.Modules) =
      (Scheme.Modules.pullback g).map ((ihom.ev V).app (𝟙_ C.Modules)) ≫
        (Scheme.Modules.pullbackObjUnitIso g).hom := by
  have h1 : ((Scheme.Modules.pullback g).obj V) ◁ schemePullbackDualComparison g V ≫
      (ihom.ev ((Scheme.Modules.pullback g).obj V)).app (𝟙_ C'.Modules) =
      Functor.LaxMonoidal.μ (Scheme.Modules.pullback g) V ((ihom V).obj (𝟙_ C.Modules)) ≫
        (Scheme.Modules.pullback g).map ((ihom.ev V).app (𝟙_ C.Modules)) ≫
          (Scheme.Modules.pullbackObjUnitIso g).hom := by
    refine (uncurry_eq (schemePullbackDualComparison g V)).symm.trans ?_
    rw [schemePullbackDualComparison_def, uncurry_natural_right,
      Functor.uncurry_ihomComparison, Category.assoc]
  rw [id_tensorHom]
  exact (congrArg (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) V
    (SheafOfModules.dual V) ≫ ·) h1).trans (Functor.Monoidal.δ_μ_assoc _ _ _ _)

end HodgeAtoms
