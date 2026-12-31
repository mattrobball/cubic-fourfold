module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_flat.api

public section

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms

unseal dmModulePullback in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the adjoint of a map `θ : i^*N ⟶ Q` on a section `x` of `N` at a point of the
inverse image is applying `θ` to the pullback of `x` at that point. -/
theorem dmEvaluateDirectImage_transpose {F X : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (Q : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)))
    (θ : (dmModulePullback i hX hF).obj N ⟶ Q)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (a : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op V)) (x : N.val.obj (op W)) :
    dmEvaluateDirectImage i hX hF Q a
        (((dmModulePullbackAdj i hX hF).homEquiv N Q θ).val.app (op W) x) =
      θ.val.app (op V) (dmEvaluateDirectImage i hX hF _ a
        (((dmModulePullbackAdj i hX hF).unit.app N).val.app (op W) x)) := by
  have h (Q' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)))
      (θ' : (dmModulePullback i hX hF).obj N ⟶ Q') :=
    modulePullbackPointValue_of_evaluation (inducedEtaleRingedToposMorphism i hX hF)
      N Q' θ' a x (dmModulePullbackAdj i hX hF) (dmModulePullbackAdj_heq i hX hF)
      (dmEvaluateDirectImage i hX hF Q' a) (dmEvaluateDirectImage_eq i hX hF Q' a)
  have hu := h _ (𝟙 ((dmModulePullback i hX hF).obj N))
  have he := (dmModulePullbackAdj i hX hF).homEquiv_id N
  exact (h Q θ).trans (congrArg (θ.val.app (op V)) (hu.symm.trans
    (congrArg (fun m => dmEvaluateDirectImage i hX hF _ a (m.val.app (op W) x)) he)))

end HodgeAtoms
