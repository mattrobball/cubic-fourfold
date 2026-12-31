module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- The conormal differential sends the class of the pullback of a function `s` to the pullback
of `d s`. -/
theorem IsDmConormalDifferential.app_dmConormalClass {F X Y : StackInGroupoids.{u}}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}
    {i : StackInGroupoids.Hom F X} {p : StackInGroupoids.Hom X Y}
    {d : dmConormalModule i hX hF ⟶ (dmModulePullback i hX hF).obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1}
    (h : IsDmConormalDifferential hF hX hY i p d)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (a : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op V))
    (s : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op W))
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V))
    (hx : dmConormalKernelInclusion i hX hF V x = dmConormalPulledBackFunction i hX hF a s) :
    d.val.app (op V) (dmConormalClass i hX hF V x) =
      dmEvaluateDirectImage i hX hF _ a
        (((dmModulePullbackAdj i hX hF).unit.app
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).1).val.app
            (op W)
          ((sheafDifferentialPair (inducedEtaleRingedToposMorphism p hY hX).structureMap).2.d s)) :=
  h W V a s x hx

end HodgeAtoms
