module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.sourceData
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.DerivedPullbackMonoidalKFlat
import StacksFrontier.Homology.MapHomologicalComplexMonoidalTensorator

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.SchemeEtaleZariski

universe u

section RingedSpace

open Stacks.Cohomology.DerivedPullbackTensor in
attribute [local instance] abelianModulesSheafTensor monoidalModules symmetricModules
  monoidalPreadditiveModules monoidalClosedModules hasTensorModules monoidalComplexes
  modulePullback_preservesAntidiagonalCoproducts liftMonoidal abelianStructureSheafRing

attribute [local instance] Stacks.SheafOfModules.Tensor.sheafTensor_additive
  Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive

/-- The comparison of total tensor complexes under module pullback, on the summands. -/
theorem pullbackComplex_mu_summand {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y)
    (A B : CochainComplex (Stacks.AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (p q n : ℤ) (h : p + q = n) :
    (Stacks.RingedSpace.comparisonNatTrans f).app (A.X p, B.X q) ≫
        HomologicalComplex.ιTensorObj
          (((Stacks.StacksDraft.KFlat.modulePullback f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj A)
          (((Stacks.StacksDraft.KFlat.modulePullback f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj B) p q n h ≫
        (Functor.LaxMonoidal.μ ((Stacks.StacksDraft.KFlat.modulePullback f).mapHomologicalComplex
          (ComplexShape.up ℤ)) A B).f n =
      (Stacks.StacksDraft.KFlat.modulePullback f).map (HomologicalComplex.ιTensorObj A B p q n h) := by
  refine (congrArg (_ ≫ ·) (Stacks.CategoryTheory.Functor.ι_mu_mapHomologicalComplex
    (Stacks.StacksDraft.KFlat.modulePullback f) A B p q n h)).trans ?_
  exact Functor.Monoidal.δ_μ_assoc (Stacks.StacksDraft.KFlat.modulePullback f) (A.X p) (B.X q) _

end RingedSpace

end HodgeAtoms.SchemeEtaleZariski

end
