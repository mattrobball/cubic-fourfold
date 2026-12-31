module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.ExistenceOnARingedSite
public import Mathlib.CategoryTheory.Limits.Indization.LocallySmall
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.KFlatInBothVariables
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalSheafTensor
import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.ProjectionFormulaQuasiCoherent
import StacksFrontier.CategoryTheory.Sites.Modules.ConstantModuleNakayama

public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry

universe u v

/-- The total tensor product of complexes for the monoidal structure on
modules over a sheaf of commutative rings whose tensor product is the
sheafified presheaf tensor product is isomorphic to the total tensor complex
of Stacks, Tag 06YU.  For a scheme this monoidal tensor product of module
sheaves is definitionally the project (TauCeti) tensor product, by `rfl` on
curried tensor functors. -/
@[blueprint "scheme_tensor_obj_tensor_complex_iso"]
theorem schemeTensorObjTensorComplexIso {C : Type v} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (K M : CochainComplex
      (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf R)) ℤ) :
    letI : MonoidalCategory
        (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf R)) :=
      Stacks.Root.SheafOfModules.monoidalCategory R
    Nonempty (HomologicalComplex.tensorObj K M ≅
      ((Stacks.SheafOfModules.Tensor.tensorComplex R).obj K).obj M) := by
  exact ⟨Stacks.CochainComplex.KFlatBifunctor.mapBifunctorIsoOfNatIso _ _
    (Stacks.SheafOfModules.sheafTensorNatIso R) K M⟩

end HodgeAtoms
