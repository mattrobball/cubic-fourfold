module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
import StacksFrontier.Homology.TotalComplexTransport
import StacksFrontier.CategoryTheory.Sites.Modules.SliceRestrictionColimits
import StacksFrontier.Homology.DerivedCategory.ZeroDifferentialCoproduct

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- On a small site with a sheaf of commutative rings `R`, for an object `U` and two cochain
complexes `P`, `P'` of `R`-modules, the restriction to the slice over `U` of the degree `i`
cohomology sheaf of the total tensor complex `P ⊗ P'` (computed in the derived category) is
isomorphic to the degree `i` homology of the total tensor complex of the termwise restrictions
of `P` and `P'` to the slice. -/
@[blueprint "def.stack_layer.users.relative_duality.tensor_preserves_qcoh_slice_restriction"]
theorem tensorHomologyOverIso (R : Sheaf J CommRingCat.{u}) (U : C)
    (P P' : CochainComplex (SheafOfModules (ringCatSheaf R)) ℤ) (i : ℤ) :
    Nonempty ((((HomologicalComplexUpToQuasiIso.homologyFunctor
        (C := SheafOfModules (ringCatSheaf R)) (c := ComplexShape.up ℤ) i).obj
        (DerivedCategory.Q.obj
          ((((curriedTensor (SheafOfModules (ringCatSheaf R))).map₂CochainComplex).obj P).obj
            P'))).over U) ≅
      ((((curriedTensor (SheafOfModules (ringCatSheaf (R.over U)))).map₂CochainComplex).obj
        (((SheafOfModules.overFunctor (ringCatSheaf R) U).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P)).obj
        (((SheafOfModules.overFunctor (ringCatSheaf R) U).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P')).homology i) := by
  let A := SheafOfModules (ringCatSheaf R)
  let B := SheafOfModules (ringCatSheaf (R.over U))
  let F : A ⥤ B := SheafOfModules.overFunctor.{u} (ringCatSheaf R) U
  have : PreservesFiniteLimits F :=
    (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
  have : PreservesFiniteColimits F :=
    (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  let _ : F.Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _
      (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  let _ : F.Monoidal := SheafOfModules.overFunctorMonoidal R U
  have : PreservesColimitsOfSize.{u, u} F :=
    Stacks.SheafOfModules.preservesColimits_overFunctor_of_small (ringCatSheaf R) U
  have : ∀ n : ℤ, PreservesColimitsOfShape
      (Discrete ↑((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n})) F :=
    fun _ => Stacks.CategoryTheory.Limits.preservesColimitsOfShape_discrete_shrink F _
  let c := ComplexShape.up ℤ
  let T : CochainComplex A ℤ :=
    (((curriedTensor A).map₂CochainComplex).obj P).obj P'
  let eDer : ((HomologicalComplexUpToQuasiIso.homologyFunctor A c i).obj
      (DerivedCategory.Q.obj T)).over U ≅ (T.homology i).over U :=
    F.mapIso ((HomologicalComplexUpToQuasiIso.homologyFunctorFactors A c i).app T)
  have eHom : (T.homology i).over U ≅
      (((F.mapHomologicalComplex c).obj T).homology i) :=
    ((T.sc i).mapHomologyIso F).symm
  have eTot : (((F.mapHomologicalComplex c).obj T).homology i) ≅
      ((((curriedTensor B).map₂CochainComplex).obj
          ((F.mapHomologicalComplex c).obj P)).obj
        ((F.mapHomologicalComplex c).obj P')).homology i :=
    (homologyFunctor B c i).mapIso
      (Stacks.CategoryTheory.Functor.mapBifunctorTotalIso (curriedTensor A) (curriedTensor B) F F F
        (fun M N => (Functor.Monoidal.μIso F M N).symm) c c c
        (fun {a a'} f b => by
          simpa only [Iso.symm_hom, Functor.Monoidal.μIso_inv, curriedTensor_map_app] using
            (Functor.OplaxMonoidal.δ_natural_left F f b).symm)
        (fun a {b b'} g => by
          simpa only [Iso.symm_hom, Functor.Monoidal.μIso_inv, curriedTensor_obj_map] using
            (Functor.OplaxMonoidal.δ_natural_right F a g).symm)
        P P')
  exact ⟨eDer ≪≫ eHom ≪≫ eTot⟩

end HodgeAtoms.Stack
