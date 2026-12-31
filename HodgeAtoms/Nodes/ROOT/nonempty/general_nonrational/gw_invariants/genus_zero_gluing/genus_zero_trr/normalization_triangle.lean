module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import StacksFrontier.Algebra.Homology.DerivedCategory.TriangulatedFunctorShortExactHomology

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pretriangulated
open Opposite
open MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- For a finite locally free module `N` on a Deligne–Mumford stack `C` and a short exact
sequence `T` of small étale modules on `C`, tensoring `T` on the right with `N` stays short
exact, and its degree-zero triangle in the derived category of `C` is carried by the unbounded
derived direct image along a morphism `π : C → M` to a distinguished triangle in the derived
category of `M`. -/
theorem trrNormalizationTriangle
    {C M : StackInGroupoids.{0}}
    (hC : IsDeligneMumford C) (hM : IsDeligneMumford M)
    (π : StackInGroupoids.Hom C M)
    (T : ShortComplex (ModEt[C])) (hT : T.ShortExact)
    (N : ModEt[C]) (hN : SheafOfModules.isFiniteLocallyFree (Oet[C]) N) :
    let S := T.map (MonoidalCategory.tensorRight N)
    let F := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hC)
    ∃ hS : S.ShortExact,
      ∃ δ : F.obj ((DerivedCategory.singleFunctor _ 0).obj S.X₃) ⟶
        (F.obj ((DerivedCategory.singleFunctor _ 0).obj S.X₁))⟦(1 : ℤ)⟧,
        Triangle.mk (F.map ((DerivedCategory.singleFunctor _ 0).map S.f))
          (F.map ((DerivedCategory.singleFunctor _ 0).map S.g)) δ ∈ distTriang _ := by
  let S := T.map (MonoidalCategory.tensorRight N)
  let F := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hC)
  show ∃ hS : S.ShortExact,
      ∃ δ : F.obj ((DerivedCategory.singleFunctor _ 0).obj S.X₃) ⟶
        (F.obj ((DerivedCategory.singleFunctor _ 0).obj S.X₁))⟦(1 : ℤ)⟧,
        Triangle.mk (F.map ((DerivedCategory.singleFunctor _ 0).map S.f))
          (F.map ((DerivedCategory.singleFunctor _ 0).map S.g)) δ ∈ distTriang _
  obtain ⟨N', ⟨p1⟩, ⟨p2⟩⟩ := exists_exactPairings N hN
  letI : ExactPairing N' N := p1
  letI : ExactPairing N N' := p2
  have hS : S.ShortExact := tensorRight_shortExact (E := N) (E' := N') hT
  obtain ⟨hAdd, hDerived, hTri⟩ :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage_isTriangulated
      (inducedEtaleRingedToposMorphism π hM hC)
  letI := hAdd
  letI := hDerived
  letI : F.CommShift ℤ :=
    Functor.IsRightDerivedFunctor.commShift
      (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π hM hC)).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalRightDerived DerivedCategory.Q
        (HomologicalComplex.quasiIso (ModEt[C]) (ComplexShape.up ℤ)))
      (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π hM hC)).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
        (HomologicalComplex.quasiIso (ModEt[C]) (ComplexShape.up ℤ)))
      (HomologicalComplex.quasiIso (ModEt[C]) (ComplexShape.up ℤ)) ℤ
  haveI : F.IsTriangulated := ⟨fun T hT => hTri.map_distinguished T hT⟩
  refine ⟨hS, (F.mapTriangle.obj hS.singleTriangle).mor₃, ?_⟩
  have hdist :=
    Stacks.CategoryTheory.ShortComplex.ShortExact.mapTriangle_singleTriangle_distinguished F hS
  simpa only [Functor.mapTriangle_obj, Triangle.mk_mor₃,
    CategoryTheory.ShortComplex.ShortExact.singleTriangle_mor₁,
    CategoryTheory.ShortComplex.ShortExact.singleTriangle_mor₂] using hdist

end HodgeAtoms.Stack
