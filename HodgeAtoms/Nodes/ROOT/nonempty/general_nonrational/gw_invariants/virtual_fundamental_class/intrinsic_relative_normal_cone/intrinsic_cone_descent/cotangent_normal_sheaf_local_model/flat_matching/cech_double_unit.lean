module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.double_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_quasicoherent_unit_iso_single
import Mathlib.CategoryTheory.Triangulated.Adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

local notation "SmallRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option quotPrecheck false in
local notation "TotalRing" X:arg hS:arg f:arg hf:arg a:arg =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2))

theorem relativeCechQuasicoherentDoubleUnitIso
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))]
    {M N : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))}
    (d : M ⟶ N)
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X)) M)
    (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X)) N) :
    let ε := relativeCotangentAugmentation hS f hf a hX
    let F := ringedToposTotalLeftPullback (SmallRing X) (TotalRing X hS f hf a) ε
    letI := _root_.Child1 ε
    let G := unboundedTotalDirectImage ε
    ∀ A : F ⊣ G, IsIso (A.unit.app (DerivedCategory.Q.obj
      ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)))) := by
  intro ε F G A
  obtain ⟨⟨hFCS, hFTri⟩, -, -⟩ :=
    CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures (SmallRing X)
      (TotalRing X hS f hf a) ε
  let : F.CommShift ℤ := hFCS
  let : F.IsTriangulated := hFTri
  let : G.CommShift ℤ := A.rightAdjointCommShift ℤ
  have : A.CommShift ℤ := A.commShift_of_leftAdjoint ℤ
  have : G.IsTriangulated := A.isTriangulated_rightAdjoint
  have : NatTrans.CommShift A.unit ℤ := Adjunction.CommShift.commShift_unit
  exact isIso_unit_cochainDouble A d
    (relativeCechQuasicoherentSingleUnitIso hS f hf a hX M hM A 0)
    (relativeCechQuasicoherentSingleUnitIso hS f hf a hX N hN A 0)

end HodgeAtoms.Stack
