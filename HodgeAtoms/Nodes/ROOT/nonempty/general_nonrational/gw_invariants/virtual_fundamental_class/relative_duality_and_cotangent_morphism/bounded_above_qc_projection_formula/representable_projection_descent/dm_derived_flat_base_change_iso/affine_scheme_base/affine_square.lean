module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_square_mate
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.single_mate
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.iso_from_heart
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.flat_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.affine_space_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.derived_direct_image_bound_from_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_direct_image_preserves_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

/-!
# Derived base change for a square of stacks with affine vertical maps and flat horizontal maps
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

attribute [local instance] _root_.Child1 smallEtaleHasDerivedCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "R(" X ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

local notation "Φ(" h ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism h hX hY

/-- Pullback and direct image of modules along a morphism of stacks are additive. -/
theorem modulePullback_moduleDirectImage_additive {Y Y' : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom Y' Y) (hY : IsDeligneMumford Y) (hY' : IsDeligneMumford Y') :
    (Sheaf.modulePullback.{u + 1} _ _ Φ(h, hY, hY')).Additive ∧
      (moduleDirectImage Φ(h, hY, hY')).Additive := by
  have h1 : (Sheaf.modulePullback.{u + 1} _ _ Φ(h, hY, hY')).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ Φ(h, hY, hY')).choose
  haveI := h1
  exact ⟨h1, (modulePullbackDirectImageAdjunction _ _ Φ(h, hY, hY')).right_adjoint_additive⟩

/-- For a square of Deligne--Mumford stacks whose vertical maps are represented by affine schemes
and whose horizontal maps are flat, the derived base change map is invertible at every complex with
quasi-coherent cohomology as soon as the base change map of modules is invertible at every
quasi-coherent module. -/
theorem isIso_derivedSquareMate_of_affine
    {X S W P : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (a : StackInGroupoids.Hom W S)
    (p : StackInGroupoids.Hom P X) (q : StackInGroupoids.Hom P W)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hW : IsDeligneMumford W)
    (hP : IsDeligneMumford P)
    {aq fp : RingedToposMorphism R(S) R(P)}
    (c₁ : RingedToposMorphism.Iso aq
      (RingedToposMorphism.comp Φ(a, hS, hW) Φ(q, hW, hP)))
    (c₂ : RingedToposMorphism.Iso fp
      (RingedToposMorphism.comp Φ(f, hS, hX) Φ(p, hX, hP)))
    (d : RingedToposMorphism.Iso fp aq)
    (hf : IsRepresentableWith affineOverTest.{u} f)
    (hq : IsRepresentableWith affineOverTest.{u} q)
    (hp : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) p)
    (ha : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) a)
    (hm : ∀ M : SheafOfModules.{u + 1} (O(X)), M.IsQuasicoherent →
      IsIso ((modulePullbackSquareMate Φ(f, hS, hX) Φ(p, hX, hP) Φ(a, hS, hW) Φ(q, hW, hP)
        c₁ c₂ d).app M))
    (A : DerivedCategory (SheafOfModules.{u + 1} (O(X))))
    (hA : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj A).IsQuasicoherent) :
    IsIso ((mateEquiv (derivedPullbackDirectImageAdjunction _ _ Φ(f, hS, hX)).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ Φ(q, hW, hP)).derivedAdj
      (totalPullbackSquareIso Φ(f, hS, hX) Φ(p, hX, hP) Φ(a, hS, hW) Φ(q, hW, hP)
        c₁ c₂ d).hom).app A) := by
  have hpex := representableFlat_modulePullback_exact p hX hP hp
  have haex := representableFlat_modulePullback_exact a hS hW ha
  haveI := hpex.1
  haveI := hpex.2
  haveI := haex.1
  haveI := haex.2
  have := (modulePullback_moduleDirectImage_additive f hS hX).1
  have := (modulePullback_moduleDirectImage_additive f hS hX).2
  have := (modulePullback_moduleDirectImage_additive q hW hP).1
  have := (modulePullback_moduleDirectImage_additive q hW hP).2
  have := (modulePullback_moduleDirectImage_additive p hX hP).1
  have := (modulePullback_moduleDirectImage_additive a hS hW).1
  let Lp := ringedToposTotalLeftPullback.{u + 1} _ _ Φ(p, hX, hP)
  let La := ringedToposTotalLeftPullback.{u + 1} _ _ Φ(a, hS, hW)
  let Rf := unboundedTotalDirectImage Φ(f, hS, hX)
  let Rq := unboundedTotalDirectImage Φ(q, hW, hP)
  let α : Rf ⋙ La ⟶ Lp ⋙ Rq :=
    (mateEquiv (derivedPullbackDirectImageAdjunction _ _ Φ(f, hS, hX)).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ Φ(q, hW, hP)).derivedAdj
      (totalPullbackSquareIso Φ(f, hS, hX) Φ(p, hX, hP) Φ(a, hS, hW) Φ(q, hW, hP)
        c₁ c₂ d).hom).natTrans
  change IsIso (α.app A)
  -- shifts and triangles
  obtain ⟨⟨hpshift, hptri⟩, hple, -⟩ :=
    Sheaf.ringedToposTotalLeftPullback_structures _ _ Φ(p, hX, hP)
  obtain ⟨⟨hashift, hatri⟩, hale, -⟩ :=
    Sheaf.ringedToposTotalLeftPullback_structures _ _ Φ(a, hS, hW)
  letI : Lp.CommShift ℤ := hpshift
  haveI : Lp.IsTriangulated := hptri
  letI : La.CommShift ℤ := hashift
  haveI : La.IsTriangulated := hatri
  have shifts {Y Y' : StackInGroupoids.{u}} (h : StackInGroupoids.Hom Y' Y)
      (hY : IsDeligneMumford Y) (hY' : IsDeligneMumford Y') :
      ∃ s : (unboundedTotalDirectImage Φ(h, hY, hY')).CommShift ℤ,
        letI := s
        (unboundedTotalDirectImage Φ(h, hY, hY')).IsTriangulated := by
    obtain ⟨hAdd, hDer, -⟩ := unboundedTotalDirectImage_isTriangulated Φ(h, hY, hY')
    letI := hDer
    letI : (unboundedTotalDirectImage Φ(h, hY, hY')).CommShift ℤ :=
      Functor.IsRightDerivedFunctor.commShift
        (((Sheaf.moduleDirectImage Φ(h, hY, hY')).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
            DerivedCategory.Q).totalRightDerived DerivedCategory.Q
          (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)))
        (((Sheaf.moduleDirectImage Φ(h, hY, hY')).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
            DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
          (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)))
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) ℤ
    exact ⟨_, unboundedTotalDirectImage_isTriangulatedAux Φ(h, hY, hY')⟩
  obtain ⟨hfs, hftri⟩ := shifts f hS hX
  obtain ⟨hqs, hqtri⟩ := shifts q hW hP
  letI : Rf.CommShift ℤ := hfs
  haveI : Rf.IsTriangulated := hftri
  letI : Rq.CommShift ℤ := hqs
  haveI : Rq.IsTriangulated := hqtri
  -- cohomological bounds of the four functors
  have pullGE {Y Y' : StackInGroupoids.{u}} (h : StackInGroupoids.Hom Y' Y)
      (hY : IsDeligneMumford Y) (hY' : IsDeligneMumford Y')
      [PreservesFiniteLimits (Sheaf.modulePullback.{u + 1} _ _ Φ(h, hY, hY'))]
      [PreservesFiniteColimits (Sheaf.modulePullback.{u + 1} _ _ Φ(h, hY, hY'))]
      (E : DerivedCategory (SheafOfModules.{u + 1} (O(Y)))) (m : ℤ) (hE : E.IsGE m) :
      ((ringedToposTotalLeftPullback.{u + 1} _ _ Φ(h, hY, hY')).obj E).IsGE m := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    obtain ⟨c⟩ := HodgeAtoms.nonempty_homology_totalLeftPullback_iso Φ(h, hY, hY') E i
    have := (modulePullback_moduleDirectImage_additive h hY hY').1
    exact ((Sheaf.modulePullback.{u + 1} _ _ Φ(h, hY, hY')).map_isZero
      ((DerivedCategory.isGE_iff E m).1 hE i hi)).of_iso c
  let Pq : ObjectProperty (SheafOfModules.{u + 1} (O(X))) := SheafOfModules.isQuasicoherent (O(X))
  have h0 : SheafOfModules.isQuasicoherent (O(X)) (0 : SheafOfModules.{u + 1} (O(X))) :=
    isQuasicoherent_of_zero_object (R := O(X)) _ (isZero_zero _)
  have : Pq.ContainsZero := ⟨⟨(0 : SheafOfModules.{u + 1} (O(X))), isZero_zero _, h0⟩⟩
  refine HodgeAtoms.isIso_app_of_isIso_app_single_of_bounds (Rf ⋙ La) (Lp ⋙ Rq) α Pq
    ?_ ?_ ?_ ?_ ?_ A hA
  · intro E m hE
    have : (Rf.obj E).IsGE m := isGE_unboundedTotalDirectImage_obj _ E m
    exact pullGE a hS hW (Rf.obj E) m this
  · intro E m hq' hE
    exact hale m _ (affine_directImage_isLE f hS hX hf E m hq' hE)
  · intro E m hE
    have := pullGE p hX hP E m hE
    exact isGE_unboundedTotalDirectImage_obj _ (Lp.obj E) m
  · intro E m hq' hE
    refine affine_directImage_isLE q hW hP hq (Lp.obj E) m ?_ (hple m E hE)
    exact fun j => stacksTag08F4DerivedPullbackQcoh p hX hP E hq' j
  · intro M hM n
    have vanish {Y Y' : StackInGroupoids.{u}} (h : StackInGroupoids.Hom Y' Y)
        (hY : IsDeligneMumford Y) (hY' : IsDeligneMumford Y')
        (hh : IsRepresentableWith affineOverTest.{u} h)
        (N : SheafOfModules.{u + 1} (O(Y'))) (hN : N.IsQuasicoherent) (j : ℤ) (hj : j ≠ 0) :
        IsZero ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (O(Y))) j).obj
          ((unboundedTotalDirectImage Φ(h, hY, hY')).obj
            ((DerivedCategory.singleFunctor _ 0).obj N))) := by
      rcases lt_or_gt_of_ne hj with hj | hj
      · have := (modulePullback_moduleDirectImage_additive h hY hY').2
        have : ((unboundedTotalDirectImage Φ(h, hY, hY')).obj
            ((DerivedCategory.singleFunctor _ 0).obj N)).IsGE 0 :=
          isGE_unboundedTotalDirectImage_obj _ _ 0
        exact DerivedCategory.isZero_of_isGE _ 0 j hj
      · exact affine_directImage_single_isZero h hY hY' hh N hN j hj
    exact HodgeAtoms.isIso_derivedSquareMate_single _ _ _ _ c₁ c₂ d M (hm M hM)
      (vanish f hS hX hf M hM)
      (vanish q hW hP hq _ (modulePullback_isQuasicoherent p hX hP M hM)) n

end HodgeAtoms.Stack
