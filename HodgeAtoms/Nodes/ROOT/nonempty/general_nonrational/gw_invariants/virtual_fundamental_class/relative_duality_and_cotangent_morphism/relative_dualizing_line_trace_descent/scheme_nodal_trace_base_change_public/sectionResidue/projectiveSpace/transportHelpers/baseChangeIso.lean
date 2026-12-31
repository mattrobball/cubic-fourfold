module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_derived_base_change_is_iso_of_stacks
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.TorIndependentBaseChange
import StacksFrontier.AlgebraicGeometry.Perfect.TorIndependence
import StacksFrontier.AlgebraicGeometry.Constructions.ProjQuasiSeparated
import StacksFrontier.AlgebraicGeometry.Duality.DerivedAmplitude.UpperBounds
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.BoundedBelowSplitting
import Mathlib.AlgebraicGeometry.Modules.Tilde

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Derived base change along a flat morphism to projective space is an isomorphism on the shifted
structure sheaf of any section of projective space. -/
theorem isIso_derivedPushforwardBaseChange_projSection_unit
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {P' S' : Scheme.{u}} (h : P' ⟶ Proj (homogeneousSubmodule R M)) [Flat h]
    (σ : Spec (CommRingCat.of R) ⟶ Proj (homogeneousSubmodule R M))
    (hσ : σ ≫ projToSpec R M = 𝟙 _)
    (σ' : S' ⟶ P') (v : S' ⟶ Spec (CommRingCat.of R))
    (sqσ : IsPullback v σ' σ h) :
    IsIso ((Scheme.Modules.derivedPushforwardBaseChange σ σ' h v ⟨sqσ.w⟩).app
      ((DerivedCategory.singleFunctor (Spec (CommRingCat.of R)).Modules (-1)).obj
        (SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf))) := by
  have : QuasiSeparatedSpace (Proj (homogeneousSubmodule R M)) :=
    Stacks.AlgebraicGeometry.ProjQuasiSeparated.quasiSeparatedSpace_proj (homogeneousSubmodule R M)
  have : QuasiSeparated (projToSpec R M) := QuasiSeparated.of_quasiSeparatedSpace (projToSpec R M)
  have : QuasiCompact (σ ≫ projToSpec R M) := by rw [hσ]; infer_instance
  have : QuasiCompact σ := QuasiCompact.of_comp σ (projToSpec R M)
  have : QuasiSeparated σ := QuasiSeparated.of_quasiSeparatedSpace σ
  have hTor : Stacks.AlgebraicGeometry.TorIndependent σ h :=
    Stacks.AlgebraicGeometry.torIndependent_of_flat_right σ h
  have hqc : ∀ m : ℤ, ((DerivedCategory.homologyFunctor (Spec (CommRingCat.of R)).Modules m).obj
      ((DerivedCategory.singleFunctor (Spec (CommRingCat.of R)).Modules (-1)).obj
        (SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf))).IsQuasicoherent := by
    intro m
    by_cases hm : m = -1
    · subst hm
      have hu : (SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf).IsQuasicoherent :=
        Stacks.AlgebraicGeometry.isQuasicoherent_of_iso (Spec (CommRingCat.of R)) _ _
          (tildeSelf (R := CommRingCat.of R)) inferInstance
      exact Stacks.AlgebraicGeometry.isQuasicoherent_of_iso (Spec (CommRingCat.of R)) _ _
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).app _).symm hu
    · exact Stacks.AlgebraicGeometry.isQuasicoherent_of_isZero (Spec (CommRingCat.of R)) _
        (Stacks.DerivedCategory.isZero_homologyFunctor_obj_singleFunctor_obj _ (Ne.symm hm))
  exact schemeDerivedPushforwardBaseChange_isIso_of_stacks σ h v σ' sqσ.w _
    (Stacks.AlgebraicGeometry.isIso_derivedBaseChangeMap_of_torIndependent sqσ hTor _ hqc)

end HodgeAtoms
