module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite.stacks_proper_coherence_bridge
import StacksFrontier.AlgebraicGeometry.Duality.CompactlySupportedCohomology.ProperPushforwardCoherent
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DerivedPushforwardTwist
import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.NoetherianCoherent
import StacksFrontier.AlgebraicGeometry.InternalHomEvaluation.SliceCoherentTransport
import StacksFrontier.AlgebraicGeometry.Perfect.SingleDegreeOpen
import StacksFrontier.Algebra.Homology.DerivedCategory.InverseLimitHelpers
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict

public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- For a proper morphism `f` to a locally Noetherian scheme, the homology sheaves of the
derived direct image of the structure sheaf are coherent, and its restriction to each affine
open of the target is bounded above. -/
@[blueprint "proper_pushforward_unit_coherent_bounded"]
theorem properDerivedPushforwardUnit_coherent_bounded
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian Y] :
    (∀ k : ℤ, Stacks.Root.SheafOfModules.IsCoherent
      ((DerivedCategory.homologyFunctor Y.Modules k).obj
        ((Stacks.Duality.derivedPushforward f).obj
          (Scheme.Modules.derivedStructureSheaf X)))) ∧
    (∀ U : Y.Opens, IsAffineOpen U → ∃ m : ℤ,
      ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj
        ((Stacks.Duality.derivedPushforward f).obj
          (Scheme.Modules.derivedStructureSheaf X))).IsLE m) := by
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hO : Stacks.Root.SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf) :=
    Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_unit X
  have hOqf := (Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_iff_isQuasicoherent_and_isFiniteType
    _).mp hO
  haveI := hOqf.1
  haveI := hOqf.2
  refine ⟨fun k => ?_, fun U hU => ?_⟩
  · rcases lt_or_ge k 0 with hk | hk
    · exact (Stacks.AlgebraicGeometry.coherentInModules Y).prop_of_isZero
        (Stacks.Duality.isZero_homology_derivedPushforward_of_neg f
          (SheafOfModules.unit X.ringCatSheaf) k hk)
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      obtain ⟨e⟩ := Stacks.Duality.nonempty_homology_derivedPushforward_iso_rightDerived f
        (SheafOfModules.unit X.ringCatSheaf) q
      exact Stacks.AlgebraicGeometry.isCoherent_of_modulesIso e.symm
        ((Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_iff_isQuasicoherent_and_isFiniteType
          _).mpr (HodgeAtoms.StacksBridge.stacks_proper_rightDerived_pushforward_qc_ft f
            (SheafOfModules.unit X.ringCatSheaf) q))
  · haveI : IsAffine U.toScheme := hU
    haveI : IsNoetherian U.toScheme := by
      rw [AlgebraicGeometry.isNoetherian_iff]
      exact ⟨inferInstance, inferInstance⟩
    haveI : Stacks.Root.SheafOfModules.IsCoherent
        (SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf) :=
      Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_unit _
    obtain ⟨-, ⟨N, hN⟩⟩ :=
      Stacks.AlgebraicGeometry.hasCoherentBoundedDirectImages_of_isProper (f ∣_ U)
        (SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf)
    refine ⟨max N 0, ?_⟩
    rw [DerivedCategory.isLE_iff]
    intro n hn
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (a := n) (by omega)
    have hz : IsZero (((f ∣_ U).higherDirectImage q).obj
        (SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf)) :=
      (hN q (by omega)).of_iso (Stacks.CategoryTheory.rightDerivedPlusObjIso
        (Scheme.Modules.pushforward (f ∣_ U))
        (SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf) q).symm
    obtain ⟨e⟩ := Stacks.Duality.nonempty_homology_derivedPushforward_iso_rightDerived f
      (SheafOfModules.unit X.ringCatSheaf) q
    have e1 := (Stacks.AlgebraicGeometry.Scheme.Modules.homologyFunctor_mapDerivedCategory_restrictFunctor_iso
      U.ι (q : ℤ)).app ((Stacks.Duality.derivedPushforward f).obj
        (Scheme.Modules.derivedStructureSheaf X))
    have e2 := (Scheme.Modules.restrictFunctor U.ι).mapIso e
    have e3 := (Scheme.Hom.higherDirectImageRestrictIso f U q).app
      (SheafOfModules.unit X.ringCatSheaf)
    have e4 := ((f ∣_ U).higherDirectImage q).mapIso
      (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι)
    exact hz.of_iso (e1 ≪≫ e2 ≪≫ e3 ≪≫ e4)

end HodgeAtoms
