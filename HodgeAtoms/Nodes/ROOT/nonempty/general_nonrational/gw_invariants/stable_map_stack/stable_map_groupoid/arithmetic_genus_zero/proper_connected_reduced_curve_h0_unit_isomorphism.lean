module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum
public import TauCeti.Topology.PureDimension
public import Mathlib.AlgebraicGeometry.QuasiAffine
import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.Data.DFinsupp.WellFounded
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.GradedAlgebra.Basic
public import Oka.AlgebraicGeometry.Modules.AffineVanishing
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.Topology.Sheaves.Cohomology.Instances

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero.proper_connected_reduced_curve_h0_unit_isomorphism"]
theorem proper_connected_reduced_curve_h0_unit_isomorphism
    (K : Type u) [Field K] [IsAlgClosed K] (D : Scheme.{u})
    [D.Over (Spec (.of K))] [IsProper (D ↘ Spec (.of K))] [ConnectedSpace D]
    [AlgebraicGeometry.IsReduced D] (_hD : TauCeti.IsPureDimensional 1 D) :
    Function.Bijective (fun c : K =>
      (Scheme.Modules.cohomologyZeroBaseLinearEquiv K D
        (SheafOfModules.unit D.ringCatSheaf)).symm
        (Scheme.Modules.baseRingToGlobalSections K D c)) := by
  let f := D ↘ Spec (.of K)
  let F := (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop
  have hbase : Function.Bijective (Scheme.Modules.baseRingToGlobalSections K D) := by
    have hF : F.hom.IsIntegral := by
      apply RingHom.isIntegral_respectsIso.2
        (e := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv)
      exact isIntegral_appTop_of_universallyClosed f
    algebraize [F.hom]
    have hbaseEq : Scheme.Modules.baseRingToGlobalSections K D = algebraMap K Γ(D, ⊤) := by
      ext c
      exact Scheme.Modules.baseRingToGlobalSections_apply K D c
    rw [hbaseEq]
    have : CompactSpace D := (quasiCompact_iff_compactSpace f).mp inferInstance
    have : UniversallyClosed (D.toSpecΓ ≫ Spec.map f.appTop) := by
      rw [← Scheme.toSpecΓ_naturality]
      infer_instance
    have : UniversallyClosed D.toSpecΓ :=
      .of_comp_of_isSeparated _ (Spec.map f.appTop)
    have : ConnectedSpace (PrimeSpectrum Γ(D, ⊤)) :=
      D.toSpecΓ.surjective.connectedSpace D.toSpecΓ.continuous
    have : Nontrivial Γ(D, ⊤) := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
    refine ⟨(algebraMap K Γ(D, ⊤)).injective, ?_⟩
    intro a
    let A := Algebra.adjoin K ({a} : Set Γ(D, ⊤))
    have : Module.Finite K A :=
      Algebra.finite_adjoin_simple_of_isIntegral (Algebra.IsIntegral.isIntegral a)
    have : Algebra.IsIntegral K A :=
      Algebra.IsIntegral.of_injective A.val Subtype.val_injective
    have : ConnectedSpace (PrimeSpectrum A) := by
      have hΓ := (TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one
        (R := Γ(D, ⊤))).mp inferInstance
      refine TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr
        fun e he => ?_
      rcases hΓ (e : Γ(D, ⊤)) (show (e : Γ(D, ⊤)) * e = e from congrArg Subtype.val he) with
        h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    have : IsArtinian K A := inferInstance
    have : IsArtinianRing A := isArtinian_of_tower K (S := A) (M := A) inferInstance
    have : _root_.IsReduced A :=
      isReduced_of_injective A.val.toRingHom Subtype.val_injective
    have : Ring.KrullDimLE 0 A := inferInstance
    have : DiscreteTopology (PrimeSpectrum A) :=
      PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mpr
        ⟨inferInstance, inferInstance⟩
    have : Subsingleton (PrimeSpectrum A) :=
      subsingleton_of_preconnected_totallyDisconnected
    have hfield : IsField A :=
      PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp inferInstance
    let _ := hfield.toField
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := A)).2
      ⟨a, Algebra.subset_adjoin (Set.mem_singleton a)⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  exact (Scheme.Modules.cohomologyZeroBaseLinearEquiv K D
    (SheafOfModules.unit D.ringCatSheaf)).symm.bijective.comp hbase

end HodgeAtoms

#print axioms HodgeAtoms.proper_connected_reduced_curve_h0_unit_isomorphism
#print axioms Scheme.Modules.cohomologyZeroBaseLinearEquiv
#print axioms Scheme.Modules.baseRingToGlobalSections
#print axioms Scheme.Modules.globalSectionsBaseModule
#print axioms AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule
#print axioms SheafOfModules.unit
