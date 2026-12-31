module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import StacksFrontier.AlgebraicGeometry.DerivedPushforwardSupplement
import StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.StandardModel
import StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.UniformBoundAnyModel
import StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentPushforwardAdjoint
import StacksFrontier.AlgebraicGeometry.Duality.SheafyTraceGlobalHom
import StacksFrontier.AlgebraicGeometry.QuasiCoherent.Coherator.AffinePushforwardQuasiCoherence
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.OneDimensionalFibres
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.ProperFibreDimensionVanishing
import StacksFrontier.AlgebraicGeometry.TotalDirectImage.DerivedUpperBound
import TauCeti.AlgebraicGeometry.Curves.Node.Relative
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "NodalComplex[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "DualizingLine[" f "]" =>
  schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)

/-- For a connected nodal family over a quasi-compact quasi-separated base, the total direct
image of the shifted relative dualizing line has quasi-coherent cohomology sheaves, and they
vanish outside degrees `-1` and `0`. Quasi-coherence is Stacks Tag 01XJ (Lemma 30.4.5);
vanishing in degrees above `0` comes from Tag 0E7D (Lemma 32.19.2, fibre dimension one)
together with left exactness below. -/
@[blueprint "nodal_direct_image_amplitude"]
theorem nodalDirectImageAmplitude {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S]
    [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f] :
    let E := R[f].obj (NodalComplex[C].obj DualizingLine[f])
    (∀ i : ℤ, ((DerivedCategory.homologyFunctor S.Modules i).obj E).IsQuasicoherent) ∧
      E.IsGE (-1) ∧ E.IsLE 0 := by
  -- The dualizing line is invertible, hence quasi-coherent.
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C DualizingLine[f] :=
    schemeNodalDualizingLine_isInvertible (𝟙 S) f f (Category.comp_id f)
  have hωqc : (DualizingLine[f]).IsQuasicoherent := inferInstance
  -- Every fibre of `f` has Krull dimension at most one.
  have : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 f :=
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.syntomic
      TauCeti.AlgebraicGeometry.PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have hdim : ∀ y : S, topologicalKrullDim (f.fiber y) ≤ ((1 : ℕ) : WithBot ℕ∞) :=
    fun y => TauCeti.AlgebraicGeometry.RelativeDimensionLE.topologicalKrullDim_fiber_le y
  -- `R^p f_* ω_f = 0` for `p ≥ 2`, by the fibre-dimension-one vanishing.
  have hvan : ∀ p : ℤ, ((2 : ℕ) : ℤ) ≤ p →
      Limits.IsZero ((Stacks.CategoryTheory.Functor.rightDerivedPlus (Scheme.Modules.pushforward f) p).obj
        DualizingLine[f]) := by
    intro p hp
    have : (DualizingLine[f]).IsQuasicoherent := hωqc
    exact Stacks.AlgebraicGeometry.TopDegreeBaseChange.isZero_rightDerivedPlus_pushforward_of_fiber_dimension_le_one
      Stacks.AlgebraicGeometry.TopDegreeBaseChange.cohomologyVanishesAboveOne f hdim _ p
      (by omega)
  -- Quasi-coherence of every cohomology sheaf of the direct image.
  have hqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor S.Modules i).obj
      ((R[f]).obj (NodalComplex[C].obj DualizingLine[f]))).IsQuasicoherent := fun i =>
    Stacks.Duality.StandardModel.isQuasicoherent_homology_derivedPushforward f
      (⟨_, Stacks.Duality.derivedCategoryB_singleFunctor_obj_inDegree _ hωqc (-1)⟩ :
        Stacks.Duality.quasiCoherentDerivedCategory C) i
  -- Nothing below degree `-1`: left exactness of `f_*`.
  have hge : ((R[f]).obj (NodalComplex[C].obj DualizingLine[f])).IsGE (-1) :=
    Stacks.SmallDerivedCategory.isGE_obj_of_isGE
      (Scheme.Modules.pushforward f) (R[f]) (Stacks.AlgebraicGeometry.derivedPushforwardUnitAtModel f)
      (Stacks.Duality.isIso_derivedPushforwardUnit_app_of_isKInjective f) _ (-1) inferInstance
  -- Nothing above degree `0`: the single-degree bound from the vanishing.
  have hle : ((R[f]).obj (NodalComplex[C].obj DualizingLine[f])).IsLE 0 := by
    have h := Stacks.SmallDerivedCategory.isLE_obj_singleFunctor_obj_of_isZero_rightDerivedPlus
      (Scheme.Modules.pushforward f) (R[f]) (Stacks.AlgebraicGeometry.derivedPushforwardUnitAtModel f)
      (Stacks.AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective C) DualizingLine[f]
      2 hvan (-1)
    have h2 : (-1 : ℤ) + ((2 : ℕ) : ℤ) - 1 = 0 := by norm_num
    rw [h2] at h
    exact h
  exact ⟨hqc, hge, hle⟩

end HodgeAtoms
