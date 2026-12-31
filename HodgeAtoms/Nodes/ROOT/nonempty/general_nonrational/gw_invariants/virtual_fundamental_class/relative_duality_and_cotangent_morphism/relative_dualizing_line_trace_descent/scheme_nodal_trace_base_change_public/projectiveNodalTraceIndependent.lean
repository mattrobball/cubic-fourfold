module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.independent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.projectiveNodalTraceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedHomExtOfEtaleCover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChangeIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_direct_image_amplitude
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.prestable_smooth_point
import StacksFrontier.AlgebraicGeometry.DeRham.RelativePoincareDuality.TopDifferentialEtaleSection
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "OneTerm[" C "]" => CochainComplex.singleFunctor (Scheme.Modules C) (-1)
local notation "DualizingLine[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
/-- `E[C, f]`: the direct image of the nodal line placed in degree `-1`. -/
local notation "E[" C ", " f "]" =>
  (R[f]).obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f])
local notation "can[" g "]" => Iso.hom (derivedPullbackStructureSheafIso g)

/-- The projectively normalized trace does not depend on the projective embedding. -/
theorem IsProjectiveNodalTrace.eq_of_embeddings {R M M' : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (c c' : ℕ) (basis : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    (basis' : Module.Basis (ULift.{u} (Fin (c' + 1 + 1))) R M')
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (i' : C ⟶ Proj (homogeneousSubmodule R M')) [IsClosedImmersion i']
    (hi' : i' ≫ projToSpec R M' = f)
    (τ τ' : E[C, f] ⟶ derivedStructureSheaf _)
    (hτ : IsProjectiveNodalTrace c basis f i hi τ)
    (hτ' : IsProjectiveNodalTrace c' basis' f i' hi' τ') : τ = τ' := by
  obtain ⟨hcs, hqs⟩ := nodalTotalSpace_compact f
  have hamp := nodalDirectImageAmplitude f
  have : (E[C, f]).IsLE 0 := hamp.2.2
  refine derivedHom_ext_of_etale_cover _ (hamp.1 0) _ _ fun x => ?_
  obtain ⟨y, hy, hyx⟩ := Stack.prestable_exists_mem_smoothLocus
    (PointedPrestableFamily.ofPrestableFamily f) x
  have hsmooth : Smooth (f.smoothLocus.ι ≫ f) := Scheme.Hom.smooth_smoothLocus_ι_comp f
  obtain ⟨R', q, hq, σ, hσ, v, hv⟩ := Stacks.AlgebraicGeometry.exists_affine_etale_section_of_smooth
    (f.smoothLocus.ι ≫ f) x ⟨⟨y, hy⟩, hyx⟩
  refine ⟨R', q, v, hq, hv, ?_⟩
  have sq := IsPullback.of_hasPullback f q
  have : PrestableFamily (Limits.pullback.snd f q) := PrestableFamily.of_isPullback sq
  have hiso : IsIso (nodalDirectImageBaseChange sq) := nodalDirectImageBaseChange_isIso sq
  have hex (υ : E[C, f] ⟶ derivedStructureSheaf _) : ∃ υ' : E[_, Limits.pullback.snd f q] ⟶
      derivedStructureSheaf _, nodalDirectImageBaseChange sq ≫ υ' = L[q].map υ ≫ can[q] :=
    ⟨inv (nodalDirectImageBaseChange sq) ≫ L[q].map υ ≫ can[q], by rw [IsIso.hom_inv_id_assoc]⟩
  obtain ⟨τ₁, h₁⟩ := hex τ
  obtain ⟨τ₂, h₂⟩ := hex τ'
  obtain ⟨j, hj, hj', H⟩ := IsProjectiveNodalTrace.exists_baseChange (R' := R') c basis f i hi q _ _ sq
  obtain ⟨k, hk, hk', H'⟩ := IsProjectiveNodalTrace.exists_baseChange (R' := R') c' basis' f i' hi' q _ _ sq
  let s : Spec R' ⟶ Limits.pullback f q := Limits.pullback.lift (σ ≫ f.smoothLocus.ι) (𝟙 _)
    (by rw [Category.assoc, hσ, Category.id_comp])
  have hs : s ≫ Limits.pullback.snd f q = 𝟙 _ := Limits.pullback.lift_snd _ _ _
  have hs' : s ≫ Limits.pullback.fst f q = σ ≫ f.smoothLocus.ι := Limits.pullback.lift_fst _ _ _
  have hsm : ∀ z, s z ∈ (Limits.pullback.snd f q).smoothLocus := fun z => by
    rw [Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq (Or.inl inferInstance)]
    change Limits.pullback.fst f q (s z) ∈ f.smoothLocus
    rw [← Scheme.Hom.comp_apply, hs', Scheme.Hom.comp_apply]
    exact (σ z).2
  have h₃ : τ₁ = τ₂ := IsProjectiveNodalTrace.eq_of_section c c' _ _ _ j hj' k hk' τ₁ τ₂
    (H τ τ₁ h₁ hτ) (H' τ' τ₂ h₂ hτ') s hs hsm
  rw [← cancel_mono can[q], ← h₁, ← h₂, h₃]

end HodgeAtoms
