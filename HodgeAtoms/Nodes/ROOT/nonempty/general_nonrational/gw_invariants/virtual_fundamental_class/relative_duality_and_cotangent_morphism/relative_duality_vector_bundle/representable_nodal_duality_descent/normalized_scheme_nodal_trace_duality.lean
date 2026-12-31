module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ProperFlatFinitelyPresentedPerfectPushforwardChild2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_scheme_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.schemeTraceVectorBundleDualityMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.schemeNodalTraceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.schemeNodalTraceSquareComparisonEq
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.LinearAlgebra.StdBasis

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] schemeDerivedMonoidal schemeDerivedClosed

local notation "V₀[" V "]" => Functor.obj (DerivedCategory.singleFunctor _ 0) V
local notation "ω[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
set_option quotPrecheck false in
local notation "RZ[" f "]" => Stacks.Duality.derivedPushforward f

/-- A consequence of the property of a chosen witness, proved for every witness. -/
private theorem choose_prop {α : Sort*} {P Q : α → Prop} (h : ∃ a, P a)
    (hPQ : ∀ a, P a → Q a) : Q h.choose :=
  hPQ _ h.choose_spec

/-- A normalized scheme nodal trace family is the canonical one on compact quasi-separated
families. -/
theorem normalizedSchemeTrace_eq
    (tr : SchemeNodalTraceFamily.{0}) (htr : IsNormalizedSchemeTraceFamily tr) :
    ∀ {T C : Scheme.{0}} [CompactSpace T] [QuasiSeparatedSpace T]
      [CompactSpace C] [QuasiSeparatedSpace C] (q : C ⟶ T) [PrestableFamily q],
      tr.trace q = schemeNodalTraceBaseChange.choose q := by
  refine choose_prop (Q := fun tr₀ : (∀ {S C : Scheme.{0}} (f : C ⟶ S) [PrestableFamily f],
      (RZ[f]).obj ((DerivedCategory.singleFunctor _ (-1)).obj ω[f]) ⟶
        Scheme.Modules.derivedStructureSheaf S) =>
    ∀ {T C : Scheme.{0}} [CompactSpace T] [QuasiSeparatedSpace T]
      [CompactSpace C] [QuasiSeparatedSpace C] (q : C ⟶ T) [PrestableFamily q],
      tr.trace q = tr₀ q) schemeNodalTraceBaseChange.{0} ?_
  rintro tr₀ ⟨-, -, -, -, -, -, -, hProj, hCharts, hUniq⟩ T C _ _ _ _ q _
  obtain ⟨hBC, hProjTr, -⟩ := (IsNormalizedSchemeTraceFamily_def tr).mp htr
  -- the charts of the base are kept as unnamed schemes: naming them as spectra makes the later
  -- substitution into the uniqueness statement very slow to check
  have h0 : ∀ s : T, ∃ (U : Scheme.{0}) (a : U ⟶ T) (v : U), CompactSpace U ∧
      QuasiSeparatedSpace U ∧ Etale a ∧ a v = s ∧
        ∀ [PrestableFamily (Limits.pullback.snd q a)],
          tr₀ (Limits.pullback.snd q a) = tr.trace (Limits.pullback.snd q a) := by
    intro s
    obtain ⟨R, a, v, haEtale, hv, c, i, hiClosed, hiEq⟩ := hCharts q s
    refine ⟨Spec R, a, v, inferInstance, inferInstance, haEtale, hv, ?_⟩
    intro _
    exact (hProjTr c (Pi.basisFun ↥R (ULift (Fin (c + 1 + 1)))) _ i hiEq _).mp
      ((hProj c (Pi.basisFun ↥R (ULift (Fin (c + 1 + 1)))) _ i hiEq _).mpr rfl)
  clear hProj hCharts hProjTr
  choose U a v hUcompact hUqs haEtale hv hagree using h0
  refine (hUniq q U a (fun s => ⟨s, v s, hv s⟩) (tr.trace q)).mp ?_
  intro s
  have hsq : IsPullback (Limits.pullback.fst q (a s)) (Limits.pullback.snd q (a s)) q (a s) :=
    IsPullback.of_hasPullback q (a s)
  have : PrestableFamily (Limits.pullback.snd q (a s)) := PrestableFamily.of_isPullback hsq
  have heq := (schemeNodalTraceSquareComparisonEq tr hsq).mp
    (hBC q (a s) (Limits.pullback.fst q (a s)) (Limits.pullback.snd q (a s)) hsq)
  rw [← hagree s] at heq
  exact heq

/-- For a compact quasi-separated prestable family of curves `q : C ⟶ T` over `ℂ`, a finite
locally free module `N` on `C`, and any normalized scheme nodal trace family `tr`, the two
native derived direct images are perfect and `schemeTraceVectorBundleDualityMorphism` with
`tr.trace q` is an isomorphism. -/
@[blueprint "normalized_scheme_nodal_trace_duality"]
theorem normalizedSchemeNodalTraceDuality
    {T C : Scheme.{0}} [CompactSpace T] [QuasiSeparatedSpace T]
    (t : StackInGroupoids.Hom (schemeStack T) (schemeStack (Spec (CommRingCat.of ℂ))))
    (q : C ⟶ T) [PrestableFamily q]
    (N : C.Modules) (hN : Scheme.Modules.isFiniteLocallyFree C N)
    (tr : SchemeNodalTraceFamily.{0}) (htr : IsNormalizedSchemeTraceFamily tr) :
    Nodes.Concepts.schemeDerivedIsPerfect ((RZ[q]).obj V₀[N]) ∧
      Nodes.Concepts.schemeDerivedIsPerfect ((RZ[q]).obj (schemeTraceSource N ω[q])) ∧
      IsIso (schemeTraceVectorBundleDualityMorphism q N ω[q] (tr.trace q)) := by
  haveI : CompactSpace C := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace q
  haveI : QuasiSeparatedSpace C := AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated q
  obtain ⟨sT, -, -⟩ := HodgeAtoms.Stack.schemeStackHom_representation t
  have hmain := schemeTraceVectorBundleDuality sT (q ≫ sT) q rfl N hN
  obtain ⟨⟨hP, hQ, hIso⟩, -⟩ := hmain
  have ht := normalizedSchemeTrace_eq tr htr q
  refine ⟨hP, hQ, ?_⟩
  rw [ht]
  exact hIso

end HodgeAtoms
