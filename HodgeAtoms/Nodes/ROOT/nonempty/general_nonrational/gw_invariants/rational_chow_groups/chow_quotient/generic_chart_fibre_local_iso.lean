module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Limits

import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.LocalStructure.OpenCopies
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_fibre_stack_points_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_fibre_snd_etale_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_fibre_presentation_etale_at

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Both maps from `S = U ×_A Spec F` to `Y` (via `a` and via `r`) send every
point to the generic point of `Y`, and they become isomorphic after an affine
etale neighbourhood of any given point of `S`. -/
@[blueprint "generic_chart_fibre_local_iso"]
theorem genericChartFibre_localIso {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (Y : IntegralClosedSubstack X) (U A : Scheme.{u}) (s : U ⟶ A)
    (a : StackInGroupoids.Hom (schemeStack U) Y.W.toStack)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (j : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen X Y).1.left.obj)
    (hj : (@IsOpenImmersion).presheaf j) (hdj : DenseRange (Points.map j))
    (hco : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map s ≫ j))))
    (hU : AlgebraicGeometry.IsReduced U) (hA : AlgebraicGeometry.IsIntegral A) (hds : IsDominant s)
    (F : Type u) [Field F]
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.W.toStack)
    (hgen : closure {StackPoints.ofScheme r (IsLocalRing.closedPoint F)} = Set.univ)
    (φ : Spec (CommRingCat.of F) ⟶ A)
    (hφ : φ (IsLocalRing.closedPoint F) = genericPoint A)
    (hφmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (r.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ ≫ j)))) :
    ∀ x : (Limits.pullback s φ : Scheme.{u}),
      ∃ (V : Scheme.{u}) (v : V ⟶ (Limits.pullback s φ : Scheme.{u})),
        IsAffine V ∧ Etale v ∧ x ∈ Set.range v ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a)
          ((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r)) := by
  have hpoints := genericChartFibre_stackPointsEq Y U A s a ha j hj hdj hco hU hA
    hds F r hgen φ hφ hφmod
  have hEtSnd := genericChartFibre_sndEtaleAt Y U A s a ha j hj hdj hco hU hA
    hds F r hgen φ hφ hφmod
  obtain ⟨W, v, hv, hμ⟩ := genericChartFibre_presentationEtaleAt Y U A s a ha j hj
    hdj hco hU hA hds F r hgen φ hφ hφmod hpoints hEtSnd
  intro x
  obtain ⟨w, hw, hEt⟩ := hv x
  obtain ⟨Ω, hwΩ, hEtΩ⟩ := Stacks.AlgebraicGeometry.exists_open_etale_of_etaleAt v hEt
  obtain ⟨-, ⟨Ω0, hΩ0, rfl⟩, hmem, -⟩ :=
    Ω.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
      (show (⟨w, hwΩ⟩ : Ω.toScheme) ∈ (⊤ : Ω.toScheme.Opens) from Set.mem_univ _)
      (⊤ : Ω.toScheme.Opens).is_open'
  have hμV := hμ (AlgebraicGeometry.Scheme.Opens.toScheme Ω0)
    (AlgebraicGeometry.Scheme.Opens.ι Ω0 ≫ Ω.ι)
  refine ⟨AlgebraicGeometry.Scheme.Opens.toScheme Ω0,
    AlgebraicGeometry.Scheme.Opens.ι Ω0 ≫ Ω.ι ≫ v, hΩ0, ?_, ?_, hμV⟩
  · haveI : Etale (Ω.ι ≫ v) := hEtΩ
    infer_instance
  · refine ⟨⟨⟨w, hwΩ⟩, hmem⟩, ?_⟩
    exact hw

end HodgeAtoms.Stack
