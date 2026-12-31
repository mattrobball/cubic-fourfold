module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_aut_finite_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_fibre_local_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_fibre_aut_pullback_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Over every point of `S = U ×_A Spec F`, an affine etale neighbourhood pulls the
fibre space represented by the algebraic-space representation `R` (with its source
projection `R.toSource` and base projection `R.toBase`, and `Y`'s selected coarse
space and coarse map) back to the base change of a finite etale surjective model
of the automorphism scheme of `r`. -/
@[blueprint "generic_chart_fibre_aut_torsor_chart"]
theorem genericChartFibre_autTorsorChart {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (Y : IntegralClosedSubstack X) (U A : Scheme.{u}) (s : U ⟶ A)
    (a : StackInGroupoids.Hom (schemeStack U) Y.W.toStack)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (j : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen X Y).1.left.obj)
    (hj : (@IsOpenImmersion).presheaf j) (hdj : DenseRange (Points.map j))
    (hco : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map s ≫ j))))
    (hU : IsReduced U) (hA : IsIntegral A) (hds : IsDominant s)
    (F : Type u) [Field F]
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.W.toStack)
    (hgen : closure {StackPoints.ofScheme r (IsLocalRing.closedPoint F)} = Set.univ)
    (φ : Spec (CommRingCat.of F) ⟶ A)
    (hφ : φ (IsLocalRing.closedPoint F) = genericPoint A)
    (hφmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (r.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ ≫ j))))
    (R : SpaceRep a r)
    (ρ : R.space ⟶ yoneda.obj (Limits.pullback s φ : Scheme.{u}))
    (hρfst : ρ ≫ yoneda.map (Limits.pullback.fst s φ) = R.toSource)
    (hρsnd : ρ ≫ yoneda.map (Limits.pullback.snd s φ) = R.toBase) :
    ∀ x : (Limits.pullback s φ : Scheme.{u}),
      ∃ (V : Scheme.{u}) (v : V ⟶ (Limits.pullback s φ : Scheme.{u}))
      (ψ : V ⟶ Spec (CommRingCat.of F)) (AutF : Scheme.{u})
      (fAut : AutF ⟶ Spec (CommRingCat.of F)),
      IsAffine V ∧ Etale v ∧ x ∈ Set.range v ∧
      IsFinite fAut ∧ Etale fAut ∧ Surjective fAut ∧
      ∃ iso : Limits.pullback ρ (yoneda.map v) ≅
          Limits.pullback (yoneda.map fAut) (yoneda.map ψ),
        iso.hom ≫ Limits.pullback.snd (yoneda.map fAut) (yoneda.map ψ) =
          Limits.pullback.snd ρ (yoneda.map v) := by
  intro x
  obtain ⟨Rr, AutF, e, hFinA, hEtA⟩ := genericChart_aut_finiteEtale Y F r
  obtain ⟨V, v, hV, hvEt, hx, ⟨μ⟩⟩ :=
    genericChartFibre_localIso Y U A s a ha j hj hdj hco hU hA hds F r hgen φ hφ
      hφmod x
  obtain ⟨hSurjA, iso, hiso⟩ :=
    genericChartFibre_autPullbackIso Y.W.toStack U A (Spec (CommRingCat.of F)) s φ a r
      R ρ hρfst hρsnd V v μ Rr AutF e
  exact ⟨V, v, v ≫ Limits.pullback.snd s φ, AutF,
    yoneda.preimage (e.hom ≫ Rr.isomToBase), hV, hvEt, hx, hFinA, hEtA, hSurjA,
    iso, hiso⟩

end HodgeAtoms.Stack
