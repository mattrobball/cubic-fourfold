module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_coarse_factorisation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_fibre_scheme_repr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_fibre_finrank
import StacksFrontier.AlgebraicGeometry.Descent.SurjectiveEtaleDescent
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The scheme fibre of the representable etale chart `a` over the generic
point `r`, transported along the factorisation `φ` of its coarse point
through `A`, maps to the scheme-theoretic fibre `U ×_A Spec F`. This map is
finite, flat and dominant of constant rank the generic stabilizer order
`e(Y)` at every point: the fibre over a point of the generic fibre is the
stabilizer torsor of the generic stack point. -/
@[blueprint "generic_chart_fibre_stabilizer_rank"]
theorem genericChart_fibre_stabilizerRank {K : Type u} [Field K]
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
    (hSqc : CompactSpace ↥(Limits.pullback s φ))
    (hφmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (r.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ ≫ j)))) :
    ∃ (R : SpaceRep a r) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space)
      (k : T ⟶ Limits.pullback s φ),
      yoneda.preimage (e.hom ≫ R.toSource) = k ≫ Limits.pullback.fst s φ ∧
      yoneda.preimage (e.hom ≫ R.toBase) = k ≫ Limits.pullback.snd s φ ∧
      IsFinite k ∧ Flat k ∧ IsDominant k ∧
      AlgebraicGeometry.IsReduced (Limits.pullback s φ) ∧
      LocallyQuasiFinite (Limits.pullback.snd s φ) ∧
      ∀ y, k.finrank y = genericStabilizerOrder X Y := by
  classical
  obtain ⟨R, T, e, k, hkfst, hksnd, hkEt, hkSurj, hkFin, hkEtComp⟩ :=
    genericChartFibre_schemeRepr Y U A s a ha j hj hdj hco hU hA hds F r hgen
      φ hφ hφmod
  have hrank := genericChartFibre_finrank_eq Y U A s a ha j hj hdj hco hU hA hds
    F r hgen φ hφ hφmod R T e k hkfst hksnd hkEt hkSurj hkFin
  haveI : Etale k := hkEt
  haveI : Surjective k := hkSurj
  haveI : Etale (k ≫ Limits.pullback.snd s φ) := hkEtComp
  haveI : Etale (Limits.pullback.snd s φ) :=
    Stacks.Etale.etale_of_comp_surjective_etale k (Limits.pullback.snd s φ)
  refine ⟨R, T, e, k, hkfst, hksnd, hkFin, inferInstance, ?_,
    Stacks.AlgebraicGeometry.isReduced_of_etale (Limits.pullback.snd s φ),
    inferInstance, hrank⟩
  infer_instance

end HodgeAtoms.Stack
