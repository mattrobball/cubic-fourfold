module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen

import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import Mathlib.CategoryTheory.MorphismProperty.Representable

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- On the representing space of the fibre of `a` over `r`, the two coarse
maps to `A` agree: the source projection followed by `s` equals the base
projection followed by `φ`. Both become the same map into the selected
coarse space by the two factorisation modifications, and the open immersion
`j` is a monomorphism. Hence the representing space maps to the
scheme-theoretic fibre product `U ×_A T`. -/
@[blueprint "generic_chart_fibre_coarse_agreement"]
theorem genericChartFibre_coarseAgreement {S : Scheme.{u}} [S.IsSeparated]
    [CompactSpace S] [IsLocallyNoetherian S]
    {X : StackOver S}
    (Y : IntegralClosedSubstack X) (U A : Scheme.{u}) (s : U ⟶ A)
    (a : StackInGroupoids.Hom (schemeStack U) Y.W.toStack)
    (j : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen X Y).1.left.obj)
    (hj : (@IsOpenImmersion).presheaf j)
    (hco : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map s ≫ j))))
    (T : Scheme.{u})
    (r : StackInGroupoids.Hom (schemeStack T) Y.W.toStack)
    (φ : T ⟶ A)
    (hφmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (r.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ ≫ j))))
    (R : SpaceRep a r) :
    R.toSource ≫ yoneda.map s = R.toBase ≫ yoneda.map φ := by
  classical
  have hjmono : Mono j := MorphismProperty.presheaf_mono_of_le
    (fun _ _ f (_ : IsOpenImmersion f) => (inferInstance : Mono f)) hj
  apply (cancel_mono j).mp
  simp only [Category.assoc]
  ext b x
  set E := (R.equiv b).obj
    (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩) with hE
  have h₁ : pt (selectedCoarseDenseAffineOpen X Y).1.left.obj
      (((selectedCoarseDenseAffineOpen X Y).2.1.left.app ⟨b⟩).toFunctor.obj
        ((a.app ⟨b⟩).toFunctor.obj E.fst)) =
      j.app b (R.toSource.app b x ≫ s) :=
    hom_eq _ ((((Classical.choice hco).app ⟨b⟩).toNatTrans).app E.fst)
  have h₂ : pt (selectedCoarseDenseAffineOpen X Y).1.left.obj
      (((selectedCoarseDenseAffineOpen X Y).2.1.left.app ⟨b⟩).toFunctor.obj
        ((r.app ⟨b⟩).toFunctor.obj E.snd)) =
      j.app b (R.toBase.app b x ≫ φ) :=
    hom_eq _ ((((Classical.choice hφmod).app ⟨b⟩).toNatTrans).app E.snd)
  have hmid : pt (selectedCoarseDenseAffineOpen X Y).1.left.obj
      (((selectedCoarseDenseAffineOpen X Y).2.1.left.app ⟨b⟩).toFunctor.obj
        ((a.app ⟨b⟩).toFunctor.obj E.fst)) =
      pt (selectedCoarseDenseAffineOpen X Y).1.left.obj
      (((selectedCoarseDenseAffineOpen X Y).2.1.left.app ⟨b⟩).toFunctor.obj
        ((r.app ⟨b⟩).toFunctor.obj E.snd)) :=
    hom_eq _ (((selectedCoarseDenseAffineOpen X Y).2.1.left.app ⟨b⟩).toFunctor.map
      E.iso.hom)
  show j.app b (R.toSource.app b x ≫ s) = j.app b (R.toBase.app b x ≫ φ)
  exact h₁.symm.trans (hmid.trans h₂)

end HodgeAtoms.Stack
