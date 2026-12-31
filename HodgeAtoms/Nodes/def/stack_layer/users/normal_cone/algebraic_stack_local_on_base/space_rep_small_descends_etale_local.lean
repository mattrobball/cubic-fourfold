module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_etale_local_factorization_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_small_fibre_of_factored_cover
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import TauCeti.AlgebraicGeometry.Stack.OfSheaf
public import HodgeAtoms.Nodes.«def».stack_layer.points.map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Limits

namespace HodgeAtoms.Stack

universe u

/-- Smallness of the isomorphism classes in the fibres of a 2-fibre product of stacks in
groupoids descends from a jointly surjective family of representable etale scheme tests. -/
@[blueprint "space_rep_small_descends_etale_local"]
theorem space_rep_small_descends_etale_local
    {F G : StackInGroupoids.{u}} (f : StackInGroupoids.Hom F G)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) G)
    {I : Type u} (U : I → Scheme.{u})
    (q : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) (schemeStack T))
    (hq_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (q i))
    (hq_joint : ∀ (x : T), ∃ (i : I)
      (R : SpaceRep (q i) (Pseudofunctor.StrongTrans.id _))
      (y : Points R.space), Points.map R.toBase y = schemePoint T x)
    (hlocalSmall : ∀ i (b : Scheme.{u}ᵒᵖ),
      Small.{u, u + 1} (Quotient (isIsomorphicSetoid
        (CategoricalPullback (f.app ⟨b⟩).toFunctor
          (((q i).vcomp t).app ⟨b⟩).toFunctor)))) :
    ∀ b : Scheme.{u}ᵒᵖ, Small.{u, u + 1} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) := by
  classical
  intro b
  let S := b.unop
  let C := CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  let Q := Quotient (isIsomorphicSetoid C)
  -- `h_T(S)` is the discrete groupoid on `S ⟶ T`, so isomorphism classes project to maps.
  let baseMap : Q → (S ⟶ T) :=
    Quotient.lift (fun c => Pseudofunctor.ofPresheaf.objEquiv (op S) c.snd) (fun c d h => by
      obtain ⟨e⟩ := h
      exact Pseudofunctor.ofPresheaf.eq_of_hom
        ((CategoricalPullback.π₂ _ _).mapIso e).hom)
  -- Each fibre over a fixed map is `u`-small: the étale family supplies an fppf
  -- factorization cover, and smallness along that cover is the child lemma.
  have hfib : ∀ φ : S ⟶ T, Small.{u, u + 1} { q : Q // baseMap q = φ } := by
    intro φ
    obtain ⟨J, V, p, hcover, hfactor⟩ :=
      space_rep_etale_local_factorization_cover U q hq_etale hq_joint
        ((Pseudofunctor.ofPresheaf.objEquiv (op S)).symm φ)
    have hchild :=
      space_rep_small_fibre_of_factored_cover f t U q hlocalSmall φ V p hcover hfactor
    refine small_of_surjective
      (f := fun s : { cq : Q //
          Pseudofunctor.ofPresheaf.objEquiv (op S) (Quotient.out cq).snd = φ } =>
        (⟨s.1, ?_⟩ : { q : Q // baseMap q = φ }))
      ?_
    · have hout : baseMap s.1 =
          Pseudofunctor.ofPresheaf.objEquiv (op S) (Quotient.out s.1).snd := by
        conv_lhs => rw [show s.1 = Quotient.mk _ (Quotient.out s.1) from (Quotient.out_eq s.1).symm]
        rfl
      simpa [hout] using s.2
    · intro ⟨q, hq⟩
      refine ⟨⟨q, ?_⟩, rfl⟩
      have hout : Pseudofunctor.ofPresheaf.objEquiv (op S) (Quotient.out q).snd = baseMap q := by
        conv_rhs => rw [show q = Quotient.mk _ (Quotient.out q) from (Quotient.out_eq q).symm]
        rfl
      exact hout.trans hq
  have hsmallSigma : Small.{u} (Σ φ : S ⟶ T, { q : Q // baseMap q = φ }) :=
    @small_sigma (S ⟶ T) (fun φ => { q : Q // baseMap q = φ }) (small_self _) hfib
  exact @small_of_surjective (Σ φ : S ⟶ T, { q : Q // baseMap q = φ }) Q hsmallSigma
    (fun s => s.2.1) (fun q => ⟨⟨baseMap q, ⟨q, rfl⟩⟩, rfl⟩)

end HodgeAtoms.Stack
