module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_chart
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry HodgeAtoms.extendedReesAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- The graded immersion represents the special fibre of the closure on
the marked chart of the stack normal cone. -/
theorem regularSpecialization_markedFibre {B₀ : CommRingCat.{0}} {W V : StackOver (Spec B₀)}
    {w : StackOver.Hom W V} (D : StackDeformationSpace w)
    (L : ClosedSubstack D.total.X) (hD : IsSeparatedDMFiniteType D.total)
    (hfL : IsFlatMorphismDMStacks ((L.inclusionOver D.total).left.vcomp D.parameter))
    (CE : ClosedSubstack V.X)
    (eq : L.inverseImage (D.zero.openComplement D.total).2.left =
      CE.inverseImage D.openProjection.left)
    {R A : Type} [CommRing R] [CommRing A]
    (J : Ideal R) (K : Ideal A) (f : R →+* A) (hf : Function.Surjective f)
    (e : J.map f = K) (h : J ≤ K.comap f) :
    let H := extendedReesAlgebra J
    let t := param J
    let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
    let σ : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (symbol J).toRingHom)
    let ι : Spec (.of K.AssociatedGraded) ⟶ Spec (.of J.AssociatedGraded) :=
      Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f h))
    ∀ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
      (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
      (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
      (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec B₀)))
      (_ : u.vcomp D.parameter = schemeStackMap p)
      (_ : p.appTop (AffineSpace.coord (Spec B₀) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
      (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
        CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
          ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v)
      (m : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
      (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (m.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap σ).vcomp u))),
      let F := L.inverseImage (D.zero.inclusionOver D.total).left
      ∃ z : StackInGroupoids.Hom (schemeStack (Spec (.of K.AssociatedGraded))) F.toStack,
        IsTwoCartesian z (schemeStackMap ι) (F.inclusionOver (D.zero.toStackOver D.total)).left m := by
  intro H t π σ ι u hu r iso p hp ht cut m hm F
  obtain ⟨z, sq⟩ := regularSpecialization_flatChart D L hD hfL CE eq J K f hf e h
    u hu r iso p hp ht cut
  obtain ⟨a, ⟨cart⟩⟩ := cartier_inverseImage_isTwoCartesian (D.zero.inclusionOver D.total) L
  have hc : IsTwoCartesian a.left (F.inclusionOver (D.zero.toStackOver D.total)).left
      (L.inclusionOver D.total).left (D.zero.inclusionOver D.total).left :=
    ⟨cart.square, cart.apex_eq, cart.fst_heq, cart.snd_heq⟩
  obtain ⟨b, hb, -⟩ := exists_isTwoCartesian_of_paste hc hm.some sq
  exact ⟨b, hb⟩

end HodgeAtoms.Stack
