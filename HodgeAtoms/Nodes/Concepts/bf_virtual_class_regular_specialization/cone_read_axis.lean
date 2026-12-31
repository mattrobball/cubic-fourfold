module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_axis_chart
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry HodgeAtoms.extendedReesAlgebra

/-- Read a conormal diagram on a smooth ambient Rees chart as a
Cartesian chart of the special fibre of the flat closure. -/
theorem coneSpecialization_readAxis {B₀ : CommRingCat.{0}} {W V : StackOver (Spec B₀)}
    {w : StackOver.Hom W V} (D : StackDeformationSpace w)
    (L : ClosedSubstack D.total.X) (hD : IsSeparatedDMFiniteType D.total)
    (hfL : IsFlatMorphismDMStacks ((L.inclusionOver D.total).left.vcomp D.parameter))
    (CE : ClosedSubstack V.X)
    (eq : L.inverseImage (D.zero.openComplement D.total).2.left =
      CE.inverseImage D.openProjection.left)
    {A : Type} [CommRing A] (K : Ideal A)
    {N : StackInGroupoids.{0}} {U : Scheme.{0}}
    (a : StackInGroupoids.Hom D.zero.toStack N)
    (b : StackInGroupoids.Hom (schemeStack U) N)
    (i : Spec (.of K.AssociatedGraded) ⟶ U)
    (diag : ∃ (R : CommRingCat.{0}) (J : Ideal R) (f : R →+* A)
        (_ : Function.Surjective f) (_ : J.map f = K) (h : J ≤ K.comap f),
    let H := extendedReesAlgebra J
    let t := param J
    let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
    let σ : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (symbol J).toRingHom)
    let ι : Spec (.of K.AssociatedGraded) ⟶ Spec (.of J.AssociatedGraded) :=
      Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f h))
    ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
      (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
      (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
      (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec B₀)))
      (_ : u.vcomp D.parameter = schemeStackMap p)
      (_ : p.appTop (AffineSpace.coord (Spec B₀) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
      (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
        CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
          ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v),
      ∃ (c : Spec (.of J.AssociatedGraded) ⟶ U)
        (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap σ).vcomp u)))
        (_ : IsTwoCartesian g (schemeStackMap c) a b),
          ι ≫ c = i) :
    let F := L.inverseImage (D.zero.inclusionOver D.total).left
    ∃ z : StackInGroupoids.Hom (schemeStack (Spec (.of K.AssociatedGraded))) F.toStack,
      IsTwoCartesian z (schemeStackMap i)
        ((F.inclusionOver (D.zero.toStackOver D.total)).left.vcomp a) b := by
  obtain ⟨R, J, f, hf, e, h, u, hu, r, iso, p, hp, ht, cut, c, g, he, sq, hi⟩ := diag
  rw [← hi]
  exact coneSpecialization_axisChart D L hD hfL CE eq J K f hf e h u hu r iso p hp ht cut
    a b c g he sq

end HodgeAtoms.Stack
