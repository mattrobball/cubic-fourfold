module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_chart
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry HodgeAtoms.extendedReesAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- The associated graded of the restricted ideal charts the special fibre of
the flat closure in the target of a Cartesian chart of the ambient cone. -/
theorem coneSpecialization_axisChart {B₀ : CommRingCat.{0}} {W V : StackOver (Spec B₀)}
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
          ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v),
      ∀ {N : StackInGroupoids.{0}} {U : Scheme.{0}}
        (a : StackInGroupoids.Hom D.zero.toStack N)
        (b : StackInGroupoids.Hom (schemeStack U) N)
        (c : Spec (.of J.AssociatedGraded) ⟶ U)
        (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap σ).vcomp u)))
        (_ : IsTwoCartesian g (schemeStackMap c) a b),
      let F := L.inverseImage (D.zero.inclusionOver D.total).left
      ∃ z : StackInGroupoids.Hom (schemeStack (Spec (.of K.AssociatedGraded))) F.toStack,
        IsTwoCartesian z (schemeStackMap (ι ≫ c))
          ((F.inclusionOver (D.zero.toStackOver D.total)).left.vcomp a) b := by
  intro H t π σ ι u hu r iso p hp ht cut N U a b c g he sq F
  obtain ⟨z, hz⟩ := regularSpecialization_flatChart D L hD hfL CE eq J K f hf e h
    u hu r iso p hp ht cut
  obtain ⟨w, ⟨Q⟩⟩ := cartier_inverseImage_isTwoCartesian (D.zero.inclusionOver D.total) L
  have hw : IsTwoCartesian w.left (F.inclusionOver (D.zero.toStackOver D.total)).left
      (L.inclusionOver D.total).left (D.zero.inclusionOver D.total).left := ⟨Q.square, Q.apex_eq, Q.fst_heq, Q.snd_heq⟩
  obtain ⟨v, hv, -⟩ := exists_isTwoCartesian_of_paste (t := g) hw he.some hz
  rw [schemeStackMap_comp_eq]
  exact ⟨v, isTwoCartesian_paste_top hv sq⟩

end HodgeAtoms.Stack
