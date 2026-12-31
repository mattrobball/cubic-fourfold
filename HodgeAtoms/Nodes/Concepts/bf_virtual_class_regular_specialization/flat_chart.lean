module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.closure_chart
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.quotient_chart
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_parameter
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.parameter_regular
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry HodgeAtoms.extendedReesAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- On a smooth affine Rees chart the zero fibre of a flat stack
closure is represented by the associated graded of the restricted ideal.
The comparison uses the canonical symbol and graded maps. -/
theorem regularSpecialization_flatChart {B₀ : CommRingCat.{0}} {W V : StackOver (Spec B₀)}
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
      ∃ z : StackInGroupoids.Hom (schemeStack (Spec (.of K.AssociatedGraded))) L.toStack,
        IsTwoCartesian z (schemeStackMap ι) (L.inclusionOver D.total).left ((schemeStackMap σ).vcomp u) := by
  intro H t π σ ι u hu r iso p hp ht cut
  obtain ⟨I,s,sq⟩ := regularSpecialization_quotientChart (X := D.total) L u
  let a := Ideal.Quotient.mk I
  let v := Spec.map (CommRingCat.ofHom a)
  have hs := isRepresentableWith_fst_of_isTwoCartesian sq hu
  have hL : IsDeligneMumford L.toStack := (isSeparatedDMFiniteType_closedSubstack D.total hD L).1
  have he : s.vcomp ((L.inclusionOver D.total).left.vcomp D.parameter) = schemeStackMap (v ≫ p) := by
    obtain ⟨cell, _⟩ := sq.exists_lift_isEquivalence
    rw [schemeStackMap_comp_eq, ← hp]
    apply HodgeAtoms.hom_schemeStack_eq_of_iso
    let s' : (schemeStack (Spec (.of (↥H ⧸ I)))).toSchPseudofunctor ⟶ L.toStack.toSchPseudofunctor := s
    let l' : L.toStack.toSchPseudofunctor ⟶ D.total.X.toSchPseudofunctor := (L.inclusionOver D.total).left
    let p' : D.total.X.toSchPseudofunctor ⟶ (schemeStack (𝔸(PUnit.{1}; Spec B₀))).toSchPseudofunctor := D.parameter
    let v' : (schemeStack (Spec (.of (↥H ⧸ I)))).toSchPseudofunctor ⟶ (schemeStack (Spec (.of H))).toSchPseudofunctor := schemeStackMap v
    let u' : (schemeStack (Spec (.of H))).toSchPseudofunctor ⟶ D.total.X.toSchPseudofunctor := u
    exact (α_ s' l' p').symm ≪≫ Bicategory.whiskerRightIso cell p' ≪≫ α_ v' u' p'
  have : Flat (v ≫ p) := regularSpecialization_smoothParameter hL _ hfL s hs _ he
  obtain ⟨ho,reg⟩ := regularSpecialization_parameterRegular p t ht a
  exact regularSpecialization_closureChart D L CE eq J K f hf e h a
    Ideal.Quotient.mk_surjective reg s u sq r iso p hp ho cut

end HodgeAtoms.Stack
