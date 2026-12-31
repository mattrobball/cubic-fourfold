module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_marking
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.quotient_chart
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.punctured_test
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option backward.isDefEq.respectTransparency false in
/-- An affine membership test for the upper cone suffices to mark the
right strict axis on the larger product chart. -/
theorem regularSpecialization_upperGeometry {B₀ : Scheme.{0}} {N P : StackOver B₀}
    (π : StackOver.Hom N P) (Z : ClosedSubstack P.X)
    {R R' S S' : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing S'] [Algebra R S]
    (I J : Ideal R) (f : R →+* R') (hf : Function.Surjective f) (L : Ideal R')
    (e : L = J.map f) (h : J ≤ L.comap f) :
    letI : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
    letI : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
    letI : CommRing J.AssociatedGraded := inferInstanceAs (CommRing J.AssociatedGraded)
    letI : Algebra R J.AssociatedGraded := inferInstanceAs (Algebra R J.AssociatedGraded)
    let B := doubleExtRees I J
    let M : Ideal B := Ideal.span {u I J, v I J}
    let V := Spec (.of (I.AssociatedGraded ⊗[R] S))
    let E := Spec (.of (J.map (algebraMap R I.AssociatedGraded)).AssociatedGraded)
    let j : E ⟶ Spec (.of (B ⧸ M)) := Spec.map (CommRingCat.ofHom (toLeftAssocGradedLift I J))
    ∀ (F : S →ₐ[R] J.AssociatedGraded) (σ : S →+* S') (_ : Function.Surjective σ)
      (b : S' →+* L.AssociatedGraded)
      (d : S' →+* (I.AssociatedGraded ⊗[R] S))
      (_ : b.comp σ = (Ideal.AssociatedGraded.map f h).comp F.toRingHom)
      (_ : d.comp σ = Algebra.TensorProduct.includeRight.toRingHom)
      (g : R' →+* I.AssociatedGraded) (_ : g.Flat) (_ : g.comp f = algebraMap R I.AssociatedGraded)
      (p : StackInGroupoids.Hom (schemeStack (Spec (.of S'))) P.X)
      (_ : Function.Surjective b)
      (_ : ∀ (Y : Scheme.{0}) [IsAffine Y] (y : Y ⟶ Spec (.of S')),
        Z.objects.prop ⟨op Y⟩ ((p.app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ z : Y ⟶ Spec (.of L.AssociatedGraded), z ≫ Spec.map (CommRingCat.ofHom b) = y)
      (x : StackInGroupoids.Hom (schemeStack V) N.X)
      (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (x.vcomp π.left) ((schemeStackMap (Spec.map (CommRingCat.ofHom d))).vcomp p))),
      let t : Spec (.of (B ⧸ M)) ⟶ V := Spec.map (CommRingCat.ofHom (tensorToQuot I J).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R I.AssociatedGraded) F).toRingHom)
      let Z' := Z.inverseImage π.left
      ∃ b : StackInGroupoids.Hom (schemeStack E) Z'.toStack,
        IsTwoCartesian b (schemeStackMap (j ≫ t)) (Z'.inclusionOver N).left x := by
  intro B M V E j F σ hs b d eb ed g hg eg p hb test x iso t Z'
  obtain ⟨K, a, sq⟩ := regularSpecialization_quotientChart (X := P) Z p
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K))
  let k : Spec (.of L.AssociatedGraded) ⟶ Spec (.of S') := Spec.map (CommRingCat.ofHom b)
  have mem := fun {T : Scheme.{0}} (y : T ⟶ Spec (.of S')) =>
    regularSpecialization_chartMember (X := P) Z sq y
  obtain ⟨u, hu⟩ := (test _ i).mp ((mem i).mp ⟨𝟙 _, Category.id_comp _⟩)
  obtain ⟨v, hv⟩ := (mem k).mpr ((test _ k).mpr ⟨𝟙 _, Category.id_comp _⟩)
  have : AlgebraicGeometry.IsClosedImmersion k :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom b : CommRingCat.of S' ⟶ CommRingCat.of L.AssociatedGraded) hb
  have : AlgebraicGeometry.IsClosedImmersion i :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : IsIso v := ⟨u, by
    apply (cancel_mono k).mp
    exact (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) hu).trans
      (hv.trans (Category.id_comp _).symm)), by
    apply (cancel_mono i).mp
    exact (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) hv).trans
      (hu.trans (Category.id_comp _).symm))⟩
  have pb : IsPullback v k i (𝟙 _) := IsPullback.of_horiz_isIso ⟨hv.trans (Category.comp_id _).symm⟩
  have hp := isTwoCartesian_paste_left sq (schemePullbackIsTwoCartesian pb) rfl rfl
  let p' : (schemeStack (Spec (.of S'))).toSchPseudofunctor ⟶ P.X.toSchPseudofunctor := p
  have idp : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap (𝟙 (Spec (.of S')))).vcomp p) p' :=
    strongTrans_iso_of_schemeStack_id _ _ (eqToIso (by
      change (p'.app ⟨op (Spec (.of S'))⟩).toFunctor.obj ⟨⟨𝟙 _ ≫ 𝟙 _⟩⟩ =
        (p'.app ⟨op (Spec (.of S'))⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩
      rw [Category.id_comp]))
  exact regularSpecialization_upperMarking π Z I J f hf L e h F σ hs b d eb ed g hg eg p
    ((schemeStackMap v).vcomp a) (isTwoCartesian_of_iso_bottom idp hp) x iso
end HodgeAtoms.Stack
