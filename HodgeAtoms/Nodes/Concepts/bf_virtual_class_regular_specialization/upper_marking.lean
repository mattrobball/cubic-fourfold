module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.common_zero
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.reverse_product
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_fibre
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
/-- The right strict axis on a larger ambient chart, allowing the marked
upper cone to be presented by a quotient of the coordinate ring. -/
theorem regularSpecialization_upperMarking {B₀ : Scheme.{0}} {N P : StackOver B₀}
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
      (a : StackInGroupoids.Hom (schemeStack (Spec (.of L.AssociatedGraded))) Z.toStack)
      (_ : IsTwoCartesian a (schemeStackMap (Spec.map (CommRingCat.ofHom b))) (Z.inclusionOver P).left p)
      (x : StackInGroupoids.Hom (schemeStack V) N.X)
      (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (x.vcomp π.left) ((schemeStackMap (Spec.map (CommRingCat.ofHom d))).vcomp p))),
      let t : Spec (.of (B ⧸ M)) ⟶ V := Spec.map (CommRingCat.ofHom (tensorToQuot I J).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R I.AssociatedGraded) F).toRingHom)
      let Z' := Z.inverseImage π.left
      ∃ b : StackInGroupoids.Hom (schemeStack E) Z'.toStack,
        IsTwoCartesian b (schemeStackMap (j ≫ t)) (Z'.inclusionOver N).left x := by
  intro B M V E j F σ hs b d eb ed g hg eg p a sq x iso t Z'
  let : CommRing I.AssociatedGraded := inferInstanceAs (CommRing I.AssociatedGraded)
  let : Algebra R I.AssociatedGraded := inferInstanceAs (Algebra R I.AssociatedGraded)
  let : CommRing J.AssociatedGraded := inferInstanceAs (CommRing J.AssociatedGraded)
  let : Algebra R J.AssociatedGraded := inferInstanceAs (Algebra R J.AssociatedGraded)
  let : CommRing L.AssociatedGraded := inferInstanceAs (CommRing L.AssociatedGraded)
  let K := J.map (algebraMap R I.AssociatedGraded)
  let : CommRing K.AssociatedGraded := inferInstanceAs (CommRing K.AssociatedGraded)
  obtain ⟨h', push⟩ := regularSpecialization_reverseProduct J L f hf e h g hg eg
  let m := CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id R I.AssociatedGraded) F).toRingHom
  let r : CommRingCat.of S ⟶ CommRingCat.of (I.AssociatedGraded ⊗[R] S) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  let r' : CommRingCat.of J.AssociatedGraded ⟶ CommRingCat.of (I.AssociatedGraded ⊗[R] J.AssociatedGraded) :=
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
  have te : r ≫ m = CommRingCat.ofHom F.toRingHom ≫ r' := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    change Algebra.TensorProduct.map (AlgHom.id R I.AssociatedGraded) F
      (1 ⊗ₜ[R] s) = 1 ⊗ₜ[R] (F s)
    simp
  have base : IsPushout r (CommRingCat.ofHom F.toRingHom) m r' := by
    apply ((CommRingCat.isPushout_tensorProduct R I.AssociatedGraded S).paste_vert_iff te).mp
    have eq₁ : CommRingCat.ofHom (algebraMap R S) ≫ CommRingCat.ofHom F.toRingHom =
        CommRingCat.ofHom (algebraMap R J.AssociatedGraded) := CommRingCat.hom_ext (RingHom.ext F.commutes)
    have eq₂ : (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom :
        CommRingCat.of I.AssociatedGraded ⟶ CommRingCat.of (I.AssociatedGraded ⊗[R] S)) ≫ m =
        CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      change Algebra.TensorProduct.map (AlgHom.id R I.AssociatedGraded) F
        (z ⊗ₜ[R] 1) = z ⊗ₜ[R] 1
      simp
    rw [eq₁, eq₂]
    exact CommRingCat.isPushout_tensorProduct R I.AssociatedGraded J.AssociatedGraded
  have full := base.flip.paste_horiz push
  have hb : CommRingCat.ofHom σ ≫ CommRingCat.ofHom b =
      CommRingCat.ofHom F.toRingHom ≫ CommRingCat.ofHom (S := L.AssociatedGraded) (Ideal.AssociatedGraded.map f h) :=
    by apply CommRingCat.hom_ext; exact eb
  have hd : CommRingCat.ofHom σ ≫ CommRingCat.ofHom d = r := by apply CommRingCat.hom_ext; exact ed
  rw [← hb, ← hd] at full
  have pq : IsPushout (CommRingCat.ofHom b) (CommRingCat.ofHom d)
      (CommRingCat.ofHom (S := K.AssociatedGraded) (Ideal.AssociatedGraded.map g h'))
      (m ≫ CommRingCat.ofHom (normalConeBaseChangeAlgebra I.AssociatedGraded J).toRingHom) := by
    refine IsPushout.mk' ?_ (fun _ _ _ hu hv => full.hom_ext hu hv) ?_
    · apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      obtain ⟨y,rfl⟩ := hs z
      exact ConcreteCategory.congr_hom full.w y
    · intro W u v hw
      have hq := congrArg (fun k => CommRingCat.ofHom σ ≫ k) hw
      simp only [← Category.assoc] at hq
      exact ⟨full.desc u v hq, full.inl_desc _ _ _, full.inr_desc _ _ _⟩
  have pb := isPullback_SpecMap_of_isPushout _ _ _ _ pq
  have both := isTwoCartesian_paste_left sq (schemePullbackIsTwoCartesian pb) rfl rfl
  obtain ⟨m, ⟨cart⟩⟩ := cartier_inverseImage_isTwoCartesian π Z
  have hc : IsTwoCartesian m.left (Z'.inclusionOver N).left (Z.inclusionOver P).left π.left :=
    ⟨cart.square, cart.apex_eq, cart.fst_heq, cart.snd_heq⟩
  obtain ⟨w, hw, -⟩ := exists_isTwoCartesian_of_paste hc iso.some both
  have hj := (regularSpecialization_commonZero I J).2.2.2.2.2.2.2.2
  refine ⟨w, ?_⟩
  dsimp only [t]
  rw [← Category.assoc, hj, ← Spec.map_comp]
  exact hw

end HodgeAtoms.Stack
