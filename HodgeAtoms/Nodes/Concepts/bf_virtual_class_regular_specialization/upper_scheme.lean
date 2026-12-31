module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_frame_test
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_affine_test
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_flat
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_quotient
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_rings
import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import Mathlib.RingTheory.Polynomial.Basic

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped TensorProduct AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option backward.isDefEq.respectTransparency false in
/-- The lower and upper affine tests on a common polynomial stabilization
give the lower presentation and the Cartesian upper marking. -/
theorem regularSpecialization_upperScheme
    {K₀ : Scheme.{0}} {H P₀ : StackOver K₀} (pr : StackOver.Hom H P₀)
    {V : StackInGroupoids.{0}} (π : StackInGroupoids.Hom P₀.X V) (Z₀ : ClosedSubstack P₀.X)
    (CE : ClosedSubstack V) {Y U C₀ : Scheme.{0}} (proj : Y ⟶ U) (h : C₀ ⟶ U)
    (v₀ : StackInGroupoids.Hom (schemeStack Y) V)
    {P P' S₀ : Type} [CommRing P] [CommRing P'] [CommRing S₀]
    (r : Spec (.of S₀) ⟶ Y)
    (Ibase I : Ideal P) (J : Ideal P') (f : P →+* P') (hf : Function.Surjective f)
    (hi : Ibase = RingHom.ker f) (hj : I ≤ J.comap f) (ej : J = I.map f)
    {B : Type} [AddCommGroup B] [Module (P ⧸ I) B] {q : ℕ}
    (basis : Module.Basis (Fin q) (P ⧸ I) B) [Algebra (P ⧸ I) S₀]
    [Algebra (P ⧸ I) J.AssociatedGraded]
    (r₁ : I.AssociatedGraded →ₐ[P ⧸ I] J.AssociatedGraded)
    (hr : r₁.toRingHom = Ideal.AssociatedGraded.map f hj)
    (F : S₀ →ₐ[P ⧸ I] (SymmetricAlgebra (P ⧸ I) B ⊗[P ⧸ I] I.AssociatedGraded))
    (hF : Function.Surjective F) :
    let R := P ⧸ I
    let T' := SymmetricAlgebra R B ⊗[R] J.AssociatedGraded
    letI : CommRing T' := Algebra.TensorProduct.instCommRing (R := R) (A := SymmetricAlgebra R B) (B := J.AssociatedGraded)
    let G := (Algebra.TensorProduct.map (AlgHom.id R (SymmetricAlgebra R B)) r₁).comp F
    Function.Surjective G →
    (∀ {S' : Type} [CommRing S'] (σ : S₀ →+* S')
      (_ : Function.Surjective σ) (b : S' →+* T') (_ : b.comp σ = G.toRingHom)
      (p : StackInGroupoids.Hom (schemeStack (Spec (.of S'))) P₀.X),
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (p.vcomp π)
        ((schemeStackMap (Spec.map (CommRingCat.ofHom σ) ≫ r)).vcomp v₀)) →
      (∀ (S : Scheme.{0}) [IsAffine S] (y : S ⟶ Spec (.of S')),
        ∃ u : S ⟶ C₀, u ≫ h = ((y ≫ Spec.map (CommRingCat.ofHom σ)) ≫ r) ≫ proj) →
      ∀ (S : Scheme.{0}) [IsAffine S] (y : S ⟶ Spec (.of S')),
        Z₀.objects.prop ⟨op S⟩ ((p.app ⟨op S⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ z : S ⟶ Spec (.of T'), z ≫ Spec.map (CommRingCat.ofHom b) = y) →
    letI : CommRing (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded) :=
      Algebra.TensorProduct.instCommRing (R := R) (A := SymmetricAlgebra R B) (B := I.AssociatedGraded)
    let T := SymmetricAlgebra R B ⊗[R] I.AssociatedGraded
    (∀ (Y₀ : Scheme.{0}) (y : Y₀ ⟶ Spec (.of S₀)),
      CE.objects.prop ⟨op Y₀⟩ ((((schemeStackMap r).vcomp v₀).app ⟨op Y₀⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
        ∃ z : Y₀ ⟶ Spec (.of T), z ≫ Spec.map (CommRingCat.ofHom F.toRingHom) = y) →
    let A₀ := MvPolynomial (Fin q) P
    let I₀ := (Ibase).map (MvPolynomial.C : P →+* A₀)
    let J₀ := I.map MvPolynomial.C ⊔ MvPolynomial.idealOfVars (Fin q) P
    letI : Algebra A₀ S₀ :=
      ((algebraMap R S₀).comp ((Ideal.Quotient.mk I).comp MvPolynomial.constantCoeff)).toAlgebra
    let _ : Algebra P T :=
      ((algebraMap R T).comp (Ideal.Quotient.mk I)).toAlgebra' (fun a x => Algebra.commutes (Ideal.Quotient.mk I a) x)
    let aJ : Algebra P J₀.AssociatedGraded :=
      ((algebraMap A₀ J₀.AssociatedGraded).comp MvPolynomial.C).toAlgebra' (fun _ x => mul_comm _ x)
    let _ : SMul P J₀.AssociatedGraded := aJ.toSMul
    letI : CommRing I₀.AssociatedGraded := inferInstanceAs (CommRing I₀.AssociatedGraded)
    letI : Algebra A₀ I₀.AssociatedGraded := inferInstanceAs (Algebra A₀ I₀.AssociatedGraded)
    letI : CommRing J₀.AssociatedGraded := inferInstanceAs (CommRing J₀.AssociatedGraded)
    letI : Algebra A₀ J₀.AssociatedGraded := inferInstanceAs (Algebra A₀ J₀.AssociatedGraded)
    (∃ g : MvPolynomial (Fin q) P' →+* I₀.AssociatedGraded, g.Flat ∧
      g.comp (MvPolynomial.map f) = algebraMap A₀ I₀.AssociatedGraded) →
    ∃ (E : T ≃ₐ[P] J₀.AssociatedGraded) (F' : S₀ →ₐ[A₀] J₀.AssociatedGraded),
      (∀ z : I.AssociatedGraded, E ((1 : SymmetricAlgebra R B) ⊗ₜ[R] z) =
        Ideal.AssociatedGraded.map MvPolynomial.C (show I ≤ J₀.comap MvPolynomial.C from
          Ideal.map_le_iff_le_comap.mp le_sup_left) z) ∧
      Function.Surjective F' ∧ F'.toRingHom = E.toRingEquiv.toRingHom.comp F.toRingHom ∧
      (∀ (Y₀ : Scheme.{0}) (y : Y₀ ⟶ Spec (.of S₀)),
        CE.objects.prop ⟨op Y₀⟩ ((((schemeStackMap r).vcomp v₀).app ⟨op Y₀⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ z : Y₀ ⟶ Spec (.of J₀.AssociatedGraded), z ≫ Spec.map (CommRingCat.ofHom F'.toRingHom) = y) ∧
      let L := I₀.map (algebraMap A₀ S₀)
      let σ₀ := Ideal.Quotient.mk L
      let V₀ := Spec (.of (I₀.AssociatedGraded ⊗[A₀] S₀))
      ∀ (d' : S₀ ⧸ L →+* (I₀.AssociatedGraded ⊗[A₀] S₀))
        (_ : d'.comp σ₀ = Algebra.TensorProduct.includeRight.toRingHom)
        (p₁ : StackInGroupoids.Hom (schemeStack (Spec (.of (S₀ ⧸ L)))) P₀.X),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (p₁.vcomp π)
          ((schemeStackMap (Spec.map (CommRingCat.ofHom σ₀) ≫ r)).vcomp v₀)) →
        (∀ (Y₀ : Scheme.{0}) [IsAffine Y₀] (y : Y₀ ⟶ Spec (.of (S₀ ⧸ L))),
          ∃ u : Y₀ ⟶ C₀, u ≫ h = ((y ≫ Spec.map (CommRingCat.ofHom σ₀)) ≫ r) ≫ proj) →
        ∀ (x : StackInGroupoids.Hom (schemeStack V₀) H.X),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (x.vcomp pr.left) ((schemeStackMap (Spec.map (CommRingCat.ofHom d'))).vcomp p₁)) →
        let B₀ := doubleExtRees I₀ J₀
        let M₀ : Ideal B₀ := Ideal.span {doubleExtRees.u I₀ J₀, v I₀ J₀}
        let E₀ := Spec (.of (J₀.map (algebraMap A₀ I₀.AssociatedGraded)).AssociatedGraded)
        let j₁ : E₀ ⟶ Spec (.of (B₀ ⧸ M₀)) := Spec.map (CommRingCat.ofHom (toLeftAssocGradedLift I₀ J₀))
        let τ : Spec (.of (B₀ ⧸ M₀)) ⟶ V₀ := Spec.map (CommRingCat.ofHom (tensorToQuot I₀ J₀).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id A₀ I₀.AssociatedGraded) F').toRingHom)
        let Z' := Z₀.inverseImage pr.left
        ∃ b : StackInGroupoids.Hom (schemeStack E₀) Z'.toStack,
          IsTwoCartesian b (schemeStackMap (j₁ ≫ τ)) (Z'.inclusionOver H).left x := by
  intro R T'
  let : CommRing T' := Algebra.TensorProduct.instCommRing (R := R) (A := SymmetricAlgebra R B) (B := J.AssociatedGraded)
  intro G hG test
  let : CommRing (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded) :=
    Algebra.TensorProduct.instCommRing (R := R) (A := SymmetricAlgebra R B) (B := I.AssociatedGraded)
  intro T lower A₀ I₀ J₀
  let : Algebra A₀ S₀ :=
    ((algebraMap R S₀).comp ((Ideal.Quotient.mk I).comp MvPolynomial.constantCoeff)).toAlgebra
  intro aT aJ sm
  let : CommRing I₀.AssociatedGraded := inferInstanceAs (CommRing I₀.AssociatedGraded)
  let : Algebra A₀ I₀.AssociatedGraded := inferInstanceAs (Algebra A₀ I₀.AssociatedGraded)
  let : CommRing J₀.AssociatedGraded := inferInstanceAs (CommRing J₀.AssociatedGraded)
  let : Algebra A₀ J₀.AssociatedGraded := inferInstanceAs (Algebra A₀ J₀.AssociatedGraded)
  intro flat
  refine flat.elim fun g hflat => ?_
  refine (regularSpecialization_upperRings I J f hj ej basis r₁ hr F hF).elim fun hk h₁ =>
    h₁.elim fun E h₂ => h₂.elim fun E' h₃ => h₃.elim fun F' h₄ => ?_
  have ez := h₄.1
  have h₄ := h₄.2
  refine ⟨E, F', ez, h₄.2.1, h₄.2.2.1, ?_, ?_⟩
  · intro Y₀ y
    rw [h₄.2.2.1]
    exact (lower Y₀ y).trans (regularSpecialization_factorEquiv F.toRingHom E.toRingEquiv y)
  intro L σ₀ V₀ d' hd p₁ hp hu x hx
  let J' := J.map MvPolynomial.C ⊔ MvPolynomial.idealOfVars (Fin q) P'
  let f' : A₀ →+* MvPolynomial (Fin q) P' := MvPolynomial.map f
  have ei : I₀ = RingHom.ker f' := by rw [show f' = MvPolynomial.map f from rfl, MvPolynomial.ker_map, ← hi]
  refine (regularSpecialization_upperQuotient f' I₀ J₀ ei J' hk F'
    G.toRingHom hG E' h₄.2.2.2).elim fun b hb => ?_
  refine regularSpecialization_upperGeometry pr Z₀ I₀ J₀ f' (MvPolynomial.map_surjective _ hf)
    J' h₄.1 hk F' σ₀ Ideal.Quotient.mk_surjective (E'.toRingHom.comp b) d' hb.2.2 hd g hflat.1 hflat.2 p₁
    (E'.surjective.comp hb.2.1) ?_ x hx
  intro S hS y
  have hv := test (S' := S₀ ⧸ L) σ₀ Ideal.Quotient.mk_surjective b hb.1 p₁ hp hu S y
  have ht := regularSpecialization_factorEquiv (S := S₀ ⧸ L) (T := T') (A := J'.AssociatedGraded) b E' y
  with_reducible exact hv.trans ht
end HodgeAtoms.Stack
