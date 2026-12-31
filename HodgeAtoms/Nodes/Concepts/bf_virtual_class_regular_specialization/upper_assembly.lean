module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_scheme
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_frame_test
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_affine_test
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_flat
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_quotient
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_rings
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.terminal_descent.api
import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import Mathlib.RingTheory.Polynomial.Basic

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped TensorProduct AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A frame on the lower chart gives a polynomial presentation for the
lower cone and a Cartesian marking of the upper strict axis on the same
stabilized chart. -/
theorem regularSpecialization_upperAssembly
    {X S S' : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (c : RelativeConeEmbeddingChart p) [AlgebraicGeometry.IsClosedImmersion c.i] [IsAffine c.U] [IsAffine c.P]
    (M : c.U.Modules) [M.IsQuasicoherent] (d : c.i.conormal.obj ⟶ M)
    (hd : IsChartCotangentDifferential hS a c M d)
    {X' : StackInGroupoids.{0}} {p' : StackInGroupoids.Hom X' S'}
    {b : StackInGroupoids.Hom X' X} {j : StackInGroupoids.Hom S' S}
    {cell : (b ≫ p : X'.toSchPseudofunctor ⟶ S.toSchPseudofunctor) ≅ p' ≫ j}
    (hj : IsClosedImmersion j) {C : RelativeConeEmbeddingChart p'}
    {ambient : (C.P ⟶ c.P) → Prop}
    (sq : RelativeChartSquare (g := b) (i := j) cell c C ambient)
    [IsAffine C.P] [AlgebraicGeometry.IsClosedImmersion sq.r] [AlgebraicGeometry.IsClosedImmersion C.i]
    (cart : IsTwoCartesian C.toTarget (schemeStackMap sq.r) j c.toTarget)
    {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module Γ(c.U, ⊤) A] [Module Γ(c.U, ⊤) B]
    [Module.Finite Γ(c.U, ⊤) A] [Module.Projective Γ(c.U, ⊤) A]
    [Module.Finite Γ(c.U, ⊤) B] [Module.Projective Γ(c.U, ⊤) B]
    {N₀ N : StackFiniteLocallyFreeModule X} (g : N₀.carrier ⟶ N.carrier)
    (l : N.carrier.val.obj (op c.point) ≃ₗ[Γ(c.U, ⊤)] Module.Dual Γ(c.U, ⊤) A)
    (j₀ : N₀.carrier.val.obj (op c.point) ≃ₗ[Γ(c.U, ⊤)] Module.Dual Γ(c.U, ⊤) B)
    {n : ℕ} (s : Fin n → N.carrier.val.obj (op c.point))
    (w : Fin n → Γ(c.i.conormal.obj, ⊤)) (a₀ : Fin n → A)
    (ha : ∀ x, ∑ i, l (s i) x • a₀ i = x)
    {K : Type} [Field K] [IsIntegral C.P] [IsIntegral c.P]
    (p₀ : c.P ⟶ Spec (.of K)) [Smooth p₀] {m h : ℕ} (x₀ : C.P)
    (hx₀ : TauCeti.topologicalKrullDimAt C.P x₀ = ↑(m : ℕ∞))
    (hy₀ : TauCeti.topologicalKrullDimAt c.P (sq.r x₀) = ↑((m + h : ℕ) : ℕ∞))
    (gen : Fin h → Γ(c.P, ⊤))
    (hgen : ∀ i, gen i ∈ sq.r.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩)
    (span : sq.r.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩ ≤ Ideal.span (Set.range gen))
    {H P₀ : StackOver (Spec (.of K))} (pr : StackOver.Hom H P₀)
    (Good : ∀ (c : RelativeConeEmbeddingChart p') (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → (stackFiniteLocallyFree_pullback b N).carrier.val.obj (op c.point)), Prop)
    (hw : Good C n (fun k => sq.conormalSection (w k)) (fun k => N.carrier.val.map sq.pointMap.op (s k)))
    (lift : ∀ (x : X'.toSchPseudofunctor.CoGrothendieck) (m : (stackFiniteLocallyFree_pullback b N).carrier.val.obj (op x))
    (φ : x ⟶ C.point) (_hm : conePointSieve (stackFiniteLocallyFree_pullbackMap b g) Good x m ∈ Scheme.fppfTopology x.base),
    ∃ R ∈ Scheme.fppfTopology x.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
      ConePointEquationAt C (fun k => sq.conormalSection (w k)) (stackFiniteLocallyFree_pullbackMap b g) (fun k => N.carrier.val.map sq.pointMap.op (s k)) (restrictPointMap x f ≫ φ)
        ((stackFiniteLocallyFree_pullback b N).carrier.val.map (restrictPointMap x f).op m))
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'} {rank : ℕ}
    (hg : IsClosedImmersion b)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX rank N)
    (U : AlgebraicVectorBundleTotalSpaceZeroSection X' hX' rank (stackFiniteLocallyFree_pullback b N))
    (t : StackInGroupoids.Hom U.total V.total) (f : StackInGroupoids.Hom U.total P₀.X)
    (π : StackInGroupoids.Hom P₀.X V.total) (Z₀ : ClosedSubstack P₀.X)
    (ht : t.vcomp V.proj = U.proj.vcomp b)
    (hs : ∀ y : U.total.toSchPseudofunctor.CoGrothendieck,
      HEq (V.universal.1 (op ((map t).obj y))) (U.universal.1 (op y)))
    (hf : f.IsFiberwiseEquiv)
    (ei : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (f.vcomp π) t))
    (hz : ∀ y : U.total.toSchPseudofunctor.CoGrothendieck,
      (Z₀.inverseImage f).objects.prop ⟨op y.base⟩ y.fiber ↔
        conePointSieve (stackFiniteLocallyFree_pullbackMap b g) Good ((map U.proj).obj y)
          (U.universal.1 (op y)) ∈ Scheme.fppfTopology y.base)
    (CE : ClosedSubstack V.total) :
    let P := Γ(c.P, ⊤)
    let I := c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩
    let R := P ⧸ I
    let _J := C.i.ker.ideal ⟨⊤, isAffineOpen_top C.P⟩
    let D := Γ(M, ⊤)
    ∀ (κ : R ≃+* Γ(c.U, ⊤)) (_ : ∀ r, κ (Ideal.Quotient.mk I r) = c.i.appTop r),
    letI := Module.compHom D κ.toRingHom
    letI := Module.compHom A κ.toRingHom
    letI := Module.compHom B κ.toRingHom
    ∀
      (δ : A →ₗ[R] B) (u : A →ₗ[R] I.Cotangent) (e : I.Cotangent ≃+ Γ(c.i.conormal.obj, ⊤))
      (σ : D →ₗ[R] B × I.Cotangent)
      (F : SymmetricAlgebra R (A × D) →ₐ[R] (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded))
      (_ : Function.Surjective F)
      (_ : ∀ x, F (SymmetricAlgebra.ι R (A × D) x) =
        SymmetricAlgebra.ι R B ((δ.prod u).coprod σ x).1 ⊗ₜ[R] (1 : I.AssociatedGraded) +
        (1 : SymmetricAlgebra R B) ⊗ₜ[R] Ideal.AssociatedGraded.ofCotangent I
          ((δ.prod u).coprod σ x).2)
      (_ : ∀ x : I, e (I.toCotangent x) =
        Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.inv ⊤
          (c.i.pullbackSections c.i.ker.sheaf ⊤ (c.i.ker.sectionMk x.val
            ((Scheme.IdealSheafData.sections_eq_ideal c.i.ker ⟨⊤, isAffineOpen_top c.P⟩).ge x.property))))
      (_ : Function.Surjective ((δ.prod u).coprod σ))
      (_ : ∀ i, w i = e (u (a₀ i)))
      (_ : ∀ t x, l (g.val.app (op c.point) t) x = j₀ t (δ x))
      (g₀ : B × I.Cotangent →ₗ[R] D) (_ : ∀ x, g₀ (δ x, u x) = 0)
      (_ : g₀.comp σ = LinearMap.id) (_ : ∀ y, g₀ (0, y) = -Scheme.Modules.Hom.app d ⊤ (e y)),
    ∀ {q : ℕ} (_basis : Module.Basis (Fin q) R B),
      letI : CommRing (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded) :=
        Algebra.TensorProduct.instCommRing (R := R) (A := SymmetricAlgebra R B) (B := I.AssociatedGraded)
    let Y := (MorphismProperty.Over.forget _ _ c.point.base).obj
      ((totalSpaceScheme c.point.base).obj (N.pullback c.point))
    letI := (Y.hom.appTop.hom.comp κ.toRingHom).toAlgebra
    letI : IsAffineHom Y.hom := ((totalSpaceScheme c.point.base).obj (N.pullback c.point)).prop
    letI := isAffine_of_isAffineHom Y.hom
    ∀ (v₀ : StackInGroupoids.Hom (schemeStack Y.left) V.total)
      (eqv : SymmetricAlgebra R A ≃ₐ[R] Γ(Y.left, ⊤)),
      (∀ (S : Scheme.{0}) (w : S ⟶ Y.left),
        let y : V.total.toSchPseudofunctor.CoGrothendieck :=
          ⟨S, (v₀.app ⟨op S⟩).toFunctor.obj ⟨⟨w⟩⟩⟩
        ∃ (a : (map V.proj).obj y ⟶ c.point) (φ : Over.mk a.base ⟶ Y),
          φ.left = w ∧ V.universal.1 (op y) = bundleChartSection N a φ) →
        (∀ {x : X.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ c.point)
        (φ : Over.mk a.base ⟶ Y),
        letI := (a.base.appTop.hom.comp κ.toRingHom).toAlgebra
        ∀ E : N.carrier.val.obj (op x) ≃+ (A →ₗ[R] Γ(x.base, ⊤)),
          (∀ (m : N.carrier.val.obj (op c.point)) (r : Γ(x.base, ⊤)) b,
            E (r • (show N.carrier.val.obj (op x) from N.carrier.val.map a.op m)) b =
              r * a.base.appTop (l m b)) →
          ∀ b, -(E (bundleChartSection N a φ) b) = φ.left.appTop (eqv (SymmetricAlgebra.ι R A b))) →
        let g₁ := (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R (A × D)).comp
          (LinearMap.inl R A D))).comp eqv.symm.toAlgHom
        let r := Spec.map (CommRingCat.ofHom g₁.toRingHom) ≫ Y.left.isoSpec.inv
    let S₀ := SymmetricAlgebra R (A × D)
    let T := SymmetricAlgebra R B ⊗[R] I.AssociatedGraded
    (∀ (Y₀ : Scheme.{0}) (y : Y₀ ⟶ Spec (.of S₀)),
      CE.objects.prop ⟨op Y₀⟩ ((((schemeStackMap r).vcomp v₀).app ⟨op Y₀⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
        ∃ z : Y₀ ⟶ Spec (.of T), z ≫ Spec.map (CommRingCat.ofHom F.toRingHom) = y) →
    let A₀ := MvPolynomial (Fin q) P
    let I₀ := (sq.r.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩).map (MvPolynomial.C : P →+* A₀)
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
          ∃ u : Y₀ ⟶ C.U, u ≫ sq.h = ((y ≫ Spec.map (CommRingCat.ofHom σ₀)) ≫ r) ≫ Y.hom) →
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
  intro P I R J D κ hκ
  let := Module.compHom D κ.toRingHom
  let := Module.compHom A κ.toRingHom
  let := Module.compHom B κ.toRingHom
  intro δ u e σ F hF hι he hep hw₀ hg₀ g₀ hz₀ hs₀ hd₀ q basis
  let : CommRing (SymmetricAlgebra R B ⊗[R] I.AssociatedGraded) :=
    Algebra.TensorProduct.instCommRing (R := R) (A := SymmetricAlgebra R B) (B := I.AssociatedGraded)
  intro Y
  let := (Y.hom.appTop.hom.comp κ.toRingHom).toAlgebra
  let : IsAffineHom Y.hom := ((totalSpaceScheme c.U).obj (N.pullback c.point)).prop
  let := isAffine_of_isAffineHom Y.hom
  intro v₀ eqv ev htest g₁ r S₀ T lower
  have ej : J = I.map sq.r.appTop.hom := by
    dsimp only [I, J]
    rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback c.i sq.isPullback,
      Stacks.IdealSheaf.ideal_comap_top_of_isAffine]
  have sur : Function.Surjective sq.r.appTop.hom := sq.r.app_surjective ⊤ (isAffineOpen_top c.P)
  have flat := regularSpecialization_upperFlat sq.r p₀ x₀ hx₀ hy₀ gen hgen span q
  with_reducible have res := (regularSpecialization_upperFrameTest (X := X) (X' := X') (S := S) (S' := S') hS a c M d hd hj sq cart g l j₀ s w a₀ ha
    κ hκ δ u e σ F hF hι he hep hw₀ hg₀ g₀ hz₀ hs₀ hd₀)
  refine res.elim fun hk h₁ => ?_
  let ρ := Ideal.AssociatedGraded.map sq.r.appTop.hom hk
  let := @RingHom.toAlgebra R J.AssociatedGraded _ _ (ρ.comp (algebraMap R I.AssociatedGraded))
  refine h₁.elim fun r₁ h₂ => ?_
  let G := (Algebra.TensorProduct.map (AlgHom.id R (SymmetricAlgebra R B)) r₁).comp F
  let : CommRing (SymmetricAlgebra R B ⊗[R] J.AssociatedGraded) :=
    Algebra.TensorProduct.instCommRing (R := R) (A := SymmetricAlgebra R B) (B := J.AssociatedGraded)
  let : IsAffine c.point.base := inferInstanceAs (IsAffine c.U)
  have up {S' : Type} [CommRing S'] (σ₀ : S₀ →+* S') := regularSpecialization_upperAffineTest p' b N N₀ g Good C n
    (fun k => sq.conormalSection (w k)) (fun k => N.carrier.val.map sq.pointMap.op (s k))
    hw lift (z := c.point) sq.pointMap (A := A) (R := R) (D := D)
    (Z := SymmetricAlgebra R B ⊗[R] J.AssociatedGraded) l κ hg V U t f π Z₀ ht hs hf ei hz
    G h₂.2.2.1 h₂.2.2.2 v₀ eqv ev htest σ₀
  rw [regularSpecialization_pointMapBase] at up
  have final := regularSpecialization_upperScheme pr π Z₀ CE Y.hom sq.h v₀
    (P := P) (P' := Γ(C.P, ⊤)) (S₀ := S₀) r
    (sq.r.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩) I J sq.r.appTop.hom sur
    sq.r.ker_appTop_eq_ideal_ker.symm hk ej basis r₁ h₂.1 F hF h₂.2.2.1 (@up) lower flat
  with_reducible exact final
end HodgeAtoms.Stack
