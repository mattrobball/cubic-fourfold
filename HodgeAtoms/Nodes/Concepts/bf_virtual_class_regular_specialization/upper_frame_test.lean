module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_stability
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_base

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_coordinates
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_graded
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_lift_test
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_section_test
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.test_arrow
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.terminal_descent.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.api

public section
open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open scoped TensorProduct AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- For the transported frame the upper equation in the original dual test
coordinates is factorization through the changed graded quotient. -/
theorem regularSpecialization_upperFrameTest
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
    (ha : ∀ x, ∑ i, l (s i) x • a₀ i = x) :
    let P := Γ(c.P, ⊤)
    let I := c.i.ker.ideal ⟨⊤, isAffineOpen_top c.P⟩
    let R := P ⧸ I
    let J := C.i.ker.ideal ⟨⊤, isAffineOpen_top C.P⟩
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
    ∃ hk : I ≤ J.comap sq.r.appTop.hom,
      let ρ := Ideal.AssociatedGraded.map sq.r.appTop.hom hk
      letI := @RingHom.toAlgebra R J.AssociatedGraded _ _ (ρ.comp (algebraMap R I.AssociatedGraded))
      ∃ r : I.AssociatedGraded →ₐ[R] J.AssociatedGraded, r.toRingHom = ρ ∧ Function.Surjective r ∧
      let G := (Algebra.TensorProduct.map (AlgHom.id R (SymmetricAlgebra R B)) r).comp F
      Function.Surjective G ∧
      ∀ {x : X'.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ C.point) [IsAffine x.base],
        let y := (Pseudofunctor.CoGrothendieck.map b).obj x
        let ψ := (Pseudofunctor.CoGrothendieck.map b).map φ ≫ sq.pointMap
        letI := (ψ.base.appTop.hom.comp κ.toRingHom).toAlgebra
        ∃ E : N.carrier.val.obj (op y) ≃+ (A →ₗ[R] Γ(y.base, ⊤)),
          (∀ (m : N.carrier.val.obj (op c.point)) (r : Γ(y.base, ⊤)) v,
            E (r • (show N.carrier.val.obj (op y) from N.carrier.val.map ψ.op m)) v =
              r * ψ.base.appTop (l m v)) ∧
          ∀ (m : N.carrier.val.obj (op y)) (q : D →ₗ[R] Γ(y.base, ⊤)),
            ConePointEquationAt C (fun k => sq.conormalSection (w k)) (stackFiniteLocallyFree_pullbackMap b g)
              (N := stackFiniteLocallyFree_pullback b N) (fun k => N.carrier.val.map sq.pointMap.op (s k)) φ m ↔
            ∃ z : (SymmetricAlgebra R B ⊗[R] J.AssociatedGraded) →ₐ[R] Γ(y.base, ⊤),
              z.comp G = SymmetricAlgebra.lift ((-E m).coprod q) := by
  intro P I R J D κ hκ δ u e σ F hF hι he hep hw hg g₀ hz hs hg₀
  let ma := Module.compHom A κ.toRingHom
  let mb := Module.compHom B κ.toRingHom
  let md := Module.compHom D κ.toRingHom
  obtain ⟨hk, r, hr, surj, hG, test⟩ :=
    regularSpecialization_upperSectionTest hS a c M d hd j hj C.toTarget sq.r cart sq.isPullback
      κ hκ δ u e σ F hF hι he hep g₀ hz hs hg₀
  let ρ := Ideal.AssociatedGraded.map sq.r.appTop.hom hk
  let := @RingHom.toAlgebra R J.AssociatedGraded _ _ (ρ.comp (algebraMap R I.AssociatedGraded))
  refine ⟨hk, r, hr, surj, hG, ?_⟩
  intro x φ hx y ψ
  let alg := (ψ.base.appTop.hom.comp κ.toRingHom).toAlgebra
  have : IsAffine y.base := hx
  obtain ⟨E, J₀, hE, hm⟩ := regularSpecialization_testArrow g ψ l j₀ δ hg κ
  refine ⟨E, hm, ?_⟩
  intro m q
  let T := Over.mk (C.pointBase φ)
  let algT : Algebra R Γ(T.left, ⊤) := alg
  have ht : ∀ z : P, algebraMap R Γ(T.left, ⊤) (Ideal.Quotient.mk I z) =
      (T.hom ≫ sq.h ≫ c.i).appTop z := by
    intro z
    change ψ.base.appTop (κ (Ideal.Quotient.mk I z)) = _
    rw [hκ, ← Category.assoc, Scheme.Hom.comp_appTop]
    have hψ : ψ.base = T.hom ≫ sq.h := by
      change T.hom ≫ sq.pointMap.base = _
      rw [regularSpecialization_pointMapBase]
    rw [hψ]
    rfl
  obtain ⟨points, iff⟩ := test T ht
  refine Iff.trans ?_ (iff (-E m) q)
  let π : Fin n → A → R := fun i v => κ.symm (l (s i) v)
  let u₁ := r.toLinearMap.comp ((Ideal.AssociatedGraded.ofCotangent I).comp u)
  refine regularSpecialization_upperFrameEquation sq w g s φ m (R := R) (H := J.AssociatedGraded) (A := A) (B := B) u₁ δ a₀ π ?_ ?_ E J₀ hE ?_
  · intro z
    change ∑ i, κ (κ.symm (l (s i) z)) • a₀ i = z
    simp only [RingEquiv.apply_symm_apply, ha]
  · intro vals
    refine Iff.trans ?_ (points a₀ vals)
    refine exists_congr fun z => forall_congr' fun i => ?_
    rw [hw, RelativeChartSquare.conormalSection_def]
  · intro i r v
    refine (hm (s i) r v).trans ?_
    change _ = (show Γ(y.base, ⊤) from r) * ψ.base.appTop (κ (κ.symm (l (s i) v)))
    rw [RingEquiv.apply_symm_apply]

end HodgeAtoms.Stack
