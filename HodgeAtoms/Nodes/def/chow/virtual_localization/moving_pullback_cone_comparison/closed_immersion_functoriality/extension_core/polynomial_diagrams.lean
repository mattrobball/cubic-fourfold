module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_chart
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import Mathlib.Algebra.MvPolynomial.CommRing
public import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_cone
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_centres

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Classical AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open Ideal.extendedReesAlgebra HodgeAtoms.extendedReesAlgebra _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
/-- Polynomial equations for the two marked bundles suffice to supply the conormal diagrams on the associated graded cones. -/
theorem coneSpecialization_polynomialDiagrams {K₀ : Type} [Field K₀]
    {W₁ W₂ V₁ V₂ : StackOver (Spec (.of K₀))}
    {w₁ : StackOver.Hom W₁ V₁} {w₂ : StackOver.Hom W₂ V₂}
    (D₁ : StackDeformationSpace w₁) (D₂ : StackDeformationSpace w₂)
    (CE : ClosedSubstack V₁.X) (CE' : ClosedSubstack V₂.X)
    {N : StackInGroupoids.{0}} (embed : StackInGroupoids.Hom D₁.zero.toStack N)
    (z : StackInGroupoids.Hom D₂.zero.toStack N)
    {R G G' σ δ : Type} [CommRing R] [CommRing G] [CommRing G']
    (I J : Ideal R) (le : I ≤ J) (α : σ → R) (β : δ → R)
    (ha : I = Ideal.span (Set.range α)) (hb : J = I ⊔ Ideal.span (Set.range β))
    (π : I.extendedReesAlgebra →+* G) (π' : J.extendedReesAlgebra →+* G')
    (sur : Function.Surjective π) (sur' : Function.Surjective π')
    (ker : RingHom.ker π = Ideal.span {tInv I}) (ker' : RingHom.ker π' = Ideal.span {tInv J}) :
    let P := MvPolynomial σ (R ⧸ I)
    let Q := MvPolynomial (σ ⊕ δ) (R ⧸ J)
    let c₀ := (MvPolynomial.C (σ := σ)).comp (Ideal.Quotient.mk I)
    let c₁ := (MvPolynomial.C (σ := σ ⊕ δ)).comp (Ideal.Quotient.mk J)
    let K : Ideal P := J.map c₀ ⊔ Ideal.span (Set.range MvPolynomial.X)
    let K' : Ideal Q := Ideal.span (Set.range (fun i : σ => MvPolynomial.X (.inl i)))
    ∀ b : StackInGroupoids.Hom (schemeStack (Spec (.of Q))) N,
    let chart := fun {W V : StackOver (Spec (.of K₀))} {w : StackOver.Hom W V}
      (D : StackDeformationSpace w) (CE : ClosedSubstack V.X)
      {A : Type} [CommRing A] (R : Type) [CommRing R] (J : Ideal R) (f : R →+* A) {Q : Type} [CommRing Q]
      (a : StackInGroupoids.Hom D.zero.toStack N)
      (b : StackInGroupoids.Hom (schemeStack (Spec (.of Q))) N)
      (coord : (Q →+* J.AssociatedGraded) → Prop) =>
    let H := extendedReesAlgebra J
    let t := param J
    let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
    let σ : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (symbol J).toRingHom)
    ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
      (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
      (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
      (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec (.of K₀))))
      (_ : u.vcomp D.parameter = schemeStackMap p)
      (_ : p.appTop (AffineSpace.coord (Spec (.of K₀)) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
      (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
        CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
          ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v),
      ∃ (c : Q →+* J.AssociatedGraded)
        (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap σ).vcomp u)))
        (_ : IsTwoCartesian g (schemeStackMap (Spec.map (CommRingCat.ofHom c))) a b),
          coord c
    (∀ f : P →+* G, (∀ a, f (c₀ a) = π (algebraMap R _ a)) →
      (∀ i z, tInv I * z = algebraMap R _ (α i) → f (MvPolynomial.X i) = π z) →
      chart D₁ CE P K f embed b (fun c =>
        (∀ a, c (c₁ a) = algebraMap P K.AssociatedGraded (c₀ a)) ∧
        (∀ i : σ, ∃ h, c (MvPolynomial.X (.inl i)) =
          Ideal.AssociatedGraded.mk K 1 ⟨MvPolynomial.X i, h⟩) ∧
        (∀ j : δ, ∃ h, c (MvPolynomial.X (.inr j)) =
          Ideal.AssociatedGraded.mk K 1 ⟨c₀ (β j), h⟩))) →
    (∀ g : Q →+* G', (∀ a, g (c₁ a) = π' (algebraMap R _ a)) →
      (∀ i z, tInv J * z = algebraMap R _ (Sum.elim α β i) → g (MvPolynomial.X i) = π' z) →
      chart D₂ CE' Q K' g z b (fun c =>
        (∀ a, c (c₁ a) = algebraMap Q K'.AssociatedGraded (c₁ a)) ∧
        (∀ i : σ, ∃ h, c (MvPolynomial.X (.inl i)) =
          Ideal.AssociatedGraded.mk K' 1 ⟨MvPolynomial.X (.inl i), h⟩) ∧
        (∀ j : δ, c (MvPolynomial.X (.inr j)) =
          algebraMap Q K'.AssociatedGraded (MvPolynomial.X (.inr j))))) →
    let A := (nestedIdeal I J).map π
    let A' := (initialIdeal I J).map π'
    let ambient := fun {W V : StackOver (Spec (.of K₀))} {w : StackOver.Hom W V}
      (D : StackDeformationSpace w) (CE : ClosedSubstack V.X)
      {A : Type} [CommRing A] (K : Ideal A) {Q : Type} [CommRing Q]
      (a : StackInGroupoids.Hom D.zero.toStack N)
      (b : StackInGroupoids.Hom (schemeStack (Spec (.of Q))) N)
      (coord : ∀ (P : CommRingCat.{0}) (J : Ideal P), (P →+* A) → (Q →+* J.AssociatedGraded) → Prop) =>
      ∃ (R : CommRingCat.{0}) (J : Ideal R) (f : R →+* A)
        (_ : Function.Surjective f) (_ : J.map f = K) (_h : J ≤ K.comap f),
    let H := extendedReesAlgebra J
    let t := param J
    let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
    let σ : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (symbol J).toRingHom)
    ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
      (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
      (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
      (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec (.of K₀))))
      (_ : u.vcomp D.parameter = schemeStackMap p)
      (_ : p.appTop (AffineSpace.coord (Spec (.of K₀)) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
      (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
        CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
          ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v),
      ∃ (c : Q →+* J.AssociatedGraded)
        (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap σ).vcomp u)))
        (_ : IsTwoCartesian g (schemeStackMap (Spec.map (CommRingCat.ofHom c))) a b),
          coord R J f c
    (ambient D₁ CE (A) embed b (fun P K f c =>
      (∀ r, ∃ b : P, f b = π (algebraMap (R) (I).extendedReesAlgebra r) ∧
        c (MvPolynomial.C (Ideal.Quotient.mk (J) r)) = algebraMap P K.AssociatedGraded b) ∧
      (∀ i, ∃ (b : P) (_hb : b ∈ K), (∀ z, tInv (I) * z =
        algebraMap (R) (I).extendedReesAlgebra (α i) → f b = π z) ∧
        c (MvPolynomial.X (.inl i)) = Ideal.AssociatedGraded.mk K 1 ⟨b, by simpa using _hb⟩) ∧
      (∀ j, ∃ (b : P) (_hb : b ∈ K), f b = π (algebraMap (R) (I).extendedReesAlgebra (β j)) ∧
        c (MvPolynomial.X (.inr j)) = Ideal.AssociatedGraded.mk K 1 ⟨b, by simpa using _hb⟩))) ∧
    (ambient D₂ CE' (A') z b (fun P K f c =>
      (∀ r, ∃ b : P, f b = π' (algebraMap (R) (J).extendedReesAlgebra r) ∧
        c (MvPolynomial.C (Ideal.Quotient.mk (J) r)) = algebraMap P K.AssociatedGraded b) ∧
      (∀ i, ∃ (b : P) (_hb : b ∈ K), (∀ z, tInv (J) * z =
        algebraMap (R) (J).extendedReesAlgebra (α i) → f b = π' z) ∧
        c (MvPolynomial.X (.inl i)) = Ideal.AssociatedGraded.mk K 1 ⟨b, by simpa using _hb⟩) ∧
      (∀ j, ∃ b : P, (∀ z, tInv (J) * z =
        algebraMap (R) (J).extendedReesAlgebra (β j) → f b = π' z) ∧
        c (MvPolynomial.X (.inr j)) = algebraMap P K.AssociatedGraded b))) := by
  intro P Q c₀ c₁ K K' b chart left right A A' ambient
  have hj : J = Ideal.span (Set.range (Sum.elim α β)) := by
    rw [Set.Sum.elim_range, Ideal.span_union, ← ha, ← hb]
  obtain ⟨f, sf, fc, fx⟩ := coneSpecialization_polynomialCone I α ha π sur ker
  obtain ⟨g, sg, gc, gx⟩ := coneSpecialization_polynomialCone J _ hj π' sur' ker'
  obtain ⟨ek, ek'⟩ := coneSpecialization_polynomialCentres I J le α ha π π' f g fc fx
    (fun i => gx (.inl i))
  constructor
  · refine ⟨.of P, K, f, sf, ek, Ideal.map_le_iff_le_comap.mp ek.le, ?_⟩
    obtain ⟨u, hu, r, hr, p, hp, hpt, hce, c, l, hl, hc, cc, cx, cy⟩ := left f fc fx
    refine ⟨u, hu, r, hr, p, hp, hpt, hce, c, l, hl, hc, fun a => ⟨_, fc a, cc a⟩, ?_, ?_⟩
    · intro i
      obtain ⟨h, e⟩ := cx i
      exact ⟨MvPolynomial.X i, by simpa using h, fx i, e⟩
    · intro j
      obtain ⟨h, e⟩ := cy j
      exact ⟨c₀ (β j), by simpa using h, fc _, e⟩
  · refine ⟨.of Q, K', g, sg, ek', Ideal.map_le_iff_le_comap.mp ek'.le, ?_⟩
    obtain ⟨u, hu, r, hr, p, hp, hpt, hce, c, l, hl, hc, cc, cx, cy⟩ := right g gc gx
    refine ⟨u, hu, r, hr, p, hp, hpt, hce, c, l, hl, hc, fun a => ⟨_, gc a, cc a⟩, ?_, ?_⟩
    · intro i
      obtain ⟨h, e⟩ := cx i
      exact ⟨MvPolynomial.X (.inl i), by simpa using h, gx (.inl i), e⟩
    · exact fun j => ⟨_, gx (.inr j), cy j⟩

end HodgeAtoms.Stack
