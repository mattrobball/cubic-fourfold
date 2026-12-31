module
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_leg

public section
open CategoryTheory AlgebraicGeometry TauCeti NodeAlgebra
namespace HodgeAtoms.Stack

/-- Transport a refined origin to the old chart and to its parameter
divisor, preserving the chosen lift of the marked test. -/
theorem bigJFixed_marked_origin {P R B L : Type} [CommRing P] [CommRing R] [CommRing B] [CommRing L]
    (t : P) (φ : P →+* R) (f : NodeAlgebra R (φ t) →+* B) (J : Ideal B)
    (h : J = Ideal.span {f (coord (φ t) 0), f (coord (φ t) 1)})
    {Z T W S : Scheme.{0}} (a : Z ⟶ T) [Mono a] (l : Z ⟶ Spec (.of (P ⧸ Ideal.span {t})))
    (ψ : T ⟶ Spec (.of (NodeAlgebra P t)))
    (ha : IsPullback a l ψ (Spec.map (CommRingCat.ofHom (evalZero t).toRingHom)))
    (j : Spec (.of B) ⟶ T) [Etale j]
    (hj : Spec.map (CommRingCat.ofHom f) ≫
      Spec.map (CommRingCat.ofHom (mapRingHom φ (q := t) rfl)) = j ≫ ψ)
    (t' m : L) (r₀ : R →+* L) (hm : r₀ (φ t) = m * t')
    (o : W ⟶ Spec (.of (B ⧸ J))) [Etale o]
    (i : W ⟶ Spec (.of (L ⧸ Ideal.span {t'}))) (v : S ⟶ W) (s : S ⟶ Z) :
    let b := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
    let z := f.comp (algebraMap R (NodeAlgebra R (φ t)))
    let d := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))
    let d' := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t'})))
    (o ≫ b) ≫ Spec.map (CommRingCat.ofHom z) = (i ≫ d') ≫ Spec.map (CommRingCat.ofHom r₀) →
    ((v ≫ o) ≫ b) ≫ j = s ≫ a →
    ∃ (θ : W ⟶ Z) (k : Spec (.of (L ⧸ Ideal.span {t'})) ⟶ Spec (.of (P ⧸ Ideal.span {t}))),
      Etale θ ∧ θ ≫ a = (o ≫ b) ≫ j ∧ v ≫ θ = s ∧ θ ≫ l = i ≫ k ∧
      k ≫ d = d' ≫ Spec.map (CommRingCat.ofHom (r₀.comp φ)) := by
  intro b z d d' ho hv
  obtain ⟨u,hu,hua,hul⟩ := bigJFixed_node_leg t φ f J h a l ψ ha j hj
  have hq : Ideal.span {t} ≤ Ideal.comap (r₀.comp φ) (Ideal.span {t'}) := by
    rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,RingHom.comp_apply,hm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  let k := Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ _ hq))
  have hk : k ≫ d = d' ≫ Spec.map (CommRingCat.ofHom (r₀.comp φ)) := by
    unfold k d d'
    rw [← Spec.map_comp,← Spec.map_comp]
    rfl
  have hd : Mono d := by
    have : AlgebraicGeometry.IsClosedImmersion d := AlgebraicGeometry.IsClosedImmersion.spec_of_surjective
      (CommRingCat.ofHom (Ideal.Quotient.mk _)) Ideal.Quotient.mk_surjective
    infer_instance
  refine ⟨o ≫ u,k,inferInstance,?_,?_,?_,hk⟩
  · rw [Category.assoc,hua,Category.assoc]
  · apply (cancel_mono a).mp
    rw [Category.assoc,Category.assoc,hua,← hv,Category.assoc,Category.assoc]
  · apply (cancel_mono d).mp
    rw [Category.assoc o u,Category.assoc o (u ≫ l),hul,← Category.assoc o,← Category.assoc o,ho,
      Category.assoc i k,hk,← Category.assoc i,Category.assoc (i ≫ d'),← Spec.map_comp]
    rfl
end HodgeAtoms.Stack
