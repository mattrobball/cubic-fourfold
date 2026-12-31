module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_specialize
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_baseChange

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti NodeAlgebra
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Specialize a common neighbourhood on a marked test, retaining both
étale projections, the section, the coordinate change and its mixed term. -/
theorem bigJFixed_marked_specialization {P₁ P₂ R₁ R₂ B₁ B₂ S A : Type}
    [CommRing P₁] [CommRing P₂] [CommRing R₁] [CommRing R₂]
    [CommRing B₁] [CommRing B₂] [CommRing S] [CommRing A]
    [Algebra R₁ B₁] [Algebra R₂ B₂] {T₁ T₂ L : Scheme.{0}} [IsAffine L]
    (z : Spec (.of S) ⟶ L) (r : Spec (.of A) ⟶ L)
    (q : S →+* A) (hq : Spec.map (CommRingCat.ofHom q) ≫ z = r)
    (t₁ : P₁) (φ₁ : P₁ →+* R₁) (hφ₁ : φ₁ t₁ = 0)
    (x₁ y₁ : B₁) (hxy₁ : x₁*y₁ = 0) (σ₁ : B₁ →ₐ[R₁] R₁)
    (ψ₁ : T₁ ⟶ Spec (.of (NodeAlgebra P₁ t₁))) (u₁ : Spec (.of B₁) ⟶ T₁)
    (cart₁ : IsPullback u₁ (Spec.map (CommRingCat.ofHom
      (NodeAlgebra.lift (0 : R₁) x₁ y₁ (by rw [hxy₁,map_zero])).toRingHom)) ψ₁
      (Spec.map (CommRingCat.ofHom (mapRingHom φ₁ hφ₁))))
    (b₁ : L ⟶ Spec (.of P₁)) [Etale b₁] (j₁ : Spec (.of S) ⟶ T₁) [Etale j₁]
    (hj₁ : j₁ ≫ ψ₁ ≫ Spec.algebraMap P₁ (NodeAlgebra P₁ t₁) = z ≫ b₁)
    (f₁ : NodeAlgebra P₁ t₁ →+* S) (hf₁ : Spec.map (CommRingCat.ofHom f₁) = j₁ ≫ ψ₁)
    (g₁ : Spec (.of A) ⟶ Spec (.of R₁)) [Etale g₁]
    (hg₁ : g₁ ≫ Spec.map (CommRingCat.ofHom φ₁) = r ≫ b₁)
    (hσ₁ : Spec.map (CommRingCat.ofHom q) ≫ j₁ =
      g₁ ≫ Spec.map (CommRingCat.ofHom σ₁.toRingHom) ≫ u₁)
    (t₂ : P₂) (φ₂ : P₂ →+* R₂) (hφ₂ : φ₂ t₂ = 0)
    (x₂ y₂ : B₂) (hxy₂ : x₂*y₂ = 0) (σ₂ : B₂ →ₐ[R₂] R₂)
    (ψ₂ : T₂ ⟶ Spec (.of (NodeAlgebra P₂ t₂))) (u₂ : Spec (.of B₂) ⟶ T₂)
    (cart₂ : IsPullback u₂ (Spec.map (CommRingCat.ofHom
      (NodeAlgebra.lift (0 : R₂) x₂ y₂ (by rw [hxy₂,map_zero])).toRingHom)) ψ₂
      (Spec.map (CommRingCat.ofHom (mapRingHom φ₂ hφ₂))))
    (b₂ : L ⟶ Spec (.of P₂)) [Etale b₂] (j₂ : Spec (.of S) ⟶ T₂) [Etale j₂]
    (hj₂ : j₂ ≫ ψ₂ ≫ Spec.algebraMap P₂ (NodeAlgebra P₂ t₂) = z ≫ b₂)
    (f₂ : NodeAlgebra P₂ t₂ →+* S) (hf₂ : Spec.map (CommRingCat.ofHom f₂) = j₂ ≫ ψ₂)
    (g₂ : Spec (.of A) ⟶ Spec (.of R₂)) [Etale g₂]
    (hg₂ : g₂ ≫ Spec.map (CommRingCat.ofHom φ₂) = r ≫ b₂)
    (hσ₂ : Spec.map (CommRingCat.ofHom q) ≫ j₂ =
      g₂ ≫ Spec.map (CommRingCat.ofHom σ₂.toRingHom) ≫ u₂)
    (a b c d : S)
    (hx : f₂ (coord t₂ 0) = a*f₁ (coord t₁ 0) + b*f₁ (coord t₁ 1))
    (hy : f₂ (coord t₂ 1) = c*f₁ (coord t₁ 0) + d*f₁ (coord t₁ 1))
    (hac : q (a*c) = 0) (hbd : q (b*d) = 0) :
    ∃ (V : Type) (_ : CommRing V) (_ : Algebra A V) (τ : V →ₐ[A] A)
      (m₁ : B₁ →+* V) (m₂ : B₂ →+* V) (l : S →+* V),
      let h₁ := Spec.map (CommRingCat.ofHom m₁)
      let h₂ := Spec.map (CommRingCat.ofHom m₂)
      let p := Spec.algebraMap A V
      let δ := Spec.map (CommRingCat.ofHom τ.toRingHom)
      let y := Spec.map (CommRingCat.ofHom l)
      Etale h₁ ∧ Etale h₂ ∧ h₁ ≫ u₁ = y ≫ j₁ ∧ h₂ ≫ u₂ = y ≫ j₂ ∧
      h₁ ≫ Spec.algebraMap R₁ B₁ = p ≫ g₁ ∧ h₂ ≫ Spec.algebraMap R₂ B₂ = p ≫ g₂ ∧
      δ ≫ h₁ = g₁ ≫ Spec.map (CommRingCat.ofHom σ₁.toRingHom) ∧
      δ ≫ h₂ = g₂ ≫ Spec.map (CommRingCat.ofHom σ₂.toRingHom) ∧
      y ≫ z = p ≫ r ∧ δ ≫ y = Spec.map (CommRingCat.ofHom q) ∧
      m₂ x₂ = l a*m₁ x₁ + l b*m₁ y₁ ∧ m₂ y₂ = l c*m₁ x₁ + l d*m₁ y₁ ∧
      τ (l a*l c) = 0 ∧ τ (l b*l d) = 0 ∧ τ (l a*l d+l b*l c) = q (a*d+b*c) := by
  let U := pullback z r
  let V := Γ(U,⊤)
  obtain ⟨p,hp⟩ := Spec.map_surjective (U.isoSpec.inv ≫ pullback.snd z r)
  obtain ⟨l,hl⟩ := Spec.map_surjective (U.isoSpec.inv ≫ pullback.fst z r)
  let := p.hom.toAlgebra
  have hu : IsPullback (Spec.map l) (Spec.algebraMap A V) z r := by
    change IsPullback (Spec.map l) (Spec.map p) z r
    rw [hl,hp]
    exact (IsPullback.of_hasPullback z r).of_iso U.isoSpec (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  let δ := hu.lift (Spec.map (CommRingCat.ofHom q)) (𝟙 _) (hq.trans (Category.id_comp _).symm)
  obtain ⟨t,ht⟩ := Spec.map_surjective δ
  have hs : Spec.map t ≫ Spec.map l = Spec.map (CommRingCat.ofHom q) := by rw [ht]; exact hu.lift_fst _ _ _
  have hd : Spec.map t ≫ Spec.algebraMap A V = 𝟙 _ := by rw [ht]; exact hu.lift_snd _ _ _
  have H := hd
  unfold Spec.algebraMap at H
  rw [← Spec.map_comp,← Spec.map_id] at H
  let τ : V →ₐ[A] A := { t.hom with
    commutes' := fun w => ConcreteCategory.congr_hom (Spec.map_injective H) w }
  obtain ⟨m₁,e₁,u₁',p₁,s₁,X,Y⟩ := bigJFixed_node_specialize t₁ φ₁ hφ₁ x₁ y₁ hxy₁ σ₁ ψ₁ u₁ cart₁
    b₁ j₁ z hj₁ f₁ hf₁ r g₁ hg₁ l.hom τ hu hd (by
      change Spec.map t ≫ Spec.map l ≫ j₁ = _
      rw [← Category.assoc,hs,hσ₁])
  obtain ⟨m₂,e₂,u₂',p₂,s₂,X',Y'⟩ := bigJFixed_node_specialize t₂ φ₂ hφ₂ x₂ y₂ hxy₂ σ₂ ψ₂ u₂ cart₂
    b₂ j₂ z hj₂ f₂ hf₂ r g₂ hg₂ l.hom τ hu hd (by
      change Spec.map t ≫ Spec.map l ≫ j₂ = _
      rw [← Category.assoc,hs,hσ₂])
  have hs₀ := hs
  rw [← Spec.map_comp] at hs
  have hv (a : S) : τ (l.hom a) = q a := ConcreteCategory.congr_hom (Spec.map_injective hs) a
  refine ⟨V,_,_,τ,m₁,m₂,l.hom,e₁,e₂,u₁',u₂',p₁,p₂,s₁,s₂,hu.w,?_,?_,?_,?_,?_,?_⟩
  · exact hs₀
  · rw [X',hx,map_add,map_mul,map_mul,X,Y]
  · rw [Y',hy,map_add,map_mul,map_mul,X,Y]
  · rw [← map_mul,hv,hac]
  · rw [← map_mul,hv,hbd]
  · rw [← map_mul,← map_mul,← map_add,hv]
end HodgeAtoms.Stack
