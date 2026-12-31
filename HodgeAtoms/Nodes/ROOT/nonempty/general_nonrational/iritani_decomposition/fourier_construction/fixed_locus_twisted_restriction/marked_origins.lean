module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_common
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_refine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_origin

public section
open CategoryTheory AlgebraicGeometry TauCeti NodeAlgebra
namespace HodgeAtoms.Stack

/-- A test of two ambient node models refines to one regular divisor,
with compatible maps of origin charts, lifted test, and parameter ratio. -/
theorem bigJFixed_marked_origins {P₁ P₂ R B S : Type}
    [CommRing P₁] [CommRing P₂] [CommRing R] [CommRing B] [CommRing S]
    {Z₁ T₁ Z₂ T₂ : Scheme.{0}}
    (t₁ : P₁) (ht₁ : IsSMulRegular P₁ t₁)
    (a₁ : Z₁ ⟶ T₁) [Mono a₁] (l₁ : Z₁ ⟶ Spec (.of (P₁ ⧸ Ideal.span {t₁})))
    (ψ₁ : T₁ ⟶ Spec (.of (NodeAlgebra P₁ t₁))) [Etale ψ₁]
    (ha₁ : IsPullback a₁ l₁ ψ₁ (Spec.map (CommRingCat.ofHom (evalZero t₁).toRingHom)))
    (t₂ : P₂) (ht₂ : IsSMulRegular P₂ t₂)
    (a₂ : Z₂ ⟶ T₂) [Mono a₂] (l₂ : Z₂ ⟶ Spec (.of (P₂ ⧸ Ideal.span {t₂})))
    (ψ₂ : T₂ ⟶ Spec (.of (NodeAlgebra P₂ t₂))) [Etale ψ₂]
    (ha₂ : IsPullback a₂ l₂ ψ₂ (Spec.map (CommRingCat.ofHom (evalZero t₂).toRingHom)))
    (r₁ : Spec (.of R) ⟶ Spec (.of P₁)) (r₂ : Spec (.of R) ⟶ Spec (.of P₂)) [Etale r₁] [Etale r₂]
    (j₁ : Spec (.of B) ⟶ T₁) (j₂ : Spec (.of B) ⟶ T₂) [Etale j₁] [Etale j₂]
    (z : Spec (.of B) ⟶ Spec (.of R))
    (hj₁ : j₁ ≫ ψ₁ ≫ Spec.algebraMap P₁ (NodeAlgebra P₁ t₁) = z ≫ r₁)
    (hj₂ : j₂ ≫ ψ₂ ≫ Spec.algebraMap P₂ (NodeAlgebra P₂ t₂) = z ≫ r₂)
    (w : Spec (.of S) ⟶ Spec (.of B)) (s₁ : Spec (.of S) ⟶ Z₁) (s₂ : Spec (.of S) ⟶ Z₂)
    (hw₁ : w ≫ j₁ = s₁ ≫ a₁) (hw₂ : w ≫ j₂ = s₂ ≫ a₂) (p : PrimeSpectrum S) :
    ∃ (f₁ : NodeAlgebra P₁ t₁ →+* B) (f₂ : NodeAlgebra P₂ t₂ →+* B)
      (a b c d : B) (L A : Type) (_ : CommRing L) (_ : CommRing A)
      (r : R →+* L) (e : S →+* A) (k : L →+* A) (m t : L)
      (φ₁ : P₁ →+* L) (φ₂ : P₂ →+* L) (q : B →+* S),
      let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))
      let i₁ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t₁})))
      let i₂ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t₂})))
      let E := Spec.map (CommRingCat.ofHom e)
      let D := Spec.map (CommRingCat.ofHom r)
      Spec.map (CommRingCat.ofHom f₁) = j₁ ≫ ψ₁ ∧ Spec.map (CommRingCat.ofHom f₂) = j₂ ≫ ψ₂ ∧
      Spec.map (CommRingCat.ofHom q) = w ∧ IsOpenImmersion D ∧ IsOpenImmersion E ∧
      p ∈ Set.range E ∧ Spec.map (CommRingCat.ofHom k) ≫ D = (E ≫ w) ≫ z ∧
      Spec.map (CommRingCat.ofHom φ₁) = D ≫ r₁ ∧ Spec.map (CommRingCat.ofHom φ₂) = D ≫ r₂ ∧
      IsSMulRegular L t ∧ φ₁ t₁ = t ∧ φ₂ t₂ = m*t ∧
      f₂ (coord t₂ 0) = a*f₁ (coord t₁ 0) + b*f₁ (coord t₁ 1) ∧
      f₂ (coord t₂ 1) = c*f₁ (coord t₁ 0) + d*f₁ (coord t₁ 1) ∧
      e (q (a*c)) = 0 ∧ e (q (b*d)) = 0 ∧ k m = e (q (a*d+b*c)) ∧
    ∃ (W : Scheme.{0}) (o : W ⟶ Spec (.of B)) (l : W ⟶ Spec (.of (L ⧸ Ideal.span {t})))
      (v : Spec (.of A) ⟶ W) (θ₁ : W ⟶ Z₁) (θ₂ : W ⟶ Z₂)
      (h₁ : Spec (.of (L ⧸ Ideal.span {t})) ⟶ Spec (.of (P₁ ⧸ Ideal.span {t₁})))
      (h₂ : Spec (.of (L ⧸ Ideal.span {t})) ⟶ Spec (.of (P₂ ⧸ Ideal.span {t₂}))),
      Etale l ∧ Etale θ₁ ∧ Etale θ₂ ∧ o ≫ z = (l ≫ i) ≫ D ∧ v ≫ o = E ≫ w ∧
      (v ≫ l) ≫ i = Spec.map (CommRingCat.ofHom k) ∧
      θ₁ ≫ a₁ = o ≫ j₁ ∧ θ₂ ≫ a₂ = o ≫ j₂ ∧ v ≫ θ₁ = E ≫ s₁ ∧ v ≫ θ₂ = E ≫ s₂ ∧
      θ₁ ≫ l₁ = l ≫ h₁ ∧ θ₂ ≫ l₂ = l ≫ h₂ ∧
      h₁ ≫ i₁ = i ≫ Spec.map (CommRingCat.ofHom φ₁) ∧ h₂ ≫ i₂ = i ≫ Spec.map (CommRingCat.ofHom φ₂) := by
  obtain ⟨φ,f,hφ,ht,hf,hz,hj⟩ := bigJFixed_node_refine t₁ ht₁ r₁ z (j₁ ≫ ψ₁)
    (by rw [Category.assoc,hj₁])
  obtain ⟨ρ,g,hρ,_,hg,hz',hj'⟩ := bigJFixed_node_refine t₂ ht₂ r₂ z (j₂ ≫ ψ₂)
    (by rw [Category.assoc,hj₂])
  obtain ⟨q,rfl⟩ := Spec.map_surjective w
  obtain ⟨o,ho⟩ := Spec.map_surjective (s₁ ≫ l₁)
  have H (i : Fin 2) : q.hom (f (coord (φ t₁) i)) = 0 := by
    have h := congrArg (fun a => Spec.map q ≫ a) hj
    rw [← Category.assoc _ j₁,hw₁,Category.assoc,ha₁.w,← Category.assoc s₁,← ho,
      ← Spec.map_comp,← Spec.map_comp,← Spec.map_comp] at h
    have h' := ConcreteCategory.congr_hom (Spec.map_injective h) (coord t₁ i)
    change q.hom (f (mapRingHom φ (q := t₁) rfl (coord t₁ i))) = o.hom (evalZero t₁ (coord t₁ i)) at h'
    simpa using h'
  obtain ⟨a,b,c,d,L,A,_,_,r,e,k,m,hr,he,hp,hk,hm,hx,hy,hac,hbd,hM,reg,
    J,W,O,l,v,hJ,hJ',hO,hl,hzO,hv,hv'⟩ :=
    bigJFixed_node_common _ _ ht f g (hz.trans hz'.symm) q.hom (H 0) (H 1) p
  let F := f.comp (mapRingHom φ (q := t₁) rfl)
  let G := g.comp (mapRingHom ρ (q := t₂) rfl)
  have hF : Spec.map (CommRingCat.ofHom F) = j₁ ≫ ψ₁ := by rw [← hj,← Spec.map_comp]; rfl
  have hG : Spec.map (CommRingCat.ofHom G) = j₂ ≫ ψ₂ := by rw [← hj',← Spec.map_comp]; rfl
  have hZ : Spec.map (CommRingCat.ofHom (f.comp (algebraMap R _))) = z := by
    rw [← hz]; unfold Spec.algebraMap; rw [← Spec.map_comp]; rfl
  have hZ' : Spec.map (CommRingCat.ofHom (g.comp (algebraMap R _))) = z := by
    rw [← hz']; unfold Spec.algebraMap; rw [← Spec.map_comp]; rfl
  rw [hZ] at hzO
  let E := Spec.map (CommRingCat.ofHom e)
  obtain ⟨θ₁,h₁,H₁,H₂,H₃,H₄,H₅⟩ := bigJFixed_marked_origin t₁ φ f J hJ a₁ l₁ ψ₁ ha₁ j₁ hj
    (r (φ t₁)) 1 r (one_mul _).symm O l v (E ≫ s₁) (by rw [hZ]; exact hzO)
    (by erw [hv,Category.assoc,hw₁,Category.assoc])
  obtain ⟨θ₂,h₂,K₁,K₂,K₃,K₄,K₅⟩ := bigJFixed_marked_origin t₂ ρ g J hJ' a₂ l₂ ψ₂ ha₂ j₂ hj'
    (r (φ t₁)) m r hm O l v (E ≫ s₂) (by rw [hZ']; exact hzO)
    (by erw [hv,Category.assoc,hw₂,Category.assoc])
  refine ⟨F,G,a,b,c,d,L,A,_,_,r,e,k,m,r (φ t₁),r.comp φ,r.comp ρ,q.hom,
    hF,hG,rfl,hr,he,hp,?_,?_,?_,reg,rfl,hm,?_,?_,hac,hbd,hM,W,_,l,v,θ₁,θ₂,h₁,h₂,
    hl,H₁,K₁,hzO,?_,hv',H₂,K₂,H₃,K₃,H₄,K₄,H₅,K₅⟩
  · rw [← hZ,← Spec.map_comp,← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hk)
  · rw [← hφ,← Spec.map_comp]; rfl
  · rw [← hρ,← Spec.map_comp]; rfl
  · simpa only [F,G,RingHom.comp_apply,mapRingHom_coord] using hx
  · simpa only [F,G,RingHom.comp_apply,mapRingHom_coord] using hy
  · rw [← Category.assoc]
    exact hv
end HodgeAtoms.Stack
