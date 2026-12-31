module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_localize
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_leg
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.RingTheory.Spectrum.Prime.Topology

public section
open CategoryTheory AlgebraicGeometry TauCeti NodeAlgebra
namespace HodgeAtoms

/-- A single étale origin over a regular principal divisor works for both
coordinate charts, carries the given test after shrinking and realizes the
mixed coefficient as the restricted parameter ratio. -/
theorem bigJFixed_node_common {R B S : Type} [CommRing R] [CommRing B] [CommRing S]
    (t u : R) (ht : IsSMulRegular R t)
    (f : NodeAlgebra R t →+* B) (g : NodeAlgebra R u →+* B)
    [Etale (Spec.map (CommRingCat.ofHom f))] [Etale (Spec.map (CommRingCat.ofHom g))]
    (h : Spec.map (CommRingCat.ofHom f) ≫ Spec.algebraMap R (NodeAlgebra R t) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.algebraMap R (NodeAlgebra R u))
    (q : B →+* S) (hx : q (f (coord t 0)) = 0) (hy : q (f (coord t 1)) = 0)
    (p : PrimeSpectrum S) :
    let z := f.comp (algebraMap R (NodeAlgebra R t))
    let x := f (coord t 0)
    let y := f (coord t 1)
    ∃ (a b c d : B) (L A : Type) (_ : CommRing L) (_ : CommRing A)
      (l : R →+* L) (e : S →+* A) (k : L →+* A) (m : L),
      IsOpenImmersion (Spec.map (CommRingCat.ofHom l)) ∧
      IsOpenImmersion (Spec.map (CommRingCat.ofHom e)) ∧ p ∈ Set.range (PrimeSpectrum.comap e) ∧
      k.comp l = (e.comp q).comp z ∧ l u = m * l t ∧
      g (coord u 0) = a*x + b*y ∧ g (coord u 1) = c*x + d*y ∧
      e (q (a*c)) = 0 ∧ e (q (b*d)) = 0 ∧ k m = e (q (a*d+b*c)) ∧
      IsSMulRegular L (l t) ∧
      ∃ (J : Ideal B) (W : Scheme.{0}) (o : W ⟶ Spec (.of (B ⧸ J)))
        (i : W ⟶ Spec (.of (L ⧸ Ideal.span {l t}))) (v : Spec (.of A) ⟶ W),
        let b₀ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
        let d₀ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {l t})))
        J = Ideal.span {x,y} ∧ J = Ideal.span {g (coord u 0),g (coord u 1)} ∧
        Etale o ∧ Etale i ∧ (o ≫ b₀) ≫ Spec.map (CommRingCat.ofHom z) =
          (i ≫ d₀) ≫ Spec.map (CommRingCat.ofHom l) ∧
        (v ≫ o) ≫ b₀ = Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom q) ∧
        (v ≫ i) ≫ d₀ = Spec.map (CommRingCat.ofHom k) := by
  intro z x y
  obtain ⟨a,b,c,d,L,A,_,_,l,e,k,m,hl,he,hp,hk,hm,h₁,h₂,hac,hbd,hM⟩ :=
    bigJFixed_node_localize t u ht f g h q hx hy p
  have hr : IsSMulRegular L (l t) := by
    have hf : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom l)) := inferInstance
    have hφ : l.Flat := (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Flat)).mp hf
    let := l.toAlgebra
    have : Module.Flat R L := hφ
    change IsSMulRegular L (algebraMap R L t)
    exact (isSMulRegular_algebraMap_iff L).mpr
      (Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.mp ht))
  refine ⟨a,b,c,d,L,A,_,_,l,e,k,m,hl,he,hp,hk,hm,h₁,h₂,hac,hbd,hM,hr,?_⟩
  let J : Ideal B := Ideal.span {x,y}
  obtain ⟨r,hr,hra⟩ := bigJFixed_node_origin t f J rfl
  have er := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) hr
    (inferInstanceAs (Etale (Spec.map (CommRingCat.ofHom f))))
  have hj : J ≤ RingHom.ker q := by
    rw [show J = Ideal.span {x,y} from rfl, Ideal.span_le]
    intro m h'
    rcases h' with rfl|h'
    · exact hx
    rw [Set.mem_singleton_iff] at h'
    exact h'.symm ▸ hy
  let q' := Ideal.Quotient.lift J q hj
  let w := Spec.map (CommRingCat.ofHom (e.comp q'))
  let b₀ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  let d₁ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))
  have hd : Spec.map (CommRingCat.ofHom r) ≫ d₁ = b₀ ≫ Spec.map (CommRingCat.ofHom z) := by
    unfold d₁ b₀
    rw [← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    exact hra a
  have hw : w ≫ b₀ = Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom q) := by
    unfold w b₀
    rw [← Spec.map_comp,← Spec.map_comp]
    rfl
  have hw' : (w ≫ Spec.map (CommRingCat.ofHom r)) ≫ d₁ =
      Spec.map (CommRingCat.ofHom k) ≫ Spec.map (CommRingCat.ofHom l) := by
    rw [Category.assoc,hd,← Category.assoc,hw,← Spec.map_comp,← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext hk.symm
  obtain ⟨W,o,i,v,ho,hi,H,H',H''⟩ := bigJFixed_node_divisor t l _ w _ hw'
  refine ⟨J,W,o,i,v,rfl,bigJFixed_node_overlap t u f g h,ho,hi,?_,?_,H''⟩
  · rw [Category.assoc,← hd,← Category.assoc]
    exact H
  · rw [H']
    exact hw
end HodgeAtoms
