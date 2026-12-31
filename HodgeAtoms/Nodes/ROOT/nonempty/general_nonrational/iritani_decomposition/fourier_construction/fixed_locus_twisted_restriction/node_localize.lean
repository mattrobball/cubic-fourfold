module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_transition
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.RingTheory.Spectrum.Prime.Topology

public section
open CategoryTheory AlgebraicGeometry TauCeti NodeAlgebra
namespace HodgeAtoms

/-- Around a chosen test point the ratio of smoothing parameters is regular,
and on the refined test it equals the mixed coefficient of the same coordinates. -/
theorem bigJFixed_node_localize {R B S : Type} [CommRing R] [CommRing B] [CommRing S]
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
      e (q (a*c)) = 0 ∧ e (q (b*d)) = 0 ∧ k m = e (q (a*d+b*c)) := by
  intro z x y
  obtain ⟨a,b,c,d,s,r,h₁,h₂,hs,hr,H⟩ := bigJFixed_node_transition t u ht f g h q hx hy p.asIdeal p.isPrime.ne_top
  let L := Localization.Away s
  let A := Localization.Away (q (z s))
  let l := algebraMap R L
  let e := algebraMap S A
  have hl : IsUnit (l s) := IsLocalization.Away.algebraMap_isUnit s
  have he : IsUnit ((e.comp q) (z s)) := IsLocalization.Away.algebraMap_isUnit (q (z s))
  let k : L →+* A := IsLocalization.Away.lift s (g := (e.comp q).comp z) he
  have hk (r : R) : k (l r) = e (q (z r)) := IsLocalization.Away.lift_eq s (g := (e.comp q).comp z) he r
  obtain ⟨m,hm⟩ := (show l s ∣ l r from hl.dvd)
  obtain ⟨hac,hbd,hM⟩ := H (e.comp q) (by simp [hx]) (by simp [hy]) he
  refine ⟨a,b,c,d,L,A,_,_,l,e,k,m,?_,?_,?_,RingHom.ext hk,?_,h₁,h₂,hac,hbd,?_⟩
  · unfold l L; infer_instance
  · unfold e A; infer_instance
  · unfold e
    rw [PrimeSpectrum.localization_away_comap_range A (q (z s))]
    exact hs
  · apply hl.mul_right_inj.mp
    rw [← map_mul,hr,map_mul,hm,mul_assoc]
  · apply he.mul_right_inj.mp
    change e (q (z s)) * k m = e (q (z s)) * _
    rw [← hk,← map_mul,← hm,hk,hk]
    exact hM
end HodgeAtoms
