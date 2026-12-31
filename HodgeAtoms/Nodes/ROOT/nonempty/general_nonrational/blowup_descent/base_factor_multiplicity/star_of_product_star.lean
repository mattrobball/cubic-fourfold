module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.root_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.coefficient_hom_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_descent.base_factor_multiplicity.resultant_coprime_multiplicity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.star_condition
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

@[expose] public section

open Polynomial

/-- The algebraic core of the descent step. Let `ψ : R → S` be an injective ring map into a
`ℚ`-algebra domain, `f, g` monic over `R`, and `h_0, …, h_{n-1}`, `k` monic over `S`. If each
resultant `Res(ψ(g), h_j)` is nonzero and the pair `(ψ(f) · ∏ h_j, ψ(g) · k)` satisfies
condition (★), then `(f, g)` satisfies condition (★). -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup_descent.base_factor_multiplicity.star_of_product_star"]
theorem HodgeAtoms.star_of_product_star
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra ℚ S]
    (ψ : R →+* S) (hψ : Function.Injective ψ)
    {f g : R[X]} (hf : f.Monic) (hg : g.Monic)
    {n : ℕ} (h : Fin n → S[X]) (hh : ∀ j, (h j).Monic)
    (k : S[X]) (hk : k.Monic)
    (hres : ∀ j, Polynomial.resultant (g.map ψ) (h j) ≠ 0)
    (hstar : HodgeAtoms.StarCondition (f.map ψ * ∏ j, h j) (g.map ψ * k)
      ((hf.map ψ).mul (monic_prod_of_monic _ _ fun j _ => hh j)) ((hg.map ψ).mul hk)) :
    HodgeAtoms.StarCondition f g hf hg := by
  classical
  suffices hmap : HodgeAtoms.StarCondition (f.map ψ) (g.map ψ) (hf.map ψ) (hg.map ψ) from
    HodgeAtoms.star_dvd_of_map_of_injective ψ hψ hf hg hmap.1 hmap.2.1 hmap.2.2
  by_cases hdeg : (g.map ψ).natDegree = 0
  · have h1 : g.map ψ = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hg.map ψ) hdeg
    refine ⟨?_, ?_, ?_⟩ <;> rw [h1] <;> exact one_dvd _
  have hpos : 0 < (g.map ψ).natDegree := Nat.pos_of_ne_zero hdeg
  have hposG : 0 < (g.map ψ * k).natDegree := by
    rw [(hg.map ψ).natDegree_mul hk]
    omega
  have hprodMonic : (∏ j, h j).Monic := monic_prod_of_monic _ _ fun j _ => hh j
  have hFm : (f.map ψ * ∏ j, h j).Monic := (hf.map ψ).mul hprodMonic
  have hGm : (g.map ψ * k).Monic := (hg.map ψ).mul hk
  have hbig := (HodgeAtoms.triple_root_criterion hFm hGm hposG).1 hstar
  refine (HodgeAtoms.triple_root_criterion (hf.map ψ) (hg.map ψ) hpos).2 ?_
  intro a ha
  have haG : ((g.map ψ * k).map ((algebraMap (FractionRing S) (AlgebraicClosure (FractionRing S))).comp
      (algebraMap S (FractionRing S)))).IsRoot a := by
    rw [Polynomial.map_mul, IsRoot, eval_mul]
    rw [IsRoot] at ha
    rw [ha, zero_mul]
  have h3 := hbig a haG
  have hnot : ∀ j, ¬ ((h j).map ((algebraMap (FractionRing S) (AlgebraicClosure (FractionRing S))).comp
      (algebraMap S (FractionRing S)))).IsRoot a := by
    intro j hj
    have := ((HodgeAtoms.resultant_coprime_multiplicity (f.map ψ) (g.map ψ) (h j)
      (hf.map ψ).ne_zero (hg.map ψ) (hh j) (hres j)).2 a ha).1
    exact this hj
  have hprodNot : ¬ ((∏ j, h j).map ((algebraMap (FractionRing S) (AlgebraicClosure (FractionRing S))).comp
      (algebraMap S (FractionRing S)))).IsRoot a := by
    rw [Polynomial.map_prod, IsRoot, eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun j _ => hnot j
  rw [Polynomial.map_mul, rootMultiplicity_mul, rootMultiplicity_eq_zero hprodNot, add_zero] at h3
  · exact h3
  · rw [← Polynomial.map_mul]
    exact (hFm.map _).ne_zero
