module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_iterate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack

/-- A map intertwining two actions also intertwines their selected
projectors when the second selection uses extra squarings. -/
theorem bigJFixed_series_factor {C : Type*} [Category* C] [Preadditive C]
    {A B X Y : C} (P : Retract X A) (L : Retract Y B)
    (s : ∀ Z : C, Z ⟶ Z) (hs : ∀ {U V : C} (f : U ⟶ V), s U ≫ f = f ≫ s V)
    {d : A ⟶ A} {e : B ⟶ B} {f : A ⟶ B} (h : d ≫ f = f ≫ e) (n k : ℕ)
    (hp : bigJFixed_spectral_retract ((fun t : A ⟶ A => t ≫ t)^[k] (d - s A)) P)
    (hl : bigJFixed_spectral_retract ((fun t : B ⟶ B => t ≫ t)^[n+k] (e - s B)) L) :
    f ≫ L.r ≫ L.i = P.r ≫ P.i ≫ f := by
  have ht := bigJFixed_spectral_iterate hp n
  rw [← Function.iterate_add_apply] at ht
  obtain ⟨a,b,c⟩ := (bigJFixed_spectral_retract_iff ..).mp ht
  obtain ⟨i,j,l⟩ := (bigJFixed_spectral_retract_iff ..).mp hl
  refine bigJFixed_projector_compatibility P L _ _ a b i j c l f ?_
  clear a b i j c l ht hl
  generalize n+k = m
  induction m with
  | zero => rw [Function.iterate_zero_apply,Function.iterate_zero_apply,
      Preadditive.sub_comp,Preadditive.comp_sub,h,hs]
  | succ m ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      Category.assoc,ih,← Category.assoc,ih,Category.assoc]

end HodgeAtoms.Stack
