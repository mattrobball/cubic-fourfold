module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_path_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_comb
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
open HodgeAtoms.BigJAssembly

/-- Rank balance at the end of a comb whose arrows into the summands are
epimorphisms, for the diagonal operator on the biproduct of the summands. -/
theorem bigJFixed_point_comb_rank {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (good : D[Q] → Prop) (s : ∀ X : D[Q], X ⟶ X)
    (hs : ∀ {X Y : D[Q]} (f : X ⟶ Y), s X ≫ f = f ≫ s Y) (h0 : good 0)
    {n : ℕ} (Pi Gi : Fin n → D[Q]) (τ : ∀ i, Gi i ⟶ Pi i) [∀ i, Epi (τ i)]
    (li : ∀ i, Gi i ⟶ Gi i)
    {G B : D[Q]} {tB : G ⟶ B} {l : G ⟶ G} {L : List D[Q]} {d : B ⟶ ⨁ Pi}
    (h : BigJFixedDomainChain good s tB l L d
      (BigJFixedCombTracked (fun k => τ k ≫ biproduct.ι Pi k) li))
    (u : B ⟶ B) (hu : tB ≫ u = l ≫ tB)
    (vi : ∀ i, Pi i ⟶ Pi i) (hvi : ∀ i, τ i ≫ vi i = li i ≫ τ i)
    {U V : D[Q]} (P : Retract U B) (T : Retract V (⨁ Pi))
    (hP : bigJFixed_spectral_retract
      (((u - s B) ≫ (u - s B)) ≫ ((u - s B) ≫ (u - s B))) P)
    (hT : bigJFixed_spectral_retract
      (((biproduct.map vi - s (⨁ Pi)) ≫ (biproduct.map vi - s (⨁ Pi))) ≫
        ((biproduct.map vi - s (⨁ Pi)) ≫ (biproduct.map vi - s (⨁ Pi)))) T)
    (hB : PerfectAmplitudeComplex Q hQ B) (hY : PerfectAmplitudeComplex Q hQ (⨁ Pi))
    (hl : ∀ A ∈ L, ∃ M : DifferentialStackModules Q, Vec[Q] M ∧
      Nonempty ((singleFunctor _ (-1)).obj M ≅ A))
    (r : D[Q] → ℤ) (hr : bigJFixed_amplitude_rank hQ r) :
    r U = (L.map r).sum + r V := by
  refine bigJFixed_point_path_rank hQ good s hs h0 h u (biproduct.map vi) hu ?_
    (fun f hf => bigJFixed_domainComb_epi Pi Gi τ li f hf) P T hP hT hB hY hl r hr
  rintro X t w ⟨k⟩
  rw [Category.assoc, biproduct.ι_map, reassoc_of% (hvi k)]

end HodgeAtoms.Stack
