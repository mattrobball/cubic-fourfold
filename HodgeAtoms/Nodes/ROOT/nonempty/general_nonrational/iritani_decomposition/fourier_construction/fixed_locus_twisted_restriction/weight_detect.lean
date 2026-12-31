module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.amplitude_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.amplitude_rank.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fiber_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fiber_perfect

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

variable {Q : StackInGroupoids.{0}}
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

/-- A split projection of two-term perfect complexes which is an
isomorphism in degree zero has only a shifted bundle as possible defect.
A detecting family of equal ranks eliminates this defect. -/
theorem bigJFixed_weight_detect (hQ : IsDeligneMumford Q)
    {ι : Type*} (r : ι → D[Q] → ℤ) (laws : ∀ x, bigJFixed_amplitude_rank hQ (r x))
    (detect : ∀ A : DifferentialStackModules Q, Vec[Q] A →
      (∀ x, r x (((singleFunctor _ 0).obj A)⟦(1 : ℤ)⟧) = 0) → IsZero A)
    {X Y : D[Q]} (hx : PerfectAmplitudeComplex Q hQ X) (hy : PerfectAmplitudeComplex Q hQ Y)
    (i : X ⟶ Y) (p : Y ⟶ X) (hi : i ≫ p = 𝟙 X)
    (h₀ : IsIso ((homologyFunctor _ 0).map i)) (he : ∀ x, r x X = r x Y) :
    IsIso i := by
  have inv : IsIso ((homologyFunctor _ 0).map p) := by
    have hh : (homologyFunctor _ 0).map p = inv ((homologyFunctor _ 0).map i) := by
      apply (cancel_epi ((homologyFunctor _ 0).map i)).mp
      rw [← Functor.map_comp,hi,CategoryTheory.Functor.map_id,IsIso.hom_inv_id]
    rw [hh]
    infer_instance
  have epi : Epi ((homologyFunctor _ (-1)).map p) :=
    epi_of_epi_fac (show (homologyFunctor _ (-1)).map i ≫ (homologyFunctor _ (-1)).map p = 𝟙 _
      by rw [← Functor.map_comp,hi,CategoryTheory.Functor.map_id])
  obtain ⟨K,k,d,t⟩ := distinguished_cocone_triangle₁ p
  have hk := bigJFixed_fiber_perfect hQ t hy hx (inferInstanceAs (Epi ((homologyFunctor _ 0).map p)))
  obtain ⟨A,ha,⟨e⟩⟩ := bigJFixed_fiber_bundle hQ t hy hx inv epi
  have hz : IsZero A := by
    apply detect A ha
    intro x
    obtain ⟨iso,_,add⟩ := (bigJFixed_amplitude_rank_iff ..).mp (laws x)
    have eq := add t hk hy hx
    erw [iso (((singleFunctors (DifferentialStackModules Q)).shiftIso 1 (-1) 0
      (by decide)).app A ≪≫ e)]
    have := he x
    omega
  have hp : IsIso p := (Triangle.isZero₁_iff_isIso₂ _ t).mp
    (((singleFunctor _ (-1)).map_isZero hz).of_iso e.symm)
  have ee : i = CategoryTheory.inv p := by
    apply (cancel_mono p).mp
    rw [hi,IsIso.inv_hom_id]
  rw [ee]
  infer_instance

end HodgeAtoms.Stack
