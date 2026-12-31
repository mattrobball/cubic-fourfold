module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_chain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_path
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_retract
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

/-- Rank balance at the end of an equivariant chain whose tracked arrows
are jointly epimorphic. The summands of the start and of the end on which
the fourth power of the difference from the scalar vanishes, with
invertible fourth power off them, have ranks that differ by the ranks of
the fibres of the chain. -/
theorem bigJFixed_point_path_rank {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (good : D[Q] → Prop) (s : ∀ X : D[Q], X ⟶ X)
    (hs : ∀ {X Y : D[Q]} (f : X ⟶ Y), s X ≫ f = f ≫ s Y) (h0 : good 0)
    {G B Y : D[Q]} {tB : G ⟶ B} {l : G ⟶ G} {L : List D[Q]} {d : B ⟶ Y}
    {𝒯 : ∀ X : D[Q], (X ⟶ Y) → (X ⟶ X) → Prop}
    (h : BigJFixedDomainChain good s tB l L d 𝒯)
    (u : B ⟶ B) (v : Y ⟶ Y) (hu : tB ≫ u = l ≫ tB)
    (hv : ∀ (X : D[Q]) (τ : X ⟶ Y) (w : X ⟶ X), 𝒯 X τ w → τ ≫ v = w ≫ τ)
    (hepi : ∀ f : Y ⟶ Y,
      (∀ (X : D[Q]) (τ : X ⟶ Y) (w : X ⟶ X), 𝒯 X τ w → τ ≫ f = 0) → f = 0)
    {U V : D[Q]} (P : Retract U B) (T : Retract V Y)
    (hP : bigJFixed_spectral_retract
      (((u - s B) ≫ (u - s B)) ≫ ((u - s B) ≫ (u - s B))) P)
    (hT : bigJFixed_spectral_retract
      (((v - s Y) ≫ (v - s Y)) ≫ ((v - s Y) ≫ (v - s Y))) T)
    (hB : PerfectAmplitudeComplex Q hQ B) (hY : PerfectAmplitudeComplex Q hQ Y)
    (hl : ∀ A ∈ L, ∃ M : DifferentialStackModules Q, Vec[Q] M ∧
      Nonempty ((singleFunctor _ (-1)).obj M ≅ A))
    (r : D[Q] → ℤ) (hr : bigJFixed_amplitude_rank hQ r) :
    r U = (L.map r).sum + r V := by
  have hp := bigJFixed_path_square (bigJFixed_path_square
    (bigJFixed_point_path good s hs h0 h u v hu hv hepi))
  obtain ⟨pp, pr, ip⟩ := (bigJFixed_spectral_retract_iff _ P).mp hP
  obtain ⟨qp, qr, iq⟩ := (bigJFixed_spectral_retract_iff _ T).mp hT
  exact bigJFixed_path_rank hQ r hr (bigJFixed_path_restrict hp P T pp pr ip qp qr iq) hl
    (perfectAmplitudeComplex_of_retract P hB) (perfectAmplitudeComplex_of_retract T hY)

end HodgeAtoms.Stack
