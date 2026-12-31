module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.amplitude_rank.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shift_perfect

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_iso.api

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
open HodgeAtoms.BigJAssembly

/-- Rank balance for a path of node smoothings. Intermediate complexes
are unrestricted. -/
theorem bigJFixed_path_rank (hQ : IsDeligneMumford Q) (r : D[Q] → ℤ)
    (hr : bigJFixed_amplitude_rank hQ r) {L : List D[Q]} {X Y : D[Q]} {d : X ⟶ Y}
    (path : TrianglePath L d)
    (hl : ∀ A ∈ L, ∃ V : DifferentialStackModules Q, Vec[Q] V ∧
      Nonempty ((singleFunctor _ (-1)).obj V ≅ A))
    (hx : PerfectAmplitudeComplex Q hQ X) (hy : PerfectAmplitudeComplex Q hQ Y) :
    r X = (L.map r).sum + r Y := by
  obtain ⟨K,i,j,t,eq,V,hv,⟨e⟩⟩ := bigJFixed_path_total hQ r hr path hl
  rw [← eq]
  exact ((bigJFixed_amplitude_rank_iff ..).mp hr).2.2 t
    (perfectAmplitudeComplex_of_iso e (bigJFixed_shift_perfect hQ V hv)) hx hy

end HodgeAtoms.Stack
