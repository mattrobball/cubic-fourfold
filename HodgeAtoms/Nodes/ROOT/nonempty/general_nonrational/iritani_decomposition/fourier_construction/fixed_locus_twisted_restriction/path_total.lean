module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.amplitude_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_path
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.amplitude_rank.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shift_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shift_extension

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free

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
open scoped ZeroObject
open HodgeAtoms.BigJAssembly

/-- Combine all the smoothing fibres into a single shifted bundle.
Only the two ends of the original path need amplitude bounds for the
subsequent rank calculation. -/
theorem bigJFixed_path_total (hQ : IsDeligneMumford Q) (r : D[Q] → ℤ)
    (hr : bigJFixed_amplitude_rank hQ r) {L : List D[Q]} {X Y : D[Q]} {d : X ⟶ Y}
    (path : TrianglePath L d)
    (hl : ∀ A ∈ L, ∃ V : DifferentialStackModules Q, Vec[Q] V ∧
      Nonempty ((singleFunctor _ (-1)).obj V ≅ A)) :
    ∃ (K : D[Q]) (i : K ⟶ X) (j : Y ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk i d j ∈ distTriang _ ∧ r K = (L.map r).sum ∧
      ∃ V : DifferentialStackModules Q, Vec[Q] V ∧ Nonempty ((singleFunctor _ (-1)).obj V ≅ K) := by
  obtain ⟨iso,hzero,add⟩ := (bigJFixed_amplitude_rank_iff ..).mp hr
  induction L generalizing X with
  | nil =>
    cases path with
    | nil e =>
      obtain ⟨K,i,j,t⟩ := distinguished_cocone_triangle₁ e.hom
      have hz := Triangle.isZero₁_of_isIso₂ _ t (inferInstanceAs (IsIso e.hom))
      refine ⟨K,i,j,t,?_,0,isFiniteLocallyFree_of_isZero.{1,1,1} (isZero_zero _),
        ⟨((singleFunctor _ (-1)).map_isZero (isZero_zero _)).iso hz⟩⟩
      exact (iso (hz.iso (isZero_zero _))).trans hzero
  | cons A L ih =>
    cases path with
    | @cons _ _ _ B _ l p δ b t tail =>
      obtain ⟨K,i,j,tri,hk,U,hu,⟨u⟩⟩ := ih tail (fun M hm => hl M (List.mem_cons_of_mem _ hm))
      obtain ⟨T,a,c,all⟩ := distinguished_cocone_triangle₁ (p ≫ b)
      let z := Triangulated.someOctahedron' (show p ≫ b = p ≫ b from rfl) t tri all
      obtain ⟨V,hv,⟨v⟩⟩ := hl A (List.mem_cons_self ..)
      obtain ⟨W,hw,⟨w⟩⟩ := bigJFixed_shift_extension z.mem hv hu v u
      refine ⟨T,a,c,all,?_,W,hw,⟨w⟩⟩
      rw [List.map_cons,List.sum_cons,← hk]
      exact add z.mem (perfectAmplitudeComplex_of_iso v (bigJFixed_shift_perfect hQ V hv))
        (perfectAmplitudeComplex_of_iso w (bigJFixed_shift_perfect hQ W hw))
        (perfectAmplitudeComplex_of_iso u (bigJFixed_shift_perfect hQ U hu))

end HodgeAtoms.Stack
