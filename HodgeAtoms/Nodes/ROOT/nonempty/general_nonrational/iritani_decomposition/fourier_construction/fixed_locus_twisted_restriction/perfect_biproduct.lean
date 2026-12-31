module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.perfect_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_iso.api
import StacksFrontier.AlgebraicGeometry.PseudoCoherent.PseudoCoherentBiproduct

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- A finite nonempty sum of perfect complexes on a Deligne-Mumford stack is perfect. -/
theorem bigJFixed_perfect_biproduct {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    {n : ℕ} (Y : Fin (n + 1) → D[Q]) (hY : ∀ i, PerfectAmplitudeComplex Q hQ (Y i)) :
    PerfectAmplitudeComplex Q hQ (⨁ Y) := by
  induction n with
  | zero =>
    have e : ⨁ Y ≅ Y 0 :=
      { hom := biproduct.π Y 0
        inv := biproduct.ι Y 0
        hom_inv_id := biproduct.hom_ext' _ _ fun j => by
          obtain rfl : j = 0 := Fin.fin_one_eq_zero j
          simp
        inv_hom_id := biproduct.ι_π_self Y 0 }
    exact perfectAmplitudeComplex_of_iso e.symm (hY 0)
  | succ n ih =>
    have hp := ih (fun i : Fin (n + 1) => Y i.succ) (fun i => hY i.succ)
    have e := Stacks.CategoryTheory.Limits.biproductFinSuccIso (n + 1) Y
    exact perfectAmplitudeComplex_of_iso e.symm (bigJFixed_perfect_sum hQ (hY 0) hp)

end HodgeAtoms.Stack
