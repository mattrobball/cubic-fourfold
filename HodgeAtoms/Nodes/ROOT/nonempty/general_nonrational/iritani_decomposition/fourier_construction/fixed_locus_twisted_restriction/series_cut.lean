module

public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_append
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_regular

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)


open CategoryTheory.Pretriangulated


/-- On a separated test stack the prefix comparison extends over
a geometric cut. Only the absolute extension uses properness. -/
theorem bigJFixed_series_cut {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (hQ : IsSeparatedDMFiniteType Q) {n : ℕ} {I : Type*}
    {X U A : D[Q.X]} {B : Fin (n+2) → D[Q.X]} {C : BigJFixedBasedPiece X (B 0)}
    (R : ∀ j : Fin (n+1), BigJFixedBasedPiece X (B j.succ))
    (F : BigJFixedBasedPiece X U) {E : BigJFixedBasedPiece X A}
    (s : I → ∀ X : D[Q.X], X ⟶ X) (L : Fin (n+1) → I → D[Q.X])
    (nat : ∀ ι {X Y : D[Q.X]} (f : X ⟶ Y), s ι X ≫ f = f ≫ s ι Y)
    (last : PerfectAmplitudeComplex Q.X hQ.1 (R (Fin.last n)).P)
    (first : PerfectAmplitudeComplex Q.X hQ.1 E.P)
    (tr : Triangle.mk (R (Fin.last n)).p (R (Fin.last n)).t (R (Fin.last n)).m ∈ distTriang D[Q.X])
    {res : ∀ i, U ⟶ B i} {r₁ : ∀ i : Fin (n+1), A ⟶ B i.castSucc}
    {a : U ⟶ A} {b : U ⟶ B (Fin.last (n+1))}
    (hs : ∀ i : Fin (n+1), res i.castSucc = a ≫ r₁ i) (hb : res (Fin.last (n+1)) = b)
    (step : bigJFixed_based_cut s (L (Fin.last n)) F.p F.t F.l F.ψ E.p E.t E.l E.ψ
      (R (Fin.last n)).t (R (Fin.last n)).l (R (Fin.last n)).ψ (R (Fin.last n)).m a b)
    (ih : bigJFixed_based_series (dmFiniteTypeProperStacks.IsProperStack Q) (fun i => B i.castSucc) C (fun j => R j.castSucc)
      E s (fun j => L j.castSucc) r₁) :
    bigJFixed_based_series (dmFiniteTypeProperStacks.IsProperStack Q) B C R F s L res := by
  have bound (V : D[Q.X]) (hv : PerfectAmplitudeComplex Q.X hQ.1 V) : V.IsGE (-1) := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    exact (perfectAmplitudeComplex_qc_bounded hQ.1 V hv).2 i (by omega) (by omega)
  exact bigJFixed_series_append R F s L nat (bound _ last) (bound _ first) tr
    (fun h => bigJFixed_product_regular hQ h first) hs hb step ih

end HodgeAtoms.Stack
