module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comb_select
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_chain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comb_dual_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_chain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coupled.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comb_spectral
import StacksFrontier.Homology.DerivedCategory.HomFromSingleNonzero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comb_rank_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_comb_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_law
import TauCeti.Data.List.Forall2
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open HodgeAtoms.BigJAssembly

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Mod[" X "]" => DifferentialStackModules X

local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

/-- Transfer the rank formula from a based comb with epic component projections
to any comb with matching point ranks on the pieces and attaching lines. -/
theorem bigJFixed_weight_rank {Q Q' : StackInGroupoids.{0}}
    {n : ℕ} {I : Type*} {U Xc G Pt : D[Q]} (src : Prop)
    (Bi Pi Gi : Fin (n + 1) → D[Q]) (τ : ∀ i, Gi i ⟶ Pi i) (li : ∀ i, Gi i ⟶ Gi i)
    (ψi : ∀ i, complexDual (Bi i) ⟶ Gi i) (pi : ∀ i, Xc ⟶ Gi i)
    (mi : ∀ i, Pi i ⟶ (shiftFunctor D[Q] (1 : ℤ)).obj Xc)
    (pG : Xc ⟶ G) (tG : G ⟶ Pt) (l : G ⟶ G) (ψ : complexDual U ⟶ G)
    (sI : I → ∀ X : D[Q], X ⟶ X) (Lc : Fin n → I → D[Q]) (res : ∀ i, U ⟶ Bi i)
    (chain : bigJFixed_based_chain src Bi Pi Gi τ li ψi pi mi pG tG l ψ sI Lc res)
    (ι₀ : I) (hs : ∀ {X Y : D[Q]} (f : X ⟶ Y), sI ι₀ X ≫ f = f ≫ sI ι₀ Y)
    (hQ : IsDeligneMumford Q)
    (x : GeometricPoint Q) [∀ i, Epi (τ i)]
    (u : Pt ⟶ Pt) (hu : tG ≫ u = l ≫ tG)
    (vi : ∀ i, Pi i ⟶ Pi i) (hvi : ∀ i, τ i ≫ vi i = li i ≫ τ i)
    (hPt : PerfectAmplitudeComplex Q hQ Pt) (hY : PerfectAmplitudeComplex Q hQ (⨁ Pi))
    (hl : ∀ A ∈ (List.ofFn fun j => Lc j ι₀).reverse, ∃ M : DifferentialStackModules Q,
      Vec[Q] M ∧ Nonempty ((singleFunctor _ (-1)).obj M ≅ A))
    {X : D[Q]} (Pt' : Retract X Pt) (Yi : Fin (n + 1) → D[Q])
    (Ti : ∀ i, Retract (Yi i) (Pi i))
    (hp : bigJFixed_spectral_retract ((fun v : Pt ⟶ Pt => v ≫ v)^[2] (u - sI ι₀ Pt)) Pt')
    (hti : ∀ i, bigJFixed_spectral_retract
      ((fun v : Pi i ⟶ Pi i => v ≫ v)^[2] (vi i - sI ι₀ (Pi i))) (Ti i))
    (hQ' : IsDeligneMumford Q') (x' : GeometricPoint Q') (X' : D[Q'])
    (Y' : Fin (n+1) → D[Q']) (L' : Fin n → D[Q'])
    (hYi : ∀ i, PerfectAmplitudeComplex Q hQ (Yi i))
    (hY' : ∀ i, PerfectAmplitudeComplex Q' hQ' (Y' i))
    (hx : bigJFixed_point_rank hQ' x' X' = bigJFixed_point_rank hQ x X)
    (hy : ∀ i, bigJFixed_point_rank hQ' x' (Y' i) = bigJFixed_point_rank hQ x (Yi i))
    (hl' : ∀ j, bigJFixed_point_rank hQ' x' (L' j) = bigJFixed_point_rank hQ x (Lc j ι₀)) :
    bigJFixed_point_rank hQ' x' X' =
      ((List.ofFn L').reverse.map (bigJFixed_point_rank hQ' x')).sum +
      bigJFixed_point_rank hQ' x' (⨁ Y') := by
  obtain ⟨d,hc,-⟩ := (bigJFixed_based_chain_iff src Bi Pi Gi τ li ψi pi mi pG tG l ψ sI Lc res).mp chain ι₀
  obtain ⟨hchain,-⟩ := (bigJFixed_coupled_iff Bi Pi Gi τ li ψi tG l ψ (sI ι₀) _ res d).1 hc
  obtain ⟨T,_,_,ht⟩ := bigJFixed_comb_spectral (sI ι₀) @hs Pi Yi Ti vi 2 hti
  have hr := bigJFixed_point_comb_rank hQ (fun A : D[Q] => A.IsGE (-1)) (sI ι₀) @hs
    (Stacks.DerivedCategory.isGE_of_isZero (isZero_zero _) (-1)) Pi Gi τ li hchain u hu vi hvi
    Pt' T hp ht hPt hY hl _ (bigJFixed_point_rank_law hQ x)
  refine bigJFixed_comb_rank_transport hQ' hQ x' x hx Y' Yi hY' hYi hy ?_ hr
  exact List.forall₂_reverse_iff.mpr (List.forall₂_ofFn_left_iff.mpr ⟨fun j => Lc j ι₀,hl',rfl⟩)

end HodgeAtoms.Stack
