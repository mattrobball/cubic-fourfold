module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comb_select
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_chain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comb_dual_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_chain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coupled.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comb_spectral
import StacksFrontier.Homology.DerivedCategory.HomFromSingleNonzero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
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

/-- Restrict a coupled comb to a moving character, retaining its dual component square. -/
theorem bigJFixed_weight_select {Q : StackInGroupoids.{0}}
    {n : ℕ} {I : Type*} {U Xc G Pt : D[Q]} (src : Prop)
    (Bi Pi Gi : Fin (n + 1) → D[Q]) (τ : ∀ i, Gi i ⟶ Pi i) (li : ∀ i, Gi i ⟶ Gi i)
    (ψi : ∀ i, complexDual (Bi i) ⟶ Gi i) (pi : ∀ i, Xc ⟶ Gi i)
    (mi : ∀ i, Pi i ⟶ (shiftFunctor D[Q] (1 : ℤ)).obj Xc)
    (pG : Xc ⟶ G) (tG : G ⟶ Pt) (l : G ⟶ G) (ψ : complexDual U ⟶ G)
    (sI : I → ∀ X : D[Q], X ⟶ X) (Lc : Fin n → I → D[Q]) (res : ∀ i, U ⟶ Bi i)
    (chain : bigJFixed_based_chain src Bi Pi Gi τ li ψi pi mi pG tG l ψ sI Lc res)
    (ι₀ : I) (hs : ∀ {X Y : D[Q]} (f : X ⟶ Y), sI ι₀ X ≫ f = f ≫ sI ι₀ Y)
    (hQ : IsDeligneMumford Q)
    {ι : Type*} (r : ι → D[Q] → ℤ) (laws : ∀ x, bigJFixed_amplitude_rank hQ (r x))
    (detect : ∀ A : DifferentialStackModules Q, Vec[Q] A →
      (∀ x, r x ((shiftFunctor D[Q] (1 : ℤ)).obj
        ((DerivedCategory.singleFunctor (DifferentialStackModules Q) 0).obj A)) = 0) → IsZero A)
    (tri : ∀ i, Triangle.mk (pi i) (τ i) (mi i) ∈ distTriang D[Q])
    (u : Pt ⟶ Pt) (hu : tG ≫ u = l ≫ tG)
    (vi : ∀ i, Pi i ⟶ Pi i) (hvi : ∀ i, τ i ≫ vi i = li i ≫ τ i)
    (hvm : ∀ i, vi i ≫ mi i = mi i)
    (hH : ∀ i, Epi ((homologyFunctor (DifferentialStackModules Q) 0).map (τ i)))
    (hPt : PerfectAmplitudeComplex Q hQ Pt) (hY : PerfectAmplitudeComplex Q hQ (⨁ Pi))
    (hl : ∀ A ∈ (List.ofFn fun j => Lc j ι₀).reverse, ∃ M : DifferentialStackModules Q,
      Vec[Q] M ∧ Nonempty ((singleFunctor _ (-1)).obj M ≅ A))
    (kc : ℕ) {X : D[Q]} (Pt' : Retract X Pt) (Yi : Fin (n + 1) → D[Q])
    (Ti : ∀ i, Retract (Yi i) (Pi i))
    (hp : bigJFixed_spectral_retract ((fun v : Pt ⟶ Pt => v ≫ v)^[kc] (u - sI ι₀ Pt)) Pt')
    (hti : ∀ i, bigJFixed_spectral_retract
      ((fun v : Pi i ⟶ Pi i => v ≫ v)^[kc] (vi i - sI ι₀ (Pi i))) (Ti i))
    [IsIso (𝟙 (⨁ Pi) - sI ι₀ (⨁ Pi))]
    (hr : ∀ x, r x X = (((List.ofFn fun j => Lc j ι₀).reverse).map (r x)).sum + r x (⨁ Yi))
    {W : D[Q]} {Fi : Fin (n+1) → D[Q]} (Pw : Retract W U)
    (R : ∀ i, Retract (Fi i) (Bi i)) (s : ∀ i, W ⟶ Fi i)
    (hw : ∀ i, res i ≫ (R i).r = Pw.r ≫ s i)
    (hf : complexDualMap Pw.r ≫ (ψ ≫ tG) ≫ Pt'.r ≫ Pt'.i = complexDualMap Pw.r ≫ (ψ ≫ tG)) :
    ∃ d : X ⟶ ⨁ Yi, TrianglePath (List.ofFn fun j => Lc j ι₀).reverse d ∧
      biproduct.desc (fun i => complexDualMap (s i)) ≫
        (complexDualMap Pw.r ≫ (ψ ≫ tG) ≫ Pt'.r) ≫ d =
        biproduct.map (fun i => complexDualMap (R i).r ≫ (ψi i ≫ τ i) ≫ (Ti i).r) := by
  obtain ⟨d,hc,-⟩ := (bigJFixed_based_chain_iff src Bi Pi Gi τ li ψi pi mi pG tG l ψ sI Lc res).mp chain ι₀
  obtain ⟨hchain,hsq⟩ := (bigJFixed_coupled_iff Bi Pi Gi τ li ψi tG l ψ (sI ι₀) _ res d).1 hc
  obtain ⟨T,hTi,_,ht⟩ := bigJFixed_comb_spectral (sI ι₀) @hs Pi Yi Ti vi kc hti
  obtain ⟨_,M,hM,hspec,hact,path⟩ := bigJFixed_comb_select hQ (fun A : D[Q] => A.IsGE (-1)) (sI ι₀) @hs
    (Stacks.DerivedCategory.isGE_of_isZero (isZero_zero _) (-1)) r laws detect Pi Gi
    (fun _ => Xc) τ li pi mi tri hchain u hu vi hvi hvm hH hPt hY hl kc Pt' T hp ht hr
  have hd := bigJFixed_series_factor Pt' M (sI ι₀) @hs hact _ kc hp hspec
  have hg := bigJFixed_series_square (fun i => complexDualMap (s i)) (complexDualMap Pw.r)
    (fun i => complexDualMap (R i).r) (fun i => complexDualMap (res i))
    (fun i => by rw [← complexDualMap_comp, ← complexDualMap_comp, hw])
    (ψ ≫ tG) (fun i => ψi i ≫ τ i) d hsq Pt' M Ti (hM.trans hTi) hf hd
  exact ⟨_,path,bigJFixed_comb_dual_square res (ψ ≫ tG) (fun i => ψi i ≫ τ i) d hsq
     Pw R s hw Pt' M Ti (hM.trans hTi) hf hg⟩

end HodgeAtoms.Stack
