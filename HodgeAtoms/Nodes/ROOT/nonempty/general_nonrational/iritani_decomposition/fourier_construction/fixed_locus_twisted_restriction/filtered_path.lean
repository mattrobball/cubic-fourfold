module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.filtered_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.filtered_cut.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sum_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_fibres
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.CategoryTheory.Triangulated.TriangleIso

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)

open CategoryTheory.Pretriangulated

open scoped ZeroObject

/-- Transport the normalized sum and the smoothing path to the chosen
two-term representatives without splitting the total conormal bundle. -/
theorem filteredCut_of_path {D : StackInGroupoids.{0}} {n m : ℕ}
    {K₁ K₂ : CochainComplex (DifferentialStackModules D) ℤ}
    {Nterm A E : DerivedCategory (DifferentialStackModules D)}
    {WN : Fin n → DerivedCategory (DifferentialStackModules D)}
    (P : Fin n → DifferentialStackModules D) (Q : Fin m → DifferentialStackModules D)
    (B : Fin n → StackFiniteLocallyFreeModule D) (C : Fin m → StackFiniteLocallyFreeModule D)
    (tri : ∃ (M : DerivedCategory (DifferentialStackModules D))
      (a : Nterm ⟶ A) (b : A ⟶ M) (δ : M ⟶ Nterm⟦(1 : ℤ)⟧) (c : E ⟶ M),
      Triangle.mk a b δ ∈ distTriang _ ∧
      TrianglePath (List.ofFn fun j => (DerivedCategory.singleFunctor _ 0).obj (Q j)) c)
    (eA : A ≅ DerivedCategory.Q.obj K₂) (eE : E ≅ DerivedCategory.Q.obj K₁)
    (eN : Nterm ≅ ⨁ WN)
    (hn : ∀ j, Nonempty (WN j ≅ (DerivedCategory.singleFunctor _ 0).obj (P j)))
    (hP : ∀ j, FLF[P j]) (hQ : ∀ j, FLF[Q j])
    (hB : ∀ j, Nonempty (EtaleOf (B j) ≅ (P j).dual))
    (hC : ∀ j, Nonempty (EtaleOf (C j) ≅ (Q j).dual)) :
    FilteredCut D
      ((List.ofFn B).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero D))
      C K₁ K₂ := by
  obtain ⟨hp,⟨eb⟩⟩ := bigJFixed_sum_dual P B hP hB
  obtain ⟨M,a,b,δ,c,h₁,h₂⟩ := tri
  let L := DerivedCategory.singleFunctor (DifferentialStackModules D) 0
  let e := eN ≪≫ biproduct.mapIso (fun j => (hn j).some) ≪≫ (L.mapBiproduct P).symm
  exact (filteredCut_iff ..).mpr ⟨_,Q,hp,hQ,⟨eb⟩,hC,M,_,_,_,_,
    distinguished_mk_of_iso h₁ e eA (Iso.refl M), h₂.precomp eE.symm⟩

/-- With no nodes the smoothing path is empty and the normalization has zero fibre. -/
theorem filteredCut_empty {D : StackInGroupoids.{0}}
    (K₀ K₁ : CochainComplex (DifferentialStackModules D) ℤ)
    (e : DerivedCategory.Q.obj K₀ ≅ DerivedCategory.Q.obj K₁)
    (S : Fin 0 → StackFiniteLocallyFreeModule D) :
    FilteredCut D (stackFiniteLocallyFree_zero D) S K₀ K₁ := by
  let W : Fin 0 → DerivedCategory (DifferentialStackModules D) := Fin.elim0
  let P : Fin 0 → DifferentialStackModules D := Fin.elim0
  let z := (TauCeti.isZero_biproduct_of_isEmpty W).isoZero.symm
  have h := filteredCut_of_path (K₁ := K₀) (K₂ := K₁) P P S S
    ⟨_,_,_,_,𝟙 _,contractible_distinguished₁ (DerivedCategory.Q.obj K₀),
      by rw [List.ofFn_zero]; exact .nil (Iso.refl _)⟩ e (Iso.refl _) z
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  simpa only [List.ofFn_zero, List.foldr_nil] using h

end HodgeAtoms.BigJAssembly
