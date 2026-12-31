module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_path
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_stages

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

/-- One normalization triangle and the successive smoothing triangles with a common endpoint. -/
def FilteredCut {m : ℕ} (D : StackInGroupoids.{0}) (N : StackFiniteLocallyFreeModule D)
    (S : Fin m → StackFiniteLocallyFreeModule D)
    (K₁ K₂ : CochainComplex (DifferentialStackModules D) ℤ) : Prop :=
  ∃ (P : DifferentialStackModules D) (Q : Fin m → DifferentialStackModules D),
    FLF[P] ∧ (∀ j, FLF[Q j]) ∧ Nonempty (EtaleOf N ≅ P.dual) ∧
    (∀ j, Nonempty (EtaleOf (S j) ≅ (Q j).dual)) ∧
    ∃ (M : DerivedCategory (DifferentialStackModules D))
      (a : (DerivedCategory.singleFunctor _ 0).obj P ⟶ DerivedCategory.Q.obj K₂)
      (b : DerivedCategory.Q.obj K₂ ⟶ M)
      (δ : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj P)⟦(1 : ℤ)⟧)
      (c : DerivedCategory.Q.obj K₁ ⟶ M),
      Triangle.mk a b δ ∈ distTriang _ ∧
      TrianglePath (List.ofFn fun j => (DerivedCategory.singleFunctor _ 0).obj (Q j)) c

end HodgeAtoms.BigJAssembly
