module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_section_projector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_iterate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_projector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_projector
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_triangle
public section
open CategoryTheory.Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)



/-- The marked comparison triangle on the specified normalization summand. -/
theorem bigJFixed_series_selected {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {R R₀ W : D[X]}
    (perf : ∃ K : (etaleLocallyPerfect X.toSchPseudofunctor).FullSubcategory,
      Nonempty (W ≅ (etaleDerivedModuleEquivalence X hX).functor.obj K.obj.obj))
    (Θ : R ≅ complexDual W) (P : Retract R₀ R) (a : R ⟶ R) (b : W ⟶ W)
    (σ : SheafOfModules.unit (ringCatSheaf Ret[X]) ⟶ SheafOfModules.unit (ringCatSheaf Ret[X]))
    (hP : bigJFixed_spectral_retract (a - derivedUnitAction (Z := X) σ R) P)
    (h : a ≫ Θ.hom = Θ.hom ≫ complexDualMap b)
    {D Y A : D[X]} (T : Retract Y D) (f : complexDual W ⟶ D)
    (hb : Θ.hom ≫ f ≫ T.r ≫ T.i = P.r ≫ P.i ≫ Θ.hom ≫ f)
    {l : A ⟶ R₀} {δ : Y ⟶ A⟦(1 : ℤ)⟧}
    (tri : Triangle.mk l (P.i ≫ Θ.hom ≫ f ≫ T.r) δ ∈ distTriang D[X])
    {U : D[X]} (M : Retract U W) (n : ℕ)
    (hm : bigJFixed_spectral_retract
      ((fun t : W ⟶ W => t ≫ t)^[n] (b - derivedUnitAction (Z := X) σ W)) M) :
    complexDualMap M.r ≫ f ≫ T.r ≫ T.i = complexDualMap M.r ≫ f ∧
      ∃ (g : A ⟶ complexDual U) (v : Y ⟶ A⟦(1 : ℤ)⟧),
        Triangle.mk g (complexDualMap M.r ≫ f ≫ T.r) v ∈ distTriang D[X] := by
  obtain ⟨L,hi,_,eq⟩ := bigJFixed_series_projector hX perf Θ P a b σ hP h M n hm
  have result := bigJFixed_series_triangle P L T eq (Θ.hom ≫ f)
    (by rw [Category.assoc]; exact hb) (a := l) (δ := δ) (by rw [Category.assoc]; exact tri)
  simpa only [hi,Category.assoc,Iso.inv_hom_id_assoc] using result

end HodgeAtoms.Stack
