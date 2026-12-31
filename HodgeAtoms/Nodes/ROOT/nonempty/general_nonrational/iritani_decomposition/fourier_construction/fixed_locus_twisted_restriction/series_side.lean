module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_summand
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_selected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_summand.api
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

/-- A weight of a piece, read on the sections: the given sections have a spectral summand at the
same scalar, and the dual of its projection starts the absolute weight triangle. -/
theorem bigJFixed_series_side {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {R R₀ W : D[X]}
    (perf : ∃ K : (etaleLocallyPerfect X.toSchPseudofunctor).FullSubcategory,
      Nonempty (W ≅ (etaleDerivedModuleEquivalence X hX).functor.obj K.obj.obj))
    (Θ : R ≅ complexDual W) (P : Retract R₀ R) (a : R ⟶ R) (b : W ⟶ W)
    (σ : SheafOfModules.unit (ringCatSheaf Ret[X]) ⟶ SheafOfModules.unit (ringCatSheaf Ret[X]))
    (h : a ≫ Θ.hom = Θ.hom ≫ complexDualMap b)
    {D Y A N S G : D[X]} (T : Retract Y D) (J : Retract A N)
    (g : N ⟶ R) (c : S ⟶ N⟦(1 : ℤ)⟧) (e : S ≅ D)
    (ψ : complexDual W ⟶ G) (t : G ⟶ D) (u : D ⟶ D)
    (hw : bigJFixed_series_summand J P T g c e Θ ψ t
      (a - derivedUnitAction (Z := X) σ R) (u - derivedUnitAction (Z := X) σ D)) :
    ∃ (U : D[X]) (M : Retract U W),
      bigJFixed_spectral_retract (b - derivedUnitAction (Z := X) σ W) M ∧
      bigJFixed_spectral_retract
        ((fun v : D ⟶ D => v ≫ v)^[2] (u - derivedUnitAction (Z := X) σ D)) T ∧
      ∃ (α : A ⟶ complexDual U) (δ : Y ⟶ A⟦(1 : ℤ)⟧),
        Triangle.mk α (complexDualMap M.r ≫ (ψ ≫ t) ≫ T.r) δ ∈ distTriang D[X] := by
  obtain ⟨hP, hT, hb, δ, tri, -⟩ := (bigJFixed_series_summand_iff ..).mp hw
  obtain ⟨M, -, hM, -⟩ := bigJFixed_arm_section_projector hX perf Θ P a b σ hP h
  exact ⟨_, M, hM, hT, (bigJFixed_series_selected hX perf Θ P a b σ hP h T (ψ ≫ t) hb tri M 0 hM).2⟩

end HodgeAtoms.Stack
