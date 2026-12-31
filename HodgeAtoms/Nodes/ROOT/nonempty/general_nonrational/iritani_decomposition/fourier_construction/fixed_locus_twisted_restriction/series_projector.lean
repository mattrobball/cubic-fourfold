module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_section_projector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_iterate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_projector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public section
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)


/-- The generalized summand produced by normalization has the same projector
as the transpose of the marked relative weight, for any number of cuts. -/
theorem bigJFixed_series_projector {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {R R₀ W : D[X]}
    (perf : ∃ K : (etaleLocallyPerfect X.toSchPseudofunctor).FullSubcategory,
      Nonempty (W ≅ (etaleDerivedModuleEquivalence X hX).functor.obj K.obj.obj))
    (Θ : R ≅ complexDual W) (P : Retract R₀ R) (a : R ⟶ R) (b : W ⟶ W)
    (σ : SheafOfModules.unit (ringCatSheaf Ret[X]) ⟶ SheafOfModules.unit (ringCatSheaf Ret[X]))
    (hP : bigJFixed_spectral_retract (a - derivedUnitAction (Z := X) σ R) P)
    (h : a ≫ Θ.hom = Θ.hom ≫ complexDualMap b)
    {U : D[X]} (M : Retract U W) (n : ℕ)
    (hm : bigJFixed_spectral_retract
      ((fun t : W ⟶ W => t ≫ t)^[n] (b - derivedUnitAction (Z := X) σ W)) M) :
    ∃ L : Retract (complexDual U) R, L.i = complexDualMap M.r ≫ Θ.inv ∧
      L.r = Θ.hom ≫ complexDualMap M.i ∧ L.r ≫ L.i = P.r ≫ P.i := by
  obtain ⟨S,_,hs,-⟩ := bigJFixed_arm_section_projector hX perf Θ P a b σ hP h
  obtain ⟨i,r,u⟩ := (bigJFixed_spectral_retract_iff ..).mp (bigJFixed_spectral_iterate hs n)
  obtain ⟨i',r',u'⟩ := (bigJFixed_spectral_retract_iff ..).mp hm
  have eq : S.r ≫ S.i = M.r ≫ M.i := by
    simpa only [Category.id_comp,Category.comp_id] using
      bigJFixed_projector_compatibility M S _ _ i' r' i r u' u (𝟙 W) (by simp)
  have hs' := bigJFixed_spectral_projector hs eq
  obtain ⟨L,hi,hr,hl⟩ := bigJFixed_spectral_pair σ b a Θ h M hs'
  refine ⟨L,hi,hr,?_⟩
  obtain ⟨j,s,v⟩ := (bigJFixed_spectral_retract_iff ..).mp hP
  obtain ⟨j',s',v'⟩ := (bigJFixed_spectral_retract_iff ..).mp hl
  simpa only [Category.id_comp,Category.comp_id] using
    bigJFixed_projector_compatibility P L _ _ j s j' s' v v' (𝟙 R) (by simp)

end HodgeAtoms.Stack
