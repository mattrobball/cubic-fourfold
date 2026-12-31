module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_bidual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_source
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

/-- Dualize the spectral summand to the sections and back. The new
inclusion is the transpose of the section projection and the resulting
projector agrees with the original one. -/
theorem bigJFixed_arm_section_projector {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {R R₀ W : D[X]}
    (perf : ∃ K : (etaleLocallyPerfect X.toSchPseudofunctor).FullSubcategory,
      Nonempty (W ≅ (etaleDerivedModuleEquivalence X hX).functor.obj K.obj.obj))
    (Θ : R ≅ complexDual W) (P : Retract R₀ R) (a : R ⟶ R) (b : W ⟶ W)
    (σ : SheafOfModules.unit (ringCatSheaf Ret[X]) ⟶ SheafOfModules.unit (ringCatSheaf Ret[X]))
    (hP : bigJFixed_spectral_retract (a - derivedUnitAction (Z := X) σ R) P)
    (h : a ≫ Θ.hom = Θ.hom ≫ complexDualMap b) :
    ∃ (S : Retract (complexDual R₀) W) (L : Retract (complexDual (complexDual R₀)) R),
      bigJFixed_spectral_retract (b - derivedUnitAction (Z := X) σ W) S ∧
      L.i = complexDualMap S.r ≫ Θ.inv ∧ L.r = Θ.hom ≫ complexDualMap S.i ∧
      L.r ≫ L.i = P.r ≫ P.i := by
  let := derivedSheafMonoidalClosedData Ret[X]
  obtain ⟨K,⟨e⟩⟩ := perf
  have : IsIso (TauCeti.doubleDualMap ((etaleDerivedModuleEquivalence X hX).functor.obj K.obj.obj)) :=
    etalePerfectBidual X hX K
  have : IsIso (TauCeti.doubleDualMap W) := TauCeti.isIso_doubleDualMap_of_iso e.symm
  let d : complexDual (complexDual W) ≅ complexDual R := {
    hom := complexDualMap Θ.hom
    inv := complexDualMap Θ.inv
    hom_inv_id := by rw [← complexDualMap_comp, Θ.inv_hom_id, complexDualMap_id]
    inv_hom_id := by rw [← complexDualMap_comp, Θ.hom_inv_id, complexDualMap_id] }
  have dual : b ≫ (asIso (TauCeti.doubleDualMap W) ≪≫ d).hom =
      (asIso (TauCeti.doubleDualMap W) ≪≫ d).hom ≫ complexDualMap a := by
    have nat : b ≫ TauCeti.doubleDualMap W =
        TauCeti.doubleDualMap W ≫ complexDualMap (complexDualMap b) :=
      TauCeti.doubleDualMap_naturality b
    change b ≫ TauCeti.doubleDualMap W ≫ complexDualMap Θ.hom =
      (TauCeti.doubleDualMap W ≫ complexDualMap Θ.hom) ≫ complexDualMap a
    rw [← Category.assoc b, nat, Category.assoc, Category.assoc, ← complexDualMap_comp,
      ← complexDualMap_comp,h]
  obtain ⟨S,_,_,hs⟩ := bigJFixed_spectral_pair σ a b _ dual P hP
  obtain ⟨L,hi,hr,hl⟩ := bigJFixed_spectral_pair σ b a Θ h S hs
  refine ⟨S,L,hs,hi,hr,?_⟩
  obtain ⟨i,r,u⟩ := (bigJFixed_spectral_retract_iff ..).mp hP
  obtain ⟨i',r',u'⟩ := (bigJFixed_spectral_retract_iff ..).mp hl
  simpa only [Category.id_comp,Category.comp_id] using
    bigJFixed_projector_compatibility P L _ _ i r i' r' u u' (𝟙 R) (by simp)

end HodgeAtoms.Stack
