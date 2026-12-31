module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.finite_support_euler.finite_dimensional_sections.global_sections_fg
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import Mathlib.RingTheory.HopkinsLevitzki

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.finite_support_euler.finite_dimensional_sections"]
theorem finite_dimensional_sections
    (Z : Scheme.{0}) [Z.Over (Spec (CommRingCat.of ℂ))]
    [IsFinite (Z ↘ Spec (CommRingCat.of ℂ))]
    (G : Z.Modules) (hG : SheafOfModules.IsCoherent G) :
    FiniteDimensional ℂ Γ(G, ⊤) := by
  let f : Z ⟶ Spec (CommRingCat.of ℂ) := Z ↘ Spec (CommRingCat.of ℂ)
  let hAffine : IsAffine Z := isAffine_of_isAffineHom f
  let hAlgebra : Algebra ℂ Γ(Z, ⊤) :=
    (Scheme.Modules.baseRingToGlobalSections ℂ Z).toAlgebra
  have hbase : Scheme.Modules.baseRingToGlobalSections ℂ Z =
      f.appTop.hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom :=
    RingHom.ext (Scheme.Modules.baseRingToGlobalSections_apply ℂ Z)
  have hfiniteBase : (Scheme.Modules.baseRingToGlobalSections ℂ Z).Finite := by
    rw [hbase]
    exact f.finite_appTop.comp (RingHom.Finite.of_surjective _
      (Scheme.ΓSpecIso (.of ℂ)).symm.commRingCatIsoToRingEquiv.surjective)
  have hfiniteZ : Module.Finite ℂ Γ(Z, ⊤) := hfiniteBase
  have hnoetherianRing : IsNoetherianRing Γ(Z, ⊤) := IsNoetherianRing.of_finite ℂ Γ(Z, ⊤)
  have hnoetherian : AlgebraicGeometry.IsNoetherian Z :=
    (isNoetherian_iff_of_finite_iSup_eq_top
      (S := fun _ : Unit => ⟨⊤, isAffineOpen_top Z⟩) (by simp)).2
      (by intro i; exact hnoetherianRing)
  let hsectionsModule : Module ℂ Γ(G, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ Z G
  have hfiniteSections : Module.Finite Γ(Z, ⊤) Γ(G, ⊤) :=
    @HodgeAtoms.global_sections_fg Z hnoetherian hAffine _ _ G hG
  have htower : IsScalarTower ℂ Γ(Z, ⊤) Γ(G, ⊤) :=
    .of_algebraMap_smul fun r x =>
      (Scheme.Modules.base_smul_globalSections ℂ Z G r x).symm
  exact @Module.Finite.trans ℂ Γ(Z, ⊤) Γ(G, ⊤) _ _ _ _ _ _ htower
    hfiniteZ hfiniteSections

end HodgeAtoms
