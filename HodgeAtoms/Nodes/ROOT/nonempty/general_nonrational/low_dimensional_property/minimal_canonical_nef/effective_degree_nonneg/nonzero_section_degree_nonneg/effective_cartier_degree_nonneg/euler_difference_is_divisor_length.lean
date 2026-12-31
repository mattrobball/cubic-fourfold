module

public meta import HodgeAtoms.Blueprint.Attr

public import Hironaka.Scheme.Modules.IdealSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.divisor_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.euler_additive
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.finite_support_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.invertible_on_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
import Mathlib.RingTheory.RegularLocalRing.Defs
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Criterion
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite


public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

/-- Let `X` be a proper complex scheme whose underlying space has dimension at most one, and let
`D` be an effective Cartier divisor on `X`, given by its ideal sheaf `D.toModules`, with closed
subscheme `D.subscheme`. The twist `O_X(D)` is the internal Hom `Hom(I_D, O_X)`. In this statement
its degree is the cutoff Euler difference
`Scheme.Modules.eulerCharBelow ℂ X O_XD 2 - Scheme.Modules.eulerCharBelow ℂ X OX 2`.
For coherent sheaves on such a scheme, this cutoff computes the full coherent Euler characteristic
because cohomology is finite-dimensional and vanishes in degrees at least two. The conclusion:
`Γ(D, O_D)` is a finite-dimensional `ℂ`-vector space (with `ℂ` acting through
`D → X → Spec ℂ`) and the cutoff degree equals `dim_ℂ Γ(D, O_D)`
(Stacks, Lemma 33.44.9, Tag 0AYY). -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length"]
theorem euler_difference_is_divisor_length
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))]
    (hdim : topologicalKrullDim X ≤ 1)
    (D : X.IdealSheafData) (hD : D.IsEffectiveCartierIdeal) :
    let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let O_XD : X.Modules := (ihom D.toModules).obj OX
    letI : Algebra ℂ Γ(D.subscheme, ⊤) :=
      (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
        (D.subschemeι ≫ (X ↘ Spec (.of ℂ))).appTop).hom).toAlgebra
    FiniteDimensional ℂ Γ(D.subscheme, ⊤) ∧
      Scheme.Modules.eulerCharBelow ℂ X O_XD 2 - Scheme.Modules.eulerCharBelow ℂ X OX 2 =
        (Module.finrank ℂ Γ(D.subscheme, ⊤) : ℤ) := by
  classical
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let O_XD : X.Modules := (ihom D.toModules).obj OX
  letI : Algebra ℂ Γ(D.subscheme, ⊤) :=
    (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
      (D.subschemeι ≫ (X ↘ Spec (.of ℂ))).appTop).hom).toAlgebra
  change FiniteDimensional ℂ Γ(D.subscheme, ⊤) ∧
    Scheme.Modules.eulerCharBelow ℂ X O_XD 2 - Scheme.Modules.eulerCharBelow ℂ X OX 2 =
      (Module.finrank ℂ Γ(D.subscheme, ⊤) : ℤ)
  constructor
  · exact (HodgeAtoms.divisor_finite X hdim D hD).2.2
  ·
    have hInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X D.toModules :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible.effective_cartier_ideal_module_is_invertible» D hD
    have hseq := HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.ideal_twist_sequence»
      (X ↘ Spec (.of ℂ)) hdim D hInv
    rcases hseq with ⟨_, hODInv, ⟨hzero, hshort⟩⟩
    let i : D.subscheme ⟶ X := D.subschemeι
    let G : D.subscheme.Modules := (Scheme.Modules.pullback i).obj O_XD
    let P : X.Modules := (Scheme.Modules.pushforward i).obj G
    haveI : IsLocallyNoetherian X :=
      LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X O_XD := hODInv
    have hOXCoh : SheafOfModules.IsCoherent OX :=
      (HodgeAtoms.locally_noetherian_qc_module_iff_coherent OX).2 ⟨inferInstance, inferInstance⟩
    have hODCoh : SheafOfModules.IsCoherent O_XD :=
      (HodgeAtoms.locally_noetherian_qc_module_iff_coherent O_XD).2 ⟨inferInstance, inferInstance⟩
    have hfiniteD := HodgeAtoms.divisor_finite X hdim D hD
    letI : D.subscheme.Over (Spec (.of ℂ)) := ⟨D.subschemeι ≫ (X ↘ Spec (.of ℂ))⟩
    letI : IsFinite (D.subscheme ↘ Spec (.of ℂ)) := hfiniteD.1
    haveI : IsLocallyNoetherian D.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (D.subscheme ↘ Spec (.of ℂ))
    have hGCoh : SheafOfModules.IsCoherent G :=
      (HodgeAtoms.locally_noetherian_qc_module_iff_coherent G).2 ⟨inferInstance, inferInstance⟩
    have hPCoh : SheafOfModules.IsCoherent P :=
      (HodgeAtoms.locally_noetherian_qc_module_iff_coherent P).2 ⟨inferInstance, inferInstance⟩
    have hadd := HodgeAtoms.euler_additive X hdim
    have hχ := hadd.2 _ hshort hOXCoh hODCoh hPCoh
    have hGInv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible D.subscheme G := by infer_instance
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible D.subscheme G := hGInv
    letI : Module ℂ Γ(G, ⊤) := Module.compHom _ (algebraMap ℂ Γ(D.subscheme, ⊤))
    haveI : i.IsOver (Spec (.of ℂ)) := ⟨by rfl⟩
    have hFS := HodgeAtoms.finite_support_euler X hdim D.subscheme i G hGCoh
    have hFiniteFormula := hFS.2.2.2.2
    have hInvertibleSections := «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.invertible_on_finite» D.subscheme (D.subscheme ↘ Spec (.of ℂ)) G
    have hSectionFinrank := hInvertibleSections.2.2
    have hModule :
        (Module.compHom Γ(G, ⊤) (algebraMap ℂ Γ(D.subscheme, ⊤)) : Module ℂ Γ(G, ⊤)) =
          Scheme.Modules.globalSectionsBaseModule ℂ D.subscheme G := by
      have hmap : algebraMap ℂ Γ(D.subscheme, ⊤) =
          Scheme.Modules.baseRingToGlobalSections ℂ D.subscheme := by
        ext r
        rw [Scheme.Modules.baseRingToGlobalSections_apply]
        rfl
      ext r x
      calc
        @SMul.smul ℂ Γ(G, ⊤)
            (Module.compHom Γ(G, ⊤) (algebraMap ℂ Γ(D.subscheme, ⊤))).toSMul r x =
            (algebraMap ℂ Γ(D.subscheme, ⊤) r) • x := by
          exact MulAction.compHom_smul_def (algebraMap ℂ Γ(D.subscheme, ⊤)).toMonoidHom r x
        _ = Scheme.Modules.baseRingToGlobalSections ℂ D.subscheme r • x := by rw [hmap]
        _ = @SMul.smul ℂ Γ(G, ⊤)
            (Scheme.Modules.globalSectionsBaseModule ℂ D.subscheme G).toSMul r x := by
          symm
          exact Scheme.Modules.base_smul_globalSections ℂ D.subscheme G r x
    have hModuleFinrank :
        @Module.finrank ℂ Γ(G, ⊤) _ _
            (Module.compHom Γ(G, ⊤) (algebraMap ℂ Γ(D.subscheme, ⊤))) =
          @Module.finrank ℂ Γ(G, ⊤) _ _
            (Scheme.Modules.globalSectionsBaseModule ℂ D.subscheme G) :=
      congrArg (fun m : Module ℂ Γ(G, ⊤) =>
        @Module.finrank ℂ Γ(G, ⊤) _ _ m) hModule
    letI : Module ℂ Γ(G, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ D.subscheme G
    have hSectionFinrankExplicit :
        @Module.finrank ℂ Γ(G, ⊤) _ _
            (Module.compHom Γ(G, ⊤) (algebraMap ℂ Γ(D.subscheme, ⊤))) =
          Module.finrank ℂ Γ(D.subscheme, ⊤) := hSectionFinrank
    have hSectionFinrankGlobal : Module.finrank ℂ Γ(G, ⊤) =
        Module.finrank ℂ Γ(D.subscheme, ⊤) := hModuleFinrank.symm.trans hSectionFinrankExplicit
    have hEulerChar :
        Scheme.Modules.eulerCharBelow ℂ X O_XD 2 =
          Scheme.Modules.eulerCharBelow ℂ X OX 2 +
            Scheme.Modules.eulerCharBelow ℂ X P 2 := by
      rw [Scheme.Modules.eulerCharBelow_two, Scheme.Modules.eulerCharBelow_two,
        Scheme.Modules.eulerCharBelow_two]
      exact hχ
    calc
      Scheme.Modules.eulerCharBelow ℂ X O_XD 2 -
          Scheme.Modules.eulerCharBelow ℂ X OX 2 =
          Scheme.Modules.eulerCharBelow ℂ X P 2 := by rw [hEulerChar]; omega
      _ = (Module.finrank ℂ Γ(D.subscheme, ⊤) : ℤ) := by
        rw [hFiniteFormula]
        exact_mod_cast hSectionFinrankGlobal


end HodgeAtoms

