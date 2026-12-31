module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import Hironaka.Scheme.BlowUp.Defs
import Hironaka.Scheme.BlowUp.Glue.Trivial
public import Hironaka.Scheme.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.cartier_and_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.conormal_projective_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_nonempty_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_pure_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_closed_immersion_comp
import Hironaka.Scheme.Smooth.BlowUpSmooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency.types false in
/-- The exceptional divisor of the blow-up of a smooth connected projective complex variety
along a smooth connected closed center of codimension at least 2.

`Z ≠ ⊥` is the condition that the center is not all of `X`. The blow-up `Z.blowUp` is the
relative Proj of the Rees algebra, as in `HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup`.
Its exceptional divisor is an effective Cartier divisor, the blow-up is an isomorphism off the
center, and the divisor is the relative Proj of the symmetric algebra of the conormal sheaf
itself. In the convention `P(E) = Proj(Sym(E∨))`, that Proj is `P(N_{Z/X})` for
`N_{Z/X} = (I_Z/I_Z²)∨`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth"]
theorem HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth
    (X : SmoothProjectiveComplexVariety)
    (n r : ℕ)
    [ConnectedSpace X.scheme]
    [IsSeparated X.structureMap]
    [FiniteType X.structureMap]
    [SmoothOfRelativeDimension n X.structureMap]
    (hXdim : topologicalKrullDim X.scheme = (n : WithBot ℕ∞))
    (Z : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral Z.subscheme]
    [ConnectedSpace Z.subscheme]
    [Nonempty Z.subscheme]
    [SmoothOfRelativeDimension (n - r) (Z.subschemeι ≫ X.structureMap)]
    (hZdim : topologicalKrullDim Z.subscheme = ((n - r : ℕ) : WithBot ℕ∞))
    (hr : 2 ≤ r)
    (hrn : r ≤ n)
    (hZX : Z ≠ ⊥) :
    IsIso (Z.blowUpπ ∣_ Z.support.compl) ∧
      Z.exceptionalDivisor.IsEffectiveCartierIdeal ∧
      Nonempty (Z.exceptionalDivisor.subscheme ≅ pullback Z.blowUpπ Z.subschemeι) ∧
      Smooth (Z.blowUpπ ≫ X.structureMap) ∧
      SmoothOfRelativeDimension n (Z.blowUpπ ≫ X.structureMap) ∧
      AlgebraicGeometry.IsIntegral Z.blowUp ∧
      topologicalKrullDim Z.blowUp = (n : WithBot ℕ∞) ∧
      Nonempty Z.exceptionalDivisor.subscheme ∧
      Smooth (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap) ∧
      IsProjective (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap) ∧
      topologicalKrullDim Z.exceptionalDivisor.subscheme = ((n - 1 : ℕ) : WithBot ℕ∞) ∧
      (∀ T ∈ irreducibleComponents Z.exceptionalDivisor.subscheme,
        topologicalKrullDim {x : Z.exceptionalDivisor.subscheme // x ∈ T} =
          ((n - 1 : ℕ) : WithBot ℕ∞)) ∧
      (∃ hC : Scheme.Modules.isFiniteLocallyFree Z.subscheme
          (Scheme.Hom.conormal Z.subschemeι).obj,
        ∃ qC : SheafOfModules.LocalGeneratorsData
            (Scheme.Hom.conormal Z.subschemeι).obj,
          qC.IsLocallyFreeData ∧
          (∀ j, Nonempty ((qC.generators j).I ≃ Fin r)) ∧
          ∃ hQC : (Scheme.Hom.conormal Z.subschemeι).obj.IsQuasicoherent,
            ∃ e : Z.exceptionalDivisor.subscheme ≅
                @Scheme.Modules.projectiveBundle Z.subscheme
                  (Scheme.Hom.conormal Z.subschemeι).obj hQC,
              e.hom ≫
                  @Scheme.Modules.projectiveBundleπ Z.subscheme
                    (Scheme.Hom.conormal Z.subschemeι).obj hQC =
                (Z.comapIso Z.blowUpπ).hom ≫
                  pullback.snd Z.blowUpπ Z.subschemeι ∧
              letI : (Scheme.Hom.conormal Z.subschemeι).obj.IsQuasicoherent := hQC
              ∀ z : Z.subscheme, ∃ U : Z.subscheme.affineOpens,
                z ∈ (U : Z.subscheme.Opens) ∧
                Nonempty
                  (Γ((Scheme.Hom.conormal Z.subschemeι).obj, (U : Z.subscheme.Opens)) ≃ₗ[
                    Γ(Z.subscheme, U)]
                      (Fin r → Γ(Z.subscheme, U))) ∧
                ∃ eU : (AlgebraicGeometry.projectiveBundleFunctor
                      (Scheme.Hom.conormal Z.subschemeι).obj).obj U ≅
                    AlgebraicGeometry.affineProjectiveBundle
                      (Γ(Z.subscheme, U)) (Fin r → Γ(Z.subscheme, U)),
                  eU.hom ≫ AlgebraicGeometry.affineProjectiveBundle.π
                      (Γ(Z.subscheme, U)) (Fin r → Γ(Z.subscheme, U)) =
                    AlgebraicGeometry.affineProjectiveBundle.π
                      (Γ(Z.subscheme, U))
                      (Γ((Scheme.Hom.conormal Z.subschemeι).obj, (U : Z.subscheme.Opens)))) ∧
      AlgebraicGeometry.IsIntegral Z.exceptionalDivisor.subscheme ∧
      IrreducibleSpace Z.exceptionalDivisor.subscheme ∧
      ConnectedSpace Z.exceptionalDivisor.subscheme ∧
      ∃ (V : SmoothProjectiveComplexVariety)
        (eV : V.scheme ≅ Z.exceptionalDivisor.subscheme),
        eV.hom ≫ Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap =
          V.structureMap ∧
        ConnectedSpace V.scheme ∧
        SmoothOfRelativeDimension (n - 1) V.structureMap ∧
      topologicalKrullDim V.scheme = ((n - 1 : ℕ) : WithBot ℕ∞) := by
  letI : IsGrothendieckProjective X.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective X
  have hBlowUpRel : SmoothOfRelativeDimension n (Z.blowUpπ ≫ X.structureMap) :=
    smoothOfRelativeDimension_blowUpπ_comp X.structureMap n r Z hrn
  have hBlowUpSmooth : Smooth (Z.blowUpπ ≫ X.structureMap) := by
    letI : SmoothOfRelativeDimension n (Z.blowUpπ ≫ X.structureMap) := hBlowUpRel
    exact SmoothOfRelativeDimension.smooth n (Z.blowUpπ ≫ X.structureMap)
  have hcartierSmooth :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.cartier_and_smooth
      (X := X.scheme) X.structureMap n r Z hr hrn hZX
  have hDivisorSmooth :
      Smooth (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap) := hcartierSmooth.2
  have hBlowUpIso : IsIso (Z.blowUpπ ∣_ Z.support.compl) :=
    Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support Z
  have hCartier : Z.exceptionalDivisor.IsEffectiveCartierIdeal := hcartierSmooth.1
  have hPullback :
      Nonempty (Z.exceptionalDivisor.subscheme ≅ pullback Z.blowUpπ Z.subschemeι) :=
    ⟨Z.comapIso Z.blowUpπ⟩
  have hBlowUpProjective : IsProjective (Z.blowUpπ ≫ X.structureMap) :=
    (HodgeAtoms.blowup_projectivity (X := X.over) Z).2
  have hDivisorRelativeDimension :
      SmoothOfRelativeDimension (n - 1)
        (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap) :=
    smoothOfRelativeDimension_exceptional X.structureMap n r Z hrn
  have hCenterSmooth : Smooth (Z.subschemeι ≫ X.structureMap) :=
    SmoothOfRelativeDimension.smooth (n - r) (Z.subschemeι ≫ X.structureMap)
  letI : Smooth (Z.subschemeι ≫ X.structureMap) := hCenterSmooth
  have hproper : ¬ IsIso Z.subschemeι := by
    intro hIsoCenter
    exact hZX ((AlgebraicGeometry.Scheme.isIso_subschemeι_iff_eq_bot Z).mp hIsoCenter)
  have hBlowUpIntegral : AlgebraicGeometry.IsIntegral Z.blowUp := by
    simpa [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup] using
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.blowup_integral
        X.scheme X.structureMap Z hproper
  have hExceptionalCore :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_nonempty_integral
      X n r hXdim Z hZdim hr hrn hZX
  have hExceptionalPureDimension :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_pure_dimension
      X n r hXdim Z hZdim hr hrn hZX hExceptionalCore.2 hExceptionalCore.1
  have hDivisorProjective :
      IsProjective
        (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap) := by
    exact HodgeAtoms.projective_closedImmersion_comp
      Z.exceptionalDivisor.subschemeι (Z.blowUpπ ≫ X.structureMap)
      (by infer_instance) hBlowUpProjective
  have hDivisorIrreducible : IrreducibleSpace Z.exceptionalDivisor.subscheme :=
    ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced
      Z.exceptionalDivisor.subscheme).mp hExceptionalCore.2).1
  have hDivisorConnected : ConnectedSpace Z.exceptionalDivisor.subscheme :=
    IrreducibleSpace.connectedSpace Z.exceptionalDivisor.subscheme
  refine ⟨hBlowUpIso, hCartier, hPullback, hBlowUpSmooth, hBlowUpRel,
    hBlowUpIntegral, ?_, hExceptionalCore.1, hDivisorSmooth, hDivisorProjective,
    hExceptionalPureDimension.1,
    TauCeti.isPureDimensional_iff.mp hExceptionalPureDimension.2, ?_, hExceptionalCore.2,
    hDivisorIrreducible, hDivisorConnected, ?_⟩
  · letI : AlgebraicGeometry.IsIntegral Z.blowUp := hBlowUpIntegral
    letI : SmoothOfRelativeDimension n (Z.blowUpπ ≫ X.structureMap) := hBlowUpRel
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (Z.blowUpπ ≫ X.structureMap)
  · exact
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.conormal_projective_bundle
        (X := X.scheme) Z X.structureMap (Z.subschemeι ≫ X.structureMap) rfl n r
        hXdim hZdim hr hrn
  · letI : AlgebraicGeometry.IsIntegral Z.exceptionalDivisor.subscheme := hExceptionalCore.2
    letI : ConnectedSpace Z.exceptionalDivisor.subscheme := hDivisorConnected
    letI : Smooth (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap) :=
      hDivisorSmooth
    letI : IsProjective
        (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap) := hDivisorProjective
    let V : SmoothProjectiveComplexVariety :=
      ⟨Z.exceptionalDivisor.subscheme,
        Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap⟩
    refine ⟨V, Iso.refl _, ?_, ?_, ?_, ?_⟩
    · simp [V]
    · infer_instance
    · simpa [V] using hDivisorRelativeDimension
    · simpa [V] using hExceptionalPureDimension.1

end
