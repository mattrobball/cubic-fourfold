module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Scheme.Modules.IdealSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier.regular_section_effective_cartier_correspondence.affine_triviality
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped AlgebraicGeometry


/-- On a proper integral finite-type separated curve over the complex numbers, every regular
global section of an invertible sheaf is the canonical section of the effective Cartier divisor
cut out by its zero ideal, after identifying the sheaf with the dual of that ideal. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier.regular_section_effective_cartier_correspondence"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier.regular_section_effective_cartier_correspondence»
    (X : Scheme.{0}) (f : X ⟶ Spec (.of ℂ))
    (_hIntegral : IsIntegral X) (_hProper : IsProper f) (_hQuasiCompact : QuasiCompact f)
    (_hcurve : Order.krullDim (X : Type) = (1 : WithBot ℕ∞))
    (L : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    (s : L.sections) (hRegular : Mono (L.unitHomEquiv.symm s)) :
    let mon : MonoidalCategory X.Modules := TauCeti.SheafOfModules.monoidalCategory X.sheaf
    let mc : MonoidalClosed X.Modules := TauCeti.SheafOfModules.monoidalClosed X.sheaf
    letI : MonoidalCategory X.Modules := mon
    letI : MonoidalClosed X.Modules := mc
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    ∃ D : X.IdealSheafData, D.IsEffectiveCartierIdeal ∧
      ∃ e : (@ihom X.Modules (inferInstance) mon D.toModules (mc.closed D.toModules)).obj O ≅ L,
        (@ihom.adjunction X.Modules (inferInstance) mon D.toModules
          (mc.closed D.toModules)).homEquiv O O
            ((@MonoidalCategoryStruct.rightUnitor X.Modules (inferInstance)
              mon.toMonoidalCategoryStruct D.toModules).hom ≫
              (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage
                D.toSubmodule.ι) ≫ e.hom = L.unitHomEquiv.symm s := by
  intro mon mc O
  let hInv := regular_section_cartier_affine_triviality X L
  let sectionMap : O ⟶ L := L.unitHomEquiv.symm s
  have hZero :=
    «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.zero_scheme_cartier»
      X L hInv s hRegular
  rcases hZero with ⟨_, _, D, _hLocalIdeal, hEmbeddingData, _hInvertible, _hZeroScheme, hCartier⟩
  rcases hEmbeddingData with ⟨e, hEmbeddingSquare, hInducedIso⟩
  let sigmaProvider : (@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O ⟶ O := (@MonoidalClosed.pre X.Modules (inferInstance) mon L
      (SheafOfModules.unit X.ringCatSheaf) (mc.closed L)
      (mc.closed (SheafOfModules.unit X.ringCatSheaf))
      (L.unitHomEquiv.symm s)).app (SheafOfModules.unit X.ringCatSheaf) ≫
    (@MonoidalClosed.unitIsoSelf X.Modules (inferInstance) mon
      (SheafOfModules.unit X.ringCatSheaf)
      (mc.closed (SheafOfModules.unit X.ringCatSheaf))).hom
  have hAssembly : ∀ (A : X.Modules) (σ : A ⟶ O) (D : X.IdealSheafData)
      (e : Abelian.image σ ≅ D.toModules),
      (Scheme.Modules.toPresheafOfModules X).map e.hom ≫ D.toSubmodule.ι =
        (Scheme.Modules.toPresheafOfModules X).map (Abelian.image.ι σ) →
      IsIso (Abelian.factorThruImage σ ≫ e.hom) →
      ∃ τ : A ≅ D.toModules,
        σ = τ.hom ≫
          (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage
            (X := D.toModules) (Y := O) D.toSubmodule.ι := by
    intro A σ D e hSquare hInduced
    have : IsIso (Abelian.factorThruImage σ ≫ e.hom) := hInduced
    let inclusion : D.toModules ⟶ O :=
      (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage
        D.toSubmodule.ι
    let F := Scheme.Modules.toPresheafOfModules X
    have hMapInclusion : F.map inclusion = D.toSubmodule.ι :=
      Functor.FullyFaithful.map_preimage _ _
    have hEmbed : e.hom ≫ inclusion = Abelian.image.ι σ := by
      apply F.map_injective
      rw [Functor.map_comp, hMapInclusion]
      exact hSquare
    refine ⟨asIso (Abelian.factorThruImage σ ≫ e.hom), ?_⟩
    change σ = (Abelian.factorThruImage σ ≫ e.hom) ≫ inclusion
    rw [Category.assoc, hEmbed, Abelian.image.fac]
  obtain ⟨τ, hPresentation⟩ := hAssembly _ sigmaProvider D e hEmbeddingSquare hInducedIso
  let inclusion : D.toModules ⟶ O :=
    (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage D.toSubmodule.ι
  have hincl : (HodgeAtoms.sheafToModulesIso D).inv ≫ D.sheafι = inclusion :=
    D.sheafLift_ι _ _
  have hIso :
      ∃ e : (@ihom X.Modules (inferInstance) mon D.toModules
          (mc.closed D.toModules)).obj O ≅ L,
        (@ihom.adjunction X.Modules (inferInstance) mon D.toModules
          (mc.closed D.toModules)).homEquiv O O
            ((@MonoidalCategoryStruct.rightUnitor X.Modules (inferInstance)
              mon.toMonoidalCategoryStruct D.toModules).hom ≫ inclusion) ≫ e.hom = sectionMap := by
    obtain ⟨e, he⟩ := @exists_section_preserving_isomorphism X L
      (inferInstance : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L)
      (L.unitHomEquiv.symm s) hRegular D hCartier τ (hPresentation.trans (by rw [hincl]))
    rw [hincl] at he
    exact ⟨e, he⟩
  rcases hIso with ⟨e, hSection⟩
  exact ⟨D, hCartier, e, hSection⟩
end
