module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.exceptional_bundle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_exceptional_divisor_is_effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.ideal_projective_bundle_hom_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.intersection_comparison
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- Determine the intersection of a closed sub-blowup with the exceptional
divisor by checking its parametrization in the projective bundle of the ideal. -/
@[blueprint "HodgeAtoms.blowUp_exceptional_intersection_kernel"]
theorem blowUp_exceptional_intersection_kernel
    {X Y B C : Scheme} (I : X.IdealSheafData) (K : Y.IdealSheafData)
    [I.toModules.IsQuasicoherent] [K.toModules.IsQuasicoherent]
    [IsSeparated K.toModules.projectiveBundleπ]
    (hI : ∀ U : X.affineOpens, ConormalComparisonIso (I.ideal U))
    (i : X ⟶ Y) (hi : K.comap i = I)
    (a : I.blowUp ⟶ K.blowUp) [IsClosedImmersion a]
    (ha : a ≫ K.blowUpπ = I.blowUpπ ≫ i)
    (b : B ⟶ K.blowUp) [IsClosedImmersion b] (hb : b.ker = K.exceptionalDivisor)
    (l : I.toModules.projectiveBundle ⟶ K.toModules.projectiveBundle)
    (hl : l ≫ K.toModules.projectiveBundleπ = I.toModules.projectiveBundleπ ≫ i)
    (e : C ≅ pullback I.toModules.projectiveBundleπ I.subschemeι)
    (j : C ⟶ B)
    (hj : j ≫ b ≫ K.blowUpToProjectiveBundle =
      e.hom ≫ pullback.fst I.toModules.projectiveBundleπ I.subschemeι ≫ l) :
    j.ker = a.ker.comap b := by
  have hK : K.comap (I.blowUpπ ≫ i) = I.exceptionalDivisor := by
    rw [Scheme.IdealSheafData.comap_comp, hi]
    rfl
  have hD : K.exceptionalDivisor.comap a = I.exceptionalDivisor := by
    change (K.comap K.blowUpπ).comap a = _
    rw [← Scheme.IdealSheafData.comap_comp, ha, hK]
  have hcart : (K.comap (I.blowUpπ ≫ i)).IsEffectiveCartier := by
    rw [hK]; exact blowupExceptionalDivisor_isEffectiveCartier I
  have hcomm : a ≫ K.blowUpToProjectiveBundle = I.blowUpToProjectiveBundle ≫ l := by
    apply idealProjectiveBundle_hom_ext K (I.blowUpπ ≫ i) hcart
    · rw [Category.assoc, Scheme.IdealSheafData.blowUpToProjectiveBundle_π, ha]
    · rw [Category.assoc, hl, ← Category.assoc,
        Scheme.IdealSheafData.blowUpToProjectiveBundle_π]
  let m : pullback I.blowUpπ I.subschemeι ≅
      pullback I.toModules.projectiveBundleπ I.subschemeι :=
    @asIso _ _ _ _ _ (exceptional_bundle_comparison I hI)
  have hm : m.hom ≫ pullback.fst I.toModules.projectiveBundleπ I.subschemeι =
      pullback.fst I.blowUpπ I.subschemeι ≫ I.blowUpToProjectiveBundle := by
    simp only [m, asIso_hom, pullback.lift_fst]
  let d := (I.comapIso I.blowUpπ) ≪≫ m ≪≫ e.symm
  have : IsClosedImmersion K.blowUpToProjectiveBundle :=
    K.isClosedImmersion_blowUpToProjectiveBundle
  have hd : d.hom ≫ j ≫ b = (I.comap I.blowUpπ).subschemeι ≫ a := by
    apply (cancel_mono K.blowUpToProjectiveBundle).mp
    rw [Category.assoc (I.comap I.blowUpπ).subschemeι a, hcomm]
    simp only [Category.assoc, hj, d, Iso.trans_hom, Iso.symm_hom,
      Iso.inv_hom_id_assoc]
    rw [← Category.assoc m.hom, hm, Category.assoc, ← Category.assoc,
      Scheme.IdealSheafData.comapIso_hom_fst]
  have hker : (I.exceptionalDivisor.subschemeι ≫ a).ker =
      ((a.ker.comap b).subschemeι ≫ b).ker := by
    rw [← hD]
    exact (deformation_exceptional_bundle_intersection_comparison a b _ _ rfl hb
      (a.ker.comap b).subschemeι (Scheme.IdealSheafData.ker_subschemeι _)).1
  have hk : (j ≫ b).ker = ((a.ker.comap b).subschemeι ≫ b).ker :=
    (Scheme.Hom.ker_comp_of_isIso d.hom (j ≫ b)).symm.trans
      ((congrArg Scheme.Hom.ker hd).trans hker)
  rw [← Scheme.Hom.comap_ker_comp_of_isClosedImmersion j b, hk,
    Scheme.Hom.comap_ker_comp_of_isClosedImmersion, Scheme.IdealSheafData.ker_subschemeι]

end HodgeAtoms
