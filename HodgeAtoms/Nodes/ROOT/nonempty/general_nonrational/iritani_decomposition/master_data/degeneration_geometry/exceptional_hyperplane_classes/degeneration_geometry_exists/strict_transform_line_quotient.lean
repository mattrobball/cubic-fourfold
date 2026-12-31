module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.projective_bundle_projection_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.ideal_projective_bundle_hom_ext

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- A lift through a strict transform with Cartier centre has the same projective
coordinates as any quotient to a line along the underlying closed immersion. -/
@[blueprint "strict_transform_line_quotient"]
theorem strictTransformLineQuotient {Z V Y : Scheme}
    (K : Y.IdealSheafData) [K.toModules.IsQuasicoherent] (h : V ⟶ Y)
    [IsClosedImmersion h] (hc : (K.comap h).IsEffectiveCartier)
    (e : (h.ker.strictTransform K).subscheme ≅ h.ker.subscheme)
    (he : e.hom ≫ h.ker.subschemeι = (h.ker.strictTransform K).subschemeι ≫ K.blowUpπ)
    (v : Z ⟶ V) (a : Z ⟶ K.blowUp) (ha : a ≫ K.blowUpπ = v ≫ h)
    (hk : h.ker.strictTransform K ≤ a.ker)
    (M : V.Modules) [M.IsQuasicoherent] [IsIso M.projectiveBundleπ]
    (φ : (Scheme.Modules.pullback h).obj K.toModules ⟶ M) [Epi φ] :
    a ≫ K.blowUpToProjectiveBundle =
      v ≫ inv M.projectiveBundleπ ≫
        Scheme.Modules.projectiveBundleMap h K.toModules M φ := by
  let T := h.ker.strictTransform K
  let b := IsClosedImmersion.lift T.subschemeι a (by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact hk)
  have hb : b ≫ T.subschemeι = a := IsClosedImmersion.lift_fac _ _ _
  let l : V ⟶ K.blowUp := h.toImage ≫ e.inv ≫ T.subschemeι
  have hl : l ≫ K.blowUpπ = h := by
    change (h.toImage ≫ e.inv ≫ (h.ker.strictTransform K).subschemeι) ≫ _ = _
    rw [Category.assoc, Category.assoc, ← he, Iso.inv_hom_id_assoc,
      Scheme.Hom.toImage_imageι]
  have hv : v ≫ h.toImage = b ≫ e.hom := by
    apply (cancel_mono h.ker.subschemeι).mp
    rw [Category.assoc, Scheme.Hom.toImage_imageι, Category.assoc, he,
      ← Category.assoc b, hb, ha]
  have hal : v ≫ l = a := by
    unfold l
    rw [← Category.assoc v, hv, Category.assoc, Iso.hom_inv_id_assoc, hb]
  have : IsSeparated K.toModules.projectiveBundleπ :=
    projectiveBundleProjectionSeparated K.toModules
  have heq := idealProjectiveBundle_hom_ext K h hc
    (l ≫ K.blowUpToProjectiveBundle)
    (inv M.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap h K.toModules M φ)
    (by rw [Category.assoc, Scheme.IdealSheafData.blowUpToProjectiveBundle_π, hl])
    (by rw [Category.assoc, Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ,
      IsIso.inv_hom_id_assoc])
  rw [← hal, Category.assoc, heq]

end HodgeAtoms
