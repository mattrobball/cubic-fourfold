module

import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.api.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.symbol_chart
import TauCeti.AlgebraicGeometry.RelativeSpec.Basic

public section

namespace HodgeAtoms.Stack
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

set_option backward.isDefEq.respectTransparency false in
/-- The normal cone of an immersion into an affine scheme is the graded
spectrum with its specified gluing chart and symbol inclusion. -/
theorem regularSpecialization_gradedTop {U T : Scheme.{0}} [IsAffine T] (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i]
    (s : (Over.mk i.normalConeToBase).left ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre i s) :
    let W : T.AffineZariskiSite := ⟨⊤, isAffineOpen_top T⟩
    let J := i.ker.ideal ⟨⊤, isAffineOpen_top T⟩
    let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    let D := Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered i.ker)
    ∃ c : Spec (.of J.AssociatedGraded) ≅ (Over.mk i.normalConeToBase).left,
      c.hom ≫ normalConeAmbientComparison i = G.cover.f W ∧
      c.hom ≫ s = Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol J).toRingHom) ≫
        D.cover.f W := by
  intro W J G D
  obtain ⟨m, hm, -⟩ := normalConeAmbientComparison_spec i
  have hi : IsIso (normalConeAmbientComparison i) := by
    let e := (Over.forget U).mapIso (eqToIso (normalConeOverEqAmbientRelSpec i))
    have he : normalConeAmbientComparison i = e.hom ≫ m.inv := (Iso.eq_comp_inv m).mpr hm
    rw [he]
    infer_instance
  have hg : IsIso (G.cover.f W) := by
    let H := gradedStructureMap_coequifibered i.ker
    have hrange : (G.cover.f W).opensRange = ⊤ := by
      rw [← Scheme.AffineZariskiSite.relativeGluingData_toBase_preimage H W]
      exact Scheme.Hom.preimage_top G.toBase
    exact isIso_of_isOpenImmersion_of_opensRange_eq_top (G.cover.f W) hrange
  let c := asIso (G.cover.f W) ≪≫ (asIso (normalConeAmbientComparison i)).symm
  have hc : c.hom ≫ normalConeAmbientComparison i = G.cover.f W :=
    by simp [c]
  refine ⟨c, hc, ?_⟩
  have h := (regularSpecialization_symbolChart i s hs W _ c.hom (𝟙 _)
    (hc.trans (Category.id_comp _).symm))
  rw [Category.id_comp, Scheme.IdealSheafData.extReesSymbol_app] at h
  exact h

end HodgeAtoms.Stack
