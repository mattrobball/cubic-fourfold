module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_cone_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.scheme_cone_comparison
import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.api.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

set_option backward.isDefEq.respectTransparency false in
/-- The affine cone chart respects the ambient projection and the special
fibre inclusion, and the ambient comparison detects equality on this chart. -/
theorem regularSpecialization_gradedBase {U T : Scheme.{0}} [IsAffine T] (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i]
    (s : i.normalCone ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hs : IsCanonicalDeformationSpecialFibre i s) :
    let W : T.AffineZariskiSite := ⟨⊤, isAffineOpen_top T⟩
    let J := i.ker.ideal ⟨⊤, isAffineOpen_top T⟩
    let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    let D := Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered i.ker)
    ∃ c : Spec (.of J.AssociatedGraded) ≅ i.normalCone,
      c.hom ≫ normalConeAmbientComparison i = G.cover.f W ∧
      c.hom ≫ s = Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol J).toRingHom) ≫ D.cover.f W ∧
      c.hom ≫ i.normalConeToBase ≫ i =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(T, ⊤) J.AssociatedGraded)) ≫ T.isoSpec.inv ∧
      Mono (normalConeAmbientComparison i) := by
  intro W J G D
  obtain ⟨c, hc, cs⟩ := regularSpecialization_gradedTop i s hs
  have monoC : Mono (normalConeAmbientComparison i) := by
    obtain ⟨m, hm, -⟩ := normalConeAmbientComparison_spec i
    let e := (Over.forget U).mapIso (eqToIso (normalConeOverEqAmbientRelSpec i))
    have he : normalConeAmbientComparison i = e.hom ≫ m.inv := (Iso.eq_comp_inv m).mpr hm
    rw [he]
    infer_instance
  refine ⟨c, hc, cs, ?_, monoC⟩
  have ps := isPullback_of_isCanonicalDeformationSpecialFibre i hs
  let Δ := Scheme.IdealSheafData.deformationSpace i.ker
  have ov : s ≫ Δ.hom ≫ (𝔸(PUnit.{1}; T) ↘ T) = i.normalConeToBase ≫ i := by
    rw [← Category.assoc, ps.w, Category.assoc, AffineSpace.homOfVector_over, Category.comp_id]
  obtain ⟨-, hb, -⟩ := regularSpecialization_reesTop i.ker (𝟙 T)
  rw [← ov, ← Category.assoc, cs, Category.assoc, hb, ← Category.assoc, ← Spec.map_comp]
  apply congrArg (· ≫ T.isoSpec.inv)
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext (extendedReesAlgebra.symbol J).commutes)
end HodgeAtoms.Stack
