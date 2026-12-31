module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre.api
import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.fibre_charts
import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.degree.api

/-!
# The canonical special fibre of the deformation to the normal cone

For a closed immersion `i : U ⟶ T` of schemes, the normal cone of `i` is the fibre over `t = 0` of
the deformation space, through a map that pulls `x · t⁻¹` back to the degree-one class of `x`.
-/

public section

universe u

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

/-- Pulling a function back along `Spec σ` is applying `σ`. -/
private theorem appTop_comp_specMap_apply {R S : CommRingCat.{u}} (σ : R ⟶ S) {Q : Scheme.{u}}
    (χ : Q ⟶ Spec S) (a : R) :
    (χ ≫ Spec.map σ).appTop ((Scheme.ΓSpecIso R).inv a) =
      χ.appTop ((Scheme.ΓSpecIso S).inv (σ a)) := by
  have h : (Scheme.ΓSpecIso S).inv (σ a) =
      (Spec.map σ).appTop ((Scheme.ΓSpecIso R).inv a) :=
    congrArg (fun q => q.hom a) (Scheme.ΓSpecIso_inv_naturality σ)
  rw [h, Scheme.Hom.comp_appTop]
  rfl

/-- The comparison of the normal cone with the glued associated graded scheme is an isomorphism over
the ambient scheme. -/
private theorem normalConeAmbientComparison_isIso_and_toBase {U T : Scheme.{u}} (i : U ⟶ T)
    [IsClosedImmersion i] :
    IsIso (normalConeAmbientComparison i) ∧
      normalConeAmbientComparison i ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).toBase = i.normalConeToBase ≫ i := by
  obtain ⟨m, hm, hbase, -⟩ := normalConeAmbientComparison_spec i
  let e := (Over.forget U).mapIso (eqToIso (normalConeOverEqAmbientRelSpec i))
  have he : normalConeAmbientComparison i = e.hom ≫ m.inv := (Iso.eq_comp_inv m).mpr hm
  constructor
  · rw [he]
    infer_instance
  · rw [← hbase, reassoc_of% hm]
    exact congrArg (fun f => f ≫ i) (Over.w (eqToIso (normalConeOverEqAmbientRelSpec i)).hom)

/-- The normal cone of a closed immersion of schemes is the fibre over `t = 0` of the deformation
space, through a canonical special-fibre inclusion. -/
theorem exists_isCanonicalDeformationSpecialFibre {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] :
    ∃ s : ((Over.mk i.normalConeToBase)).left ⟶
        (Scheme.IdealSheafData.deformationSpace i.ker).left,
      IsCanonicalDeformationSpecialFibre i s ∧
      IsPullback s (i.normalConeToBase ≫ i) (Scheme.IdealSheafData.deformationSpace i.ker).hom
        (AffineSpace.homOfVector (𝟙 T) fun _ => 0) := by
  obtain ⟨e, he, hch⟩ := Scheme.IdealSheafData.exists_deformationSpace_fibre_charts i.ker
  obtain ⟨hiso, hbase⟩ := normalConeAmbientComparison_isIso_and_toBase i
  let c := normalConeAmbientComparison i
  let s := c ≫ e.hom ≫ pullback.fst (Scheme.IdealSheafData.deformationSpace i.ker).hom
    (AffineSpace.homOfVector (𝟙 T) fun _ => 0)
  have hsnd : (c ≫ e.hom) ≫ pullback.snd (Scheme.IdealSheafData.deformationSpace i.ker).hom
      (AffineSpace.homOfVector (𝟙 T) fun _ => 0) = i.normalConeToBase ≫ i :=
    (Category.assoc _ _ _).trans ((congrArg (fun k => c ≫ k) he).trans hbase)
  have hw : s ≫ (Scheme.IdealSheafData.deformationSpace i.ker).hom =
      (i.normalConeToBase ≫ i) ≫ (AffineSpace.homOfVector (𝟙 T) fun _ => 0) := by
    rw [← hsnd]
    simp only [s, Category.assoc, pullback.condition]
  have hpb : IsPullback s (i.normalConeToBase ≫ i)
      (Scheme.IdealSheafData.deformationSpace i.ker).hom
      (AffineSpace.homOfVector (𝟙 T) fun _ => 0) :=
    IsPullback.of_iso_pullback ⟨hw⟩ (asIso c ≪≫ e) (Category.assoc _ _ _) hsnd
  refine ⟨s, (isCanonicalDeformationSpecialFibre_iff i s).mpr ⟨hw.trans (Category.assoc _ _ _), ?_⟩, hpb⟩
  intro W Q q χC χD hC hD x xtInv
  let σ := (Scheme.IdealSheafData.extReesSymbol i.ker).app (op W)
  have hχ : χD = χC ≫ Spec.map σ := by
    let E := Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered i.ker)
    have hmono : Mono (E.cover.f W) := inferInstance
    refine (cancel_mono (E.cover.f W)).mp (hD.symm.trans ?_)
    have h1 : q ≫ s = (q ≫ c) ≫ e.hom ≫ pullback.fst _ _ := (Category.assoc _ _ _).symm
    exact h1.trans ((congrArg (fun k => k ≫ e.hom ≫ pullback.fst _ _) hC).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun k => χC ≫ k) (hch W)).trans
        (Category.assoc _ _ _).symm)))
  have hx : σ xtInv = Ideal.AssociatedGraded.mk _ 1 x :=
    Scheme.IdealSheafData.extReesSymbol_of_eq_C_mul_T i.ker W 1 x xtInv
      (LaurentPolynomial.single_eq_C_mul_T x.1 (-1))
  rw [hχ]
  exact (appTop_comp_specMap_apply σ χC xtInv).trans
    (congrArg (fun a => χC.appTop ((Scheme.ΓSpecIso _).inv a)) hx)

end HodgeAtoms.Stack
