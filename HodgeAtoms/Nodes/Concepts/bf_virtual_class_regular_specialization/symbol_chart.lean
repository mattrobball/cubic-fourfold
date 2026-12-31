module
public import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_cone_rigidity
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.IsCanonicalDeformationSpecialFibre.api
import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.fibre_charts
import HodgeAtoms.Nodes.«def».chow.deformation_special_fibre.affine.degree.api

public section

universe u

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal


/-- A canonical special fibre inclusion agrees with the full symbol map in
each affine chart, including in degrees higher than one. -/
theorem regularSpecialization_symbolChart {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i]
    (s₀ : (Over.mk i.normalConeToBase).left ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left)
    (hs₀ : IsCanonicalDeformationSpecialFibre i s₀) :
    let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    let D := Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered i.ker)
    ∀ (W : T.AffineZariskiSite) (Q : Scheme.{u})
      (q : Q ⟶ (Over.mk i.normalConeToBase).left) (χ : Q ⟶ G.cover.X W),
      q ≫ normalConeAmbientComparison i = χ ≫ G.cover.f W →
      q ≫ s₀ = χ ≫ Spec.map ((Scheme.IdealSheafData.extReesSymbol i.ker).app (op W)) ≫ D.cover.f W := by
  intro G D
  obtain ⟨m, hm, hbase, -⟩ := normalConeAmbientComparison_spec i
  have hb : normalConeAmbientComparison i ≫ G.toBase = i.normalConeToBase ≫ i := by
    rw [← hbase, reassoc_of% hm]
    exact congrArg (fun f => f ≫ i) (Over.w (eqToIso (normalConeOverEqAmbientRelSpec i)).hom)
  obtain ⟨e, he, hch⟩ := Scheme.IdealSheafData.exists_deformationSpace_fibre_charts i.ker
  let c := normalConeAmbientComparison i
  let s := c ≫ e.hom ≫ pullback.fst (Scheme.IdealSheafData.deformationSpace i.ker).hom
    (AffineSpace.homOfVector (𝟙 T) fun _ => 0)
  have hsnd : (c ≫ e.hom) ≫ pullback.snd (Scheme.IdealSheafData.deformationSpace i.ker).hom
      (AffineSpace.homOfVector (𝟙 T) fun _ => 0) = i.normalConeToBase ≫ i :=
    (Category.assoc _ _ _).trans ((congrArg (fun k => c ≫ k) he).trans hb)
  have hw : s ≫ (Scheme.IdealSheafData.deformationSpace i.ker).hom =
      (i.normalConeToBase ≫ i) ≫ (AffineSpace.homOfVector (𝟙 T) fun _ => 0) := by
    rw [← hsnd]
    simp only [s, Category.assoc, pullback.condition]

  have chart (W : T.AffineZariskiSite) (Q : Scheme.{u})
      (q : Q ⟶ (Over.mk i.normalConeToBase).left) (χ : Q ⟶ G.cover.X W)
      (h : q ≫ c = χ ≫ G.cover.f W) :
      q ≫ s = χ ≫ Spec.map ((Scheme.IdealSheafData.extReesSymbol i.ker).app (op W)) ≫ D.cover.f W := by
    change q ≫ c ≫ e.hom ≫ pullback.fst _ _ = _
    rw [← Category.assoc, h, Category.assoc, hch W]
    rfl
  suffices hs : IsCanonicalDeformationSpecialFibre i s by
    rw [IsCanonicalDeformationSpecialFibre.unique i hs₀ hs]
    exact chart
  refine (isCanonicalDeformationSpecialFibre_iff i s).mpr ⟨hw.trans (Category.assoc _ _ _), ?_⟩
  intro W Q q χC χD hC hD x xtInv
  let σ := (Scheme.IdealSheafData.extReesSymbol i.ker).app (op W)
  have hχ : χD = χC ≫ Spec.map σ :=
    (cancel_mono (D.cover.f W)).mp (hD.symm.trans
      ((chart W Q q χC hC).trans (Category.assoc _ _ _).symm))
  have hx : σ xtInv = Ideal.AssociatedGraded.mk _ 1 x :=
    Scheme.IdealSheafData.extReesSymbol_of_eq_C_mul_T i.ker W 1 x xtInv
      (LaurentPolynomial.single_eq_C_mul_T x.1 (-1))
  rw [hχ]

  have h : (Scheme.ΓSpecIso _).inv (σ xtInv) =
      (Spec.map σ).appTop ((Scheme.ΓSpecIso _).inv xtInv) :=
    congrArg (fun k => k.hom xtInv) (Scheme.ΓSpecIso_inv_naturality σ)
  rw [← hx]
  exact congrArg (fun a => χC.appTop a) h.symm

end HodgeAtoms.Stack
