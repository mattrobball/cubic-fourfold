module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.ShortComplex.Linear

public noncomputable section

open CategoryTheory AlgebraicTopology.Singular TopologicalSpace

namespace HodgeAtoms.TwistInvariance

/-- The ordinary singular cohomology equivalence transports the scalar action to the map on
raw top-open cochains induced by pointwise multiplication. -/
@[blueprint "singular_head_raw_cohomology_scalar"]
theorem ordinarySingularCohomologyEquivGlobalRaw_smul
    (T : TopCat.{0}) (n : ℕ) (z : ℂ)
    (a : singularCochainPresheafComplex ℂ T ⟶ singularCochainPresheafComplex ℂ T)
    (ha : ∀ (k : ℕ) (U : (Opens T)ᵒᵖ) (v : OpenCochains ℂ T U k),
      (a.f k).app U v = z • v)
    (x : Cohomology ℂ T n) :
    let E := (evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (.op ⊤)
    let aTop : globalRawSingularCochainComplex ℂ T ⟶ globalRawSingularCochainComplex ℂ T :=
      (E.mapHomologicalComplex (ComplexShape.up ℕ)).map a
    ordinarySingularCohomologyEquivGlobalRaw ℂ T n (z • x) =
      HomologicalComplex.homologyMap aTop n
        (ordinarySingularCohomologyEquivGlobalRaw ℂ T n x) := by
  intro E aTop
  let F := forget₂ (ModuleCat ℂ) AddCommGrpCat
  let G := F.mapHomologicalComplex (ComplexShape.up ℕ)
  let C := (TopOpenSingularChainComplex ℂ T).linearDualCochainComplex
  let f : C ⟶ C := z • 𝟙 C
  let i := globalRawSingularCochainComplexIso ℂ T
  let g : topOpenForgottenSingularCochainComplex ℂ T ⟶
      topOpenForgottenSingularCochainComplex ℂ T := G.map f
  have hChain : aTop ≫ i.hom = i.hom ≫ g := by
    ext1 k
    apply ConcreteCategory.hom_ext
    intro v
    change (globalRawSingularCochainComplexIso ℂ T).hom.f k (aTop.f k v) =
      g.f k ((globalRawSingularCochainComplexIso ℂ T).hom.f k v)
    simp only [globalRawSingularCochainComplexIso_hom_f_apply]
    change OpenCochains ℂ T (.op ⊤) k at v
    have h : f.f k = z • 𝟙 (C.X k) := by
      simp only [f, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f]
    have hg : (f.f k).hom v = (z • v : OpenCochains ℂ T (.op ⊤) k) :=
      congrArg (fun m : C.X k ⟶ C.X k => m.hom v) h
    exact (ha k (.op ⊤) v).trans hg.symm
  let SC := HomologicalComplex.shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n
  have hShort : SC.map f = z • 𝟙 (C.sc n) := by
    ext1 <;> simp only [SC, f, HomologicalComplex.shortComplexFunctor_map_τ₁,
      HomologicalComplex.shortComplexFunctor_map_τ₂, HomologicalComplex.shortComplexFunctor_map_τ₃,
      HomologicalComplex.smul_f_apply, HomologicalComplex.id_f,
      ShortComplex.smul_τ₁, ShortComplex.smul_τ₂, ShortComplex.smul_τ₃,
      ShortComplex.id_τ₁, ShortComplex.id_τ₂, ShortComplex.id_τ₃,
      HomologicalComplex.shortComplexFunctor_obj_X₁, HomologicalComplex.shortComplexFunctor_obj_X₂,
      HomologicalComplex.shortComplexFunctor_obj_X₃]
  have hHom : HomologicalComplex.homologyMap f n = z • 𝟙 (C.homology n) := by
    exact (congrArg (fun m : C.sc n ⟶ C.sc n => ShortComplex.homologyMap m) hShort).trans
      ((ShortComplex.homologyMap_smul (𝟙 (C.sc n)) z).trans
        (congrArg (z • ·) (ShortComplex.homologyMap_id (C.sc n))))
  let P := (C.sc n).mapHomologyIso F
  have hForget : F.map (HomologicalComplex.homologyMap f n) ≫ P.inv =
      P.inv ≫ HomologicalComplex.homologyMap g n := by
    exact ShortComplex.mapHomologyIso_inv_naturality (SC.map f) F
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) n
  have hInv : i.inv ≫ aTop = g ≫ i.inv := by
    apply (cancel_mono i.hom).mp
    simp only [Category.assoc, hChain, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hRaw : H.map i.inv ≫ H.map aTop = H.map g ≫ H.map i.inv :=
    (H.map_comp i.inv aTop).symm.trans ((congrArg H.map hInv).trans (H.map_comp g i.inv))
  let B := HomologicalComplex.homologyMap (singularCochainComplexIsoTopOpen ℂ T).hom n
  have hB : B (z • x) = F.map (HomologicalComplex.homologyMap f n) (B x) := by
    rw [hHom]
    change B.hom (z • x) = z • B.hom x
    exact B.hom.map_smul z x
  rw [ordinarySingularCohomologyEquivGlobalRaw.eq_def,
    topOpenForgottenSingularCochainHomologyIso.eq_def]
  simp only [AddEquiv.trans_apply]
  change H.map i.inv (P.inv (B (z • x))) = H.map aTop (H.map i.inv (P.inv (B x)))
  rw [hB]
  exact (congrArg (H.map i.inv) (ConcreteCategory.congr_hom hForget (B x))).trans
    (ConcreteCategory.congr_hom hRaw (P.inv (B x))).symm

end HodgeAtoms.TwistInvariance

end
