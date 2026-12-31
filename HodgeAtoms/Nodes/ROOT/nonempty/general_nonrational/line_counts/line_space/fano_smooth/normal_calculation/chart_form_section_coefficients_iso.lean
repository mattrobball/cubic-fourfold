module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.lift_mem_homogeneousSubmodule_base
public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.affine_pullback_form_section_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.tautological_chart_point_pullback_square
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.TensorProduct.Finite

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

/-- On a standard Grassmannian chart, the pullback of the restriction section of a cubic
form is identified, after transport through the symmetric-power comparison and the
tautological chart trivialization, with the lift of the form to the tautological
submodule over the chart base ring. -/
@[blueprint "chart_form_section_coefficients_iso"]
theorem chart_form_section_coefficients_iso
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 6)
    (F : SymmetricAlgebra ℂ (Module.Dual ℂ V))
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Module.Dual ℂ V) 3)
    (b : Module.Basis (Fin 6) ℂ V)
    {D : Type} [CommRing D] [Algebra ℂ D]
    (e : Fin 2 ⊕ Fin (Module.finrank ℂ V - 2) ≃ Fin 6)
    (g : Module.Grassmannian.ChartAlgebra ℂ (fun i : Fin (Module.finrank ℂ V - 2) => b (e (Sum.inr i))) →ₐ[ℂ] D) :
    letI : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
    let x0 : Fin (Module.finrank ℂ V - 2) → V := fun i => b (e (Sum.inr i))
    let N := (Module.Grassmannian.chartHomEquiv ℂ x0 D g).val
    let W := N.toSubmodule
    let DualW : ModuleCat.{0} (CommRingCat.of D) :=
      ModuleCat.of (CommRingCat.of D) (Module.Dual D W)
    let L : Module.Dual ℂ V →ₗ[ℂ] Module.Dual D W :=
      { toFun := fun ℓ => (Module.Dual.baseChange D ℓ).comp W.subtype
        map_add' := fun ℓ μ => by ext x; simp
        map_smul' := fun c ℓ => by ext x; simp }
    let restrF : SymmetricAlgebra D (Module.Dual D W) :=
      SymmetricAlgebra.lift (R := ℂ)
        ((SymmetricAlgebra.ι D (Module.Dual D W)).restrictScalars ℂ ∘ₗ L) F
    let hrestr : restrF ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule D (Module.Dual D W) 3 :=
      lift_mem_homogeneousSubmodule_base L 3 hF
    let G := Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2)
    let S := Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle ℂ V (by omega)
    let hS : Scheme.Modules.isFiniteLocallyFree G S := by
      dsimp only [S, Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle]
      exact (Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle_isLocallyFreeRankTwo
        ℂ V (by omega) _ (fun _ => rfl)).choose_spec.1.choose
    let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf G := ⟨S, hS⟩
    let B := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower G 3).obj
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)
    let structureMap := Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2)
    let inc : S ⟶ (Scheme.Modules.pullback structureMap).obj
        (tilde (ModuleCat.of (CommRingCat.of ℂ) V)) :=
      SheafOfModules.Submodule.ι _
    let σ : SheafOfModules.unit G.ringCatSheaf ⟶ B.obj :=
      formSection structureMap V S inc 3 F hF ≫
        eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower_obj_obj 3
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)).symm
    ∃ eB : (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N)).obj B.obj ≅
        tilde (DualW.symmetricPower 3),
      (Scheme.Modules.pullbackObjUnitIso (Module.Grassmannian.toSchemeHom N)).inv ≫
          (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N)).map σ ≫ eB.hom =
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
            (tilde (DualW.symmetricPower 3))).symm
          ((tilde.toOpen (DualW.symmetricPower 3) ⊤).hom ⟨restrF, hrestr⟩) := by
  intro x0 N W DualW L restrF hrestr G S hS E B structureMap inc σ
  haveI : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
  haveI : Module.Free ℂ V := Module.Free.of_basis b
  haveI : Module.Projective ℂ V := Module.Projective.of_free
  have hNmem : N ∈ Module.Grassmannian.chart D (fun i => (1 : D) ⊗ₜ[ℂ] x0 i) :=
    (Module.Grassmannian.chartHomEquiv ℂ x0 D g).property
  haveI : Module.Finite D W := Module.Grassmannian.finite_toSubmodule N
  haveI : Module.Projective D W := Module.Grassmannian.projective_toSubmodule N
  obtain ⟨eS, eT, hsq, hnorm⟩ :=
    tautologicalRankTwo_chartPoint_pullback_square (by omega : 2 ≤ Module.finrank ℂ V)
      N hNmem
  have hg := Module.Grassmannian.toSchemeHom_toSpec N
  have heval := affinePullbackFormSectionEval structureMap E inc 3 F hF
    (Module.Grassmannian.toSchemeHom N) hg W eS eT hsq hnorm
  set Wfp : (TauCeti.finiteProjectiveModules D).FullSubcategory :=
    ⟨ModuleCat.of (CommRingCat.of D) W,
      TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩ with hWfpdef
  set L' : Module.Dual ℂ V →ₗ[ℂ] Module.Dual D W := L with hLdef
  let mid :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso
      (Module.Grassmannian.toSchemeHom N) E).hom.hom
  haveI : IsIso mid :=
    ⟨⟨(TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso
        (Module.Grassmannian.toSchemeHom N) E).inv.hom,
      congrArg (fun h => h.hom)
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso
          (Module.Grassmannian.toSchemeHom N) E).hom_inv_id,
      congrArg (fun h => h.hom)
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso
          (Module.Grassmannian.toSchemeHom N) E).inv_hom_id⟩⟩
  let eDual :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.finiteProjectiveEquivDualIso
      (CommRingCat.of D) Wfp
  haveI : IsIso eDual.inv.hom :=
    ⟨⟨eDual.hom.hom,
      congrArg (fun h => h.hom) eDual.inv_hom_id,
      congrArg (fun h => h.hom) eDual.hom_inv_id⟩⟩
  haveI : IsIso eS.inv := inferInstance
  haveI : IsIso (CategoryTheory.MonoidalClosed.pre eS.inv) := inferInstance
  haveI : IsIso ((CategoryTheory.MonoidalClosed.pre eS.inv).app
      (𝟙_ (Spec (CommRingCat.of D)).Modules)) := inferInstance
  haveI : IsIso ((Scheme.Modules.pullbackSymmetricPowerComparison
      (Module.Grassmannian.toSchemeHom N) 3).app
      (SheafOfModules.dual (R := G.sheaf) E.obj)) := inferInstance
  let eΦ₁ :=
    (eqToIso
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
          (Module.Grassmannian.toSchemeHom N) E.dual).symm) ≪≫
      asIso mid ≪≫
      eqToIso
        (congrArg (SheafOfModules.dual (R := (Spec (CommRingCat.of D)).sheaf))
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
            (Module.Grassmannian.toSchemeHom N) E))
  let eΦ₂ := asIso ((CategoryTheory.MonoidalClosed.pre eS.inv).app
      (𝟙_ (Spec (CommRingCat.of D)).Modules))
  let eΦ₃ := asIso eDual.inv.hom
  let ec₁ := asIso ((Scheme.Modules.pullbackSymmetricPowerComparison
      (Module.Grassmannian.toSchemeHom N) 3).app
      (SheafOfModules.dual (R := G.sheaf) E.obj))
  let eComp :=
    ec₁ ≪≫
      (SheafOfModules.symmetricPower (Spec (CommRingCat.of D)).sheaf 3).mapIso eΦ₁ ≪≫
      (SheafOfModules.symmetricPower (Spec (CommRingCat.of D)).sheaf 3).mapIso eΦ₂ ≪≫
      (SheafOfModules.symmetricPower (Spec (CommRingCat.of D)).sheaf 3).mapIso eΦ₃
  have heq :
      eComp.hom =
        (Scheme.Modules.pullbackSymmetricPowerComparison
            (Module.Grassmannian.toSchemeHom N) 3).app
          (SheafOfModules.dual (R := G.sheaf) E.obj) ≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of D)).sheaf 3).map
          (eqToHom
              (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                (Module.Grassmannian.toSchemeHom N) E.dual).symm ≫
            mid ≫
            eqToHom
              (congrArg (SheafOfModules.dual (R := (Spec (CommRingCat.of D)).sheaf))
                (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj
                  (Module.Grassmannian.toSchemeHom N) E))) ≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of D)).sheaf 3).map
          ((CategoryTheory.MonoidalClosed.pre eS.inv).app
            (𝟙_ (Spec (CommRingCat.of D)).Modules)) ≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of D)).sheaf 3).map
          eDual.inv.hom := by
    change (ec₁ ≪≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of D)).sheaf 3).mapIso eΦ₁ ≪≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of D)).sheaf 3).mapIso eΦ₂ ≪≫
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of D)).sheaf 3).mapIso eΦ₃).hom = _
    simp only [asIso_hom, Category.assoc]
    rfl
  have hB := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower_obj_obj 3
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)
  let Pb : G.Modules ⥤ (Spec (CommRingCat.of D)).Modules :=
    Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N)
  let tIso := TauCeti.AlgebraicGeometry.tildeSymmetricPowerIso 3 DualW
  let eB : (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N)).obj B.obj ≅
      tilde (DualW.symmetricPower 3) :=
    Pb.mapIso (eqToIso hB) ≪≫ eComp ≪≫ tIso.symm
  refine ⟨eB, ?_⟩
  change (Scheme.Modules.pullbackObjUnitIso (Module.Grassmannian.toSchemeHom N)).inv ≫
      Pb.map σ ≫ eB.hom =
    (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
      (tilde (DualW.symmetricPower 3))).symm
      ((tilde.toOpen (DualW.symmetricPower 3) ⊤).hom ⟨restrF, hrestr⟩)
  have hinner : (eqToHom hB.symm : _) ≫ eqToHom hB = 𝟙 _ :=
    (CategoryTheory.eqToHom_trans hB.symm hB).trans
      (CategoryTheory.eqToHom_refl _ _)
  have hcomp :
      Pb.map (eqToHom hB.symm) ≫ Pb.map (eqToHom hB) = 𝟙 _ := by
    calc
      Pb.map (eqToHom hB.symm) ≫ Pb.map (eqToHom hB)
          = Pb.map (eqToHom hB.symm ≫ eqToHom hB) :=
            (Pb.map_comp (eqToHom hB.symm) (eqToHom hB)).symm
      _ = Pb.map (𝟙 _) := congrArg Pb.map hinner
      _ = 𝟙 _ := Pb.map_id _
  have hσ : Pb.map σ =
      Pb.map (formSection structureMap V S inc 3 F hF) ≫ Pb.map (eqToHom hB.symm) :=
    Pb.map_comp _ _
  have heB : eB.hom =
      Pb.map (eqToHom hB) ≫ eComp.hom ≫ tIso.inv := by
    rfl
  have hcancel :
      Pb.map (eqToHom hB.symm) ≫
          (Pb.map (eqToHom hB) ≫ (eComp.hom ≫ tIso.inv)) =
        eComp.hom ≫ tIso.inv := by
    rw [← Category.assoc, hcomp, Category.id_comp]
    rfl
  have huse : ((Scheme.Modules.pullbackObjUnitIso
        (Module.Grassmannian.toSchemeHom N)).inv ≫
      Pb.map (formSection structureMap V S inc 3 F hF) ≫ eComp.hom) =
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        (tilde (DualW.symmetricPower 3))).symm
        ((tilde.toOpen (DualW.symmetricPower 3) ⊤).hom ⟨restrF, hrestr⟩) ≫
          tIso.hom := by
    change ((Scheme.Modules.pullbackObjUnitIso
        (Module.Grassmannian.toSchemeHom N)).inv ≫
      (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N)).map
        (formSection structureMap V S inc 3 F hF) ≫ eComp.hom) = _
    refine heval.trans ?_
    exact congrArg (fun t => (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
      (tilde (DualW.symmetricPower 3))).symm
      ((tilde.toOpen (DualW.symmetricPower 3) ⊤).hom ⟨restrF, hrestr⟩) ≫ t)
      (show tIso.hom = tIso.hom from rfl)
  rw [hσ, heB]
  simp only [Category.assoc]
  have hmid :
      (Scheme.Modules.pullbackObjUnitIso (Module.Grassmannian.toSchemeHom N)).inv ≫
          Pb.map (formSection structureMap V S inc 3 F hF) ≫
            (Pb.map (eqToHom hB.symm) ≫
              (Pb.map (eqToHom hB) ≫ (eComp.hom ≫ tIso.inv))) =
        (Scheme.Modules.pullbackObjUnitIso (Module.Grassmannian.toSchemeHom N)).inv ≫
          Pb.map (formSection structureMap V S inc 3 F hF) ≫
            (eComp.hom ≫ tIso.inv) :=
    congrArg (fun x =>
      (Scheme.Modules.pullbackObjUnitIso (Module.Grassmannian.toSchemeHom N)).inv ≫
        Pb.map (formSection structureMap V S inc 3 F hF) ≫ x) hcancel
  have hL :
      (Scheme.Modules.pullbackObjUnitIso (Module.Grassmannian.toSchemeHom N)).inv ≫
          Pb.map (formSection structureMap V S inc 3 F hF) ≫
            (eComp.hom ≫ tIso.inv) =
        ((Scheme.Modules.pullbackObjUnitIso (Module.Grassmannian.toSchemeHom N)).inv ≫
          Pb.map (formSection structureMap V S inc 3 F hF) ≫ eComp.hom) ≫
            tIso.inv :=
    (congrArg
      (fun x =>
        (Scheme.Modules.pullbackObjUnitIso (Module.Grassmannian.toSchemeHom N)).inv ≫ x)
      (Category.assoc
        (Pb.map (formSection structureMap V S inc 3 F hF))
        eComp.hom tIso.inv).symm).trans
      (Category.assoc
        (Scheme.Modules.pullbackObjUnitIso (Module.Grassmannian.toSchemeHom N)).inv
        (Pb.map (formSection structureMap V S inc 3 F hF) ≫ eComp.hom)
        tIso.inv).symm
  have hfinal :
      (Scheme.Modules.pullbackObjUnitIso (Module.Grassmannian.toSchemeHom N)).inv ≫
          Pb.map (formSection structureMap V S inc 3 F hF) ≫
            (eComp.hom ≫ tIso.inv) =
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          (tilde (DualW.symmetricPower 3))).symm
          ((tilde.toOpen (DualW.symmetricPower 3) ⊤).hom ⟨restrF, hrestr⟩) :=
    hL.trans ((Iso.comp_inv_eq tIso).mpr huse)
  exact hmid.trans hfinal

end HodgeAtoms
