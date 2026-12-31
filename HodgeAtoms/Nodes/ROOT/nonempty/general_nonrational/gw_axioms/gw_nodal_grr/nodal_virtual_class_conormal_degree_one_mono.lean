module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding.api
import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
import TauCeti.AlgebraicGeometry.RelativeSpec.Equivalence
import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open GradedQuasicoherentAlgebra

namespace HodgeAtoms.Stack

universe u

/-- On any closed immersion `i : U ⟶ P` and finite locally free sheaf `E` on `U`, the morphism
`normalConeToTotalSpace i E q : C_{U/P} ⟶ totalSpaceScheme U E` uniquely determines the
conormal morphism `q : E^∨ ⟶ i.conormal`. -/
theorem normalConeToTotalSpace_injective_of_hom
    {U P : Scheme.{u}} (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    (E : FiniteLocallyFreeSheaf U) (q₁ q₂ : E.dual.obj ⟶ i.conormal.obj)
    (h : normalConeToTotalSpace i E q₁ = normalConeToTotalSpace i E q₂) :
    q₁ = q₂ := by
  let q₁' : (FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual ⟶ i.conormal :=
    ObjectProperty.homMk q₁
  let q₂' : (FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual ⟶ i.conormal :=
    ObjectProperty.homMk q₂
  have hfac : ∀ (q : E.dual.obj ⟶ i.conormal.obj),
      normalConeToTotalSpace i E q =
        (MorphismProperty.Over.forget _ _ U).map
          ((relativeSpec U).map
            ((symmetricAlgebra U).map (ObjectProperty.homMk q :
                (FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual ⟶ i.conormal) ≫
              toQuasicoherentAlgebra.map i.symmetricAlgebraToNormalConeAlgebra).op) := by
    intro q
    let q' : (FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual ⟶ i.conormal :=
      ObjectProperty.homMk q
    let C := Over.mk i.normalConeToBase
    let ε := (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver
    let σ := (MorphismProperty.Over.forget _ _ U).map
      ((relativeSpec U).map ((symmetricAlgebra U).map q').op)
    have hcomp : normalConeToTotalSpace i E q = ε ≫ σ := by
      apply (relativeSpecSymmetricAlgebraPullbackHomEquiv
        ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual) C).injective
      have h₁ := normalConeToTotalSpace_linearForm i E q (S := C) (𝟙 C)
      refine (congrArg _ (Category.id_comp _).symm).trans (h₁.trans ?_)
      refine Eq.trans (congrArg (fun m => (Scheme.Modules.pullback C.hom).map q ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal C m) (Category.id_comp ε)) ?_
      exact (relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map q' C ε).symm
    have hmap : ε ≫ σ = (MorphismProperty.Over.forget _ _ U).map
        ((relativeSpec U).map
          ((symmetricAlgebra U).map q' ≫
            toQuasicoherentAlgebra.map i.symmetricAlgebraToNormalConeAlgebra).op) := by
      dsimp only [ε, σ]
      rw [i.normalConeToNormalSheafOver_def]
      exact ((MorphismProperty.Over.forget _ _ U).map_comp _ _).symm.trans
        (congrArg (MorphismProperty.Over.forget _ _ U).map
          (((relativeSpec U).map_comp _ _).symm.trans
            (congrArg (relativeSpec U).map op_comp.symm)))
    exact hcomp.trans hmap
  rw [hfac q₁, hfac q₂] at h
  have h1 : (relativeSpec U).map
      ((symmetricAlgebra U).map q₁' ≫
        toQuasicoherentAlgebra.map i.symmetricAlgebraToNormalConeAlgebra).op =
      (relativeSpec U).map
      ((symmetricAlgebra U).map q₂' ≫
        toQuasicoherentAlgebra.map i.symmetricAlgebraToNormalConeAlgebra).op :=
    (MorphismProperty.Over.forget _ _ U).map_injective h
  have h2 : ((symmetricAlgebra U).map q₁' ≫
        toQuasicoherentAlgebra.map i.symmetricAlgebraToNormalConeAlgebra).op =
      ((symmetricAlgebra U).map q₂' ≫
        toQuasicoherentAlgebra.map i.symmetricAlgebraToNormalConeAlgebra).op :=
    (relativeSpec U).map_injective h1
  have h3 : (symmetricAlgebra U).map q₁' ≫
        toQuasicoherentAlgebra.map i.symmetricAlgebraToNormalConeAlgebra =
      (symmetricAlgebra U).map q₂' ≫
        toQuasicoherentAlgebra.map i.symmetricAlgebraToNormalConeAlgebra :=
    Quiver.Hom.op_inj h2
  have hgrad : ∀ (q' : (FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual ⟶ i.conormal),
      (symmetricAlgebra U).map q' ≫
        toQuasicoherentAlgebra.map i.symmetricAlgebraToNormalConeAlgebra =
      toQuasicoherentAlgebra.map
        ((gradedSymmetricAlgebra U).map q' ≫ i.symmetricAlgebraToNormalConeAlgebra) := fun q' => by
    rw [Functor.map_comp]
    rfl
  rw [hgrad q₁', hgrad q₂'] at h3
  let A := (gradedSymmetricAlgebra U).obj ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual)
  let f₁ : A ⟶ i.normalConeAlgebra :=
    (gradedSymmetricAlgebra U).map q₁' ≫ i.symmetricAlgebraToNormalConeAlgebra
  let f₂ : A ⟶ i.normalConeAlgebra :=
    (gradedSymmetricAlgebra U).map q₂' ≫ i.symmetricAlgebraToNormalConeAlgebra
  have hcomp_deg : ∀ f : A ⟶ i.normalConeAlgebra,
      ιTotal A 1 ≫ (toQuasicoherentAlgebra.map f).hom.hom.hom ≫ πTotal i.normalConeAlgebra 1 =
        f.hom.hom.hom 1 := fun f =>
    (congrArg (ιTotal A 1 ≫ ·) (toQuasicoherentAlgebra_map_πTotal f 1)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f.hom.hom.hom 1) (ιTotal_πTotal_self A 1)).trans
          (Category.id_comp _)))
  have h4 : f₁.hom.hom.hom 1 = f₂.hom.hom.hom 1 :=
    (hcomp_deg f₁).symm.trans
      ((congrArg (fun g => ιTotal A 1 ≫ g.hom.hom.hom ≫ πTotal i.normalConeAlgebra 1) h3).trans
        (hcomp_deg f₂))
  have hdeg_eq : degreeOne.map f₁ = degreeOne.map f₂ := by
    apply ObjectProperty.hom_ext
    rw [degree_map_hom f₁ 1, degree_map_hom f₂ 1, h4]
  have hdeg_simp : ∀ (q' : (FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual ⟶ i.conormal),
      degreeOne.map ((gradedSymmetricAlgebra U).map q' ≫ i.symmetricAlgebraToNormalConeAlgebra) =
        (gradedSymmetricAlgebraDegreeOneIso U).hom.app
          ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual) ≫ q' ≫
          eqToHom i.conormal_eq_degreeOne := fun q' => by
    have hnat : degreeOne.map ((gradedSymmetricAlgebra U).map q') ≫
        (gradedSymmetricAlgebraDegreeOneIso U).hom.app i.conormal =
        (gradedSymmetricAlgebraDegreeOneIso U).hom.app
          ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual) ≫ q' :=
      (gradedSymmetricAlgebraDegreeOneIso U).hom.naturality q'
    rw [degreeOne.map_comp, i.degreeOne_map_symmetricAlgebraToNormalConeAlgebra,
      ← Category.assoc, hnat, Category.assoc]
  have h5 : (gradedSymmetricAlgebraDegreeOneIso U).hom.app
        ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual) ≫
        q₁' ≫ eqToHom i.conormal_eq_degreeOne =
      (gradedSymmetricAlgebraDegreeOneIso U).hom.app
        ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual) ≫
        q₂' ≫ eqToHom i.conormal_eq_degreeOne :=
    (hdeg_simp q₁').symm.trans (hdeg_eq.trans (hdeg_simp q₂'))
  have h6 : q₁' ≫ eqToHom i.conormal_eq_degreeOne = q₂' ≫ eqToHom i.conormal_eq_degreeOne :=
    (cancel_epi ((gradedSymmetricAlgebraDegreeOneIso U).hom.app _)).1 h5
  have h7 : q₁' = q₂' := (cancel_mono (eqToHom i.conormal_eq_degreeOne)).1 h6
  exact congrArg (fun f => f.hom) h7

/-- Postcomposing `normalConeToTotalSpace i E₁ q₁` with `(totalSpaceScheme U).map φ` for a
morphism `φ : E₁ ⟶ E₂` of finite locally free sheaves equals `normalConeToTotalSpace` for the
precomposed dual map `φ^∨ ≫ q₁`. -/
theorem normalConeToTotalSpace_comp_totalSpaceScheme_map
    {U P : Scheme.{u}} (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    {E₁ E₂ : FiniteLocallyFreeSheaf U} (q₁ : E₁.dual.obj ⟶ i.conormal.obj) (φ : E₁ ⟶ E₂) :
    normalConeToTotalSpace i E₁ q₁ ≫
      (MorphismProperty.Over.forget _ _ U).map ((totalSpaceScheme U).map φ) =
      normalConeToTotalSpace i E₂
        ((FiniteLocallyFreeSheaf.dualFunctor.map φ.op).hom ≫ q₁) := by
  let C := Over.mk i.normalConeToBase
  apply (relativeSpecSymmetricAlgebraPullbackHomEquiv
    ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E₂.dual) C).injective
  let a : (FiniteLocallyFreeSheaf.toQuasicoherent U).obj E₂.dual ⟶
      (FiniteLocallyFreeSheaf.toQuasicoherent U).obj E₁.dual :=
    (FiniteLocallyFreeSheaf.toQuasicoherent U).map (FiniteLocallyFreeSheaf.dualFunctor.map φ.op)
  have h1 : relativeSpecSymmetricAlgebraPullbackHomEquiv
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E₂.dual) C
      (normalConeToTotalSpace i E₁ q₁ ≫
        (MorphismProperty.Over.forget _ _ U).map ((totalSpaceScheme U).map φ)) =
      (Scheme.Modules.pullback C.hom).map a.hom ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv
          ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E₁.dual) C
          (normalConeToTotalSpace i E₁ q₁) := by
    rw [totalSpaceScheme_map]
    exact relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map a C
      (normalConeToTotalSpace i E₁ q₁)
  have h2 : relativeSpecSymmetricAlgebraPullbackHomEquiv
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E₁.dual) C
      (normalConeToTotalSpace i E₁ q₁) =
      (Scheme.Modules.pullback C.hom).map q₁ ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal C
          ((MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) := by
    have h := normalConeToTotalSpace_linearForm i E₁ q₁ (S := C) (𝟙 C)
    exact (congrArg _ (Category.id_comp _).symm).trans
      (h.trans (congrArg (_ ≫ ·) (congrArg _ (Category.id_comp _))))
  have h3 : relativeSpecSymmetricAlgebraPullbackHomEquiv
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E₂.dual) C
      (normalConeToTotalSpace i E₂
        ((FiniteLocallyFreeSheaf.dualFunctor.map φ.op).hom ≫ q₁)) =
      (Scheme.Modules.pullback C.hom).map
        ((FiniteLocallyFreeSheaf.dualFunctor.map φ.op).hom ≫ q₁) ≫
        relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal C
          ((MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver) := by
    have h := normalConeToTotalSpace_linearForm i E₂
      ((FiniteLocallyFreeSheaf.dualFunctor.map φ.op).hom ≫ q₁) (S := C) (𝟙 C)
    exact (congrArg _ (Category.id_comp _).symm).trans
      (h.trans (congrArg (_ ≫ ·) (congrArg _ (Category.id_comp _))))
  refine h1.trans ((congrArg ((Scheme.Modules.pullback C.hom).map a.hom ≫ ·) h2).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans ?_).trans h3.symm
  exact congrArg (· ≫ _) ((Scheme.Modules.pullback C.hom).map_comp a.hom q₁).symm

/-- Given two finite locally free sheaves `E₁, E₂` on `U` whose duals are both identified with
the conormal sheaf `i.conormal` of a closed immersion `i : U ⟶ P`, there is a unique morphism
`ψ : E₁ ⟶ E₂` whose induced total-space morphism intertwines the two normal-cone embeddings,
and this unique morphism is an isomorphism. -/
theorem exists_unique_bundleIso_intertwining_normalConeToTotalSpace
    {U P : Scheme.{u}} (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    (E₁ E₂ : FiniteLocallyFreeSheaf U)
    (q₁ : E₁.dual.obj ≅ i.conormal.obj) (q₂ : E₂.dual.obj ≅ i.conormal.obj) :
    ∃ ψ : E₁ ≅ E₂,
      normalConeToTotalSpace i E₁ q₁.hom ≫
        (MorphismProperty.Over.forget _ _ U).map ((totalSpaceScheme U).map ψ.hom) =
        normalConeToTotalSpace i E₂ q₂.hom ∧
      ∀ ψ' : E₁ ⟶ E₂,
        normalConeToTotalSpace i E₁ q₁.hom ≫
          (MorphismProperty.Over.forget _ _ U).map ((totalSpaceScheme U).map ψ') =
          normalConeToTotalSpace i E₂ q₂.hom →
        ψ' = ψ.hom := by
  have : (FiniteLocallyFreeSheaf.dualFunctor (X := U)).IsEquivalence :=
    FiniteLocallyFreeSheaf.dualEquiv_inverse (X := U) ▸
      (FiniteLocallyFreeSheaf.dualEquiv (X := U)).isEquivalence_inverse
  let gIso : FiniteLocallyFreeSheaf.dualFunctor.obj (op E₂) ≅
      FiniteLocallyFreeSheaf.dualFunctor.obj (op E₁) :=
    ObjectProperty.isoMk _ (q₂ ≪≫ q₁.symm)
  let ψOp : op E₂ ≅ op E₁ := FiniteLocallyFreeSheaf.dualFunctor.preimageIso gIso
  let ψ : E₁ ≅ E₂ :=
    { hom := ψOp.hom.unop
      inv := ψOp.inv.unop
      hom_inv_id := Quiver.Hom.op_inj ψOp.inv_hom_id
      inv_hom_id := Quiver.Hom.op_inj ψOp.hom_inv_id }
  have hdual_ψ : FiniteLocallyFreeSheaf.dualFunctor.map ψ.hom.op = gIso.hom :=
    FiniteLocallyFreeSheaf.dualFunctor.map_preimage gIso.hom
  refine ⟨ψ, ?_, ?_⟩
  · rw [normalConeToTotalSpace_comp_totalSpaceScheme_map, hdual_ψ]
    exact congrArg (normalConeToTotalSpace i E₂)
      ((Category.assoc q₂.hom q₁.inv q₁.hom).trans
        ((congrArg (q₂.hom ≫ ·) q₁.inv_hom_id).trans (Category.comp_id q₂.hom)))
  · intro ψ' hψ'
    rw [normalConeToTotalSpace_comp_totalSpaceScheme_map] at hψ'
    have hq_eq : (FiniteLocallyFreeSheaf.dualFunctor.map ψ'.op).hom ≫ q₁.hom = q₂.hom :=
      normalConeToTotalSpace_injective_of_hom i E₂ _ _ hψ'
    have hdual_eq : FiniteLocallyFreeSheaf.dualFunctor.map ψ'.op =
        FiniteLocallyFreeSheaf.dualFunctor.map ψ.hom.op := by
      rw [hdual_ψ]
      apply ObjectProperty.hom_ext
      change (FiniteLocallyFreeSheaf.dualFunctor.map ψ'.op).hom = q₂.hom ≫ q₁.inv
      exact (Category.comp_id _).symm.trans
        ((congrArg (_ ≫ ·) q₁.hom_inv_id.symm).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q₁.inv) hq_eq)))
    exact Quiver.Hom.op_inj (FiniteLocallyFreeSheaf.dualFunctor.map_injective hdual_eq)

end HodgeAtoms.Stack
