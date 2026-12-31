module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange
public import Hironaka.Scheme.ProjectiveBundle.Defs
import TauCeti.AlgebraicGeometry.Modules.LocallyBijective
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Evaluation
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.sections_tensor_bijective.tensor_localization
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.sections_tensor_bijective.unit_locally_injective
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.sections_tensor_bijective.unit_locally_surjective

public section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Opposite
open scoped TensorProduct

namespace HodgeAtoms.RelativeSegre

variable (S : Scheme.{u}) (F G : S.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- The canonical map from the tensor product of sections to sections of the sheaf tensor product. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.sections_tensor_map"]
noncomputable def sectionsTensorMap (U : S.Opens) :
    Γ(F, U) ⊗[Γ(S, U)] Γ(G, U) →ₗ[Γ(S, U)] Γ(F ⊗ G, U) := by
  letI := TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf S.sheaf
  letI := TauCeti.SheafOfModules.monoidalCategory S.sheaf
  letI := TauCeti.SheafOfModules.sheafificationMonoidal S.sheaf
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 S.ringCatSheaf.obj)
  letI := adj.rightAdjointLaxMonoidal
  let f := Functor.LaxMonoidal.μ (SheafOfModules.forget S.ringCatSheaf ⋙
    PresheafOfModules.restrictScalars (𝟙 S.ringCatSheaf.obj)) F G
  exact { toFun := fun x => (f.app (op U)) x
          map_add' := fun x y => (f.app (op U)).hom.map_add x y
          map_smul' := fun r x => (f.app (op U)).hom.map_smul r x }

/-- `sectionsTensorMap` on a pure tensor is the lax-monoidal comparison of the sections functor. -/
theorem sectionsTensorMap_tmul (U : S.Opens) (a : Γ(F, U)) (b : Γ(G, U)) :
    sectionsTensorMap S F G U (a ⊗ₜ[Γ(S, U)] b) =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) F G (a ⊗ₜ b) := by
  simp only [sectionsTensorMap, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 := SheafOfModules.sheafificationAdjunction_μ_eq_forget_μ (R := S.sheaf) F G
  letI := (PresheafOfModules.sheafificationAdjunction
    (𝟙 S.ringCatSheaf.obj)).rightAdjointLaxMonoidal
  have hμ : ((Functor.LaxMonoidal.μ (SheafOfModules.forget S.ringCatSheaf ⋙
        PresheafOfModules.restrictScalars (𝟙 S.ringCatSheaf.obj)) F G).app (Opposite.op U)) =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) F G := by
    rw [show ((Functor.LaxMonoidal.μ (SheafOfModules.forget S.ringCatSheaf ⋙
          PresheafOfModules.restrictScalars (𝟙 S.ringCatSheaf.obj)) F G).app (Opposite.op U)) =
        ((@Functor.LaxMonoidal.μ _ _ _ _ _ _ (SheafOfModules.forget S.ringCatSheaf)
            (TauCeti.SheafOfModules.forgetLaxMonoidal S.sheaf) F G).app (Opposite.op U)) from
      congrArg (fun φ => φ.app (Opposite.op U)) h1]
    letI := TauCeti.SheafOfModules.forgetLaxMonoidal S.sheaf
    letI := TauCeti.PresheafOfModulesOfCommRing.evaluationMonoidal (R := S.presheaf) (X := Opposite.op U)
    simp only [Scheme.Modules.sectionsFunctor]
    exact (CategoryTheory.Functor.LaxMonoidal.comp_μ (SheafOfModules.forget S.ringCatSheaf)
      (TauCeti.PresheafOfModulesOfCommRing.evaluation (R := S.presheaf) (Opposite.op U)) F G).symm
  exact congrArg (fun φ => (ConcreteCategory.hom φ) (a ⊗ₜ[Γ(S, U)] b)) hμ

omit [F.IsQuasicoherent] [G.IsQuasicoherent] in
/-- Naturality of `sectionsTensorMap` with respect to restriction along an inclusion of opens. -/
theorem sectionsTensorMap_restriction {W U' : S.Opens} (hWU : W ≤ U')
    (m : Γ(F, U')) (n : Γ(G, U')) :
    sectionsTensorMap S F G W (F.restrictionMap hWU m ⊗ₜ[Γ(S, W)] G.restrictionMap hWU n) =
      (F ⊗ G).restrictionMap hWU (sectionsTensorMap S F G U' (m ⊗ₜ[Γ(S, U')] n)) := by
  let _ := TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf S.sheaf
  let _ := TauCeti.SheafOfModules.monoidalCategory S.sheaf
  let _ := TauCeti.SheafOfModules.sheafificationMonoidal S.sheaf
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 S.ringCatSheaf.obj)
  let _ := adj.rightAdjointLaxMonoidal
  let μ := Functor.LaxMonoidal.μ (SheafOfModules.forget S.ringCatSheaf ⋙
    PresheafOfModules.restrictScalars (𝟙 S.ringCatSheaf.obj)) F G
  have hnat := μ.naturality (homOfLE (X := S.Opens) hWU).op
  exact congrArg (fun k => k (m ⊗ₜ[Γ(S, U')] n)) hnat

end HodgeAtoms.RelativeSegre


namespace HodgeAtoms.RelativeSegre

variable (S : Scheme.{u}) (F G : S.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- On every affine open, quasi-coherence makes the canonical tensor map on sections bijective. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.sections_tensor_bijective"]
theorem sections_tensor_bijective (U : S.affineOpens) :
    Function.Bijective (sectionsTensorMap S F G U) := by
  let _ := TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf S.sheaf
  let _ := TauCeti.SheafOfModules.monoidalCategory S.sheaf
  let _ := TauCeti.SheafOfModules.sheafificationMonoidal S.sheaf
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 S.ringCatSheaf.obj)
  let _ := adj.rightAdjointLaxMonoidal
  have hU : IsAffineOpen (U : S.Opens) := affineOpens_isAffineOpen U
  have hμ := (SheafOfModules.sheafificationAdjunction_μ_eq_forget_μ (R := S.sheaf) F G).trans
    (TauCeti.SheafOfModules.forget_μ S.sheaf F G)
  have hμ' : (Functor.LaxMonoidal.μ (SheafOfModules.forget S.ringCatSheaf ⋙
      PresheafOfModules.restrictScalars (𝟙 S.ringCatSheaf.obj)) F G) =
      (TauCeti.SheafOfModules.sheafificationForgetAdjunction S.sheaf).unit.app
        (F.val ⊗ G.val) ≫
        (SheafOfModules.forget S.ringCatSheaf).map (F.tensorUnderlyingIso G).inv := hμ
  let η := (TauCeti.SheafOfModules.sheafificationForgetAdjunction S.sheaf).unit.app
    (F.val ⊗ G.val)
  let ψ := (SheafOfModules.forget S.ringCatSheaf).map
    (F.tensorUnderlyingIso G).inv
  have hfun : ⇑(sectionsTensorMap S F G (U : S.Opens)) =
      ⇑(ψ.app (op (U : S.Opens))) ∘ ⇑(η.app (op (U : S.Opens))) := by
    funext x
    show (sectionsTensorMap S F G (U : S.Opens)) x = _
    have hμx : (Functor.LaxMonoidal.μ (SheafOfModules.forget S.ringCatSheaf ⋙
        PresheafOfModules.restrictScalars (𝟙 S.ringCatSheaf.obj)) F G).app
        (op (U : S.Opens)) x = (ψ.app (op (U : S.Opens))) ((η.app (op (U : S.Opens))) x) := by
      rw [hμ']
      rfl
    exact hμx
  have hη : Function.Bijective ⇑(η.app (op (U : S.Opens))) := by
    have hlocinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology S)
        ((PresheafOfModules.toPresheaf (S.presheaf ⋙ forget₂ CommRingCat RingCat)).map η) :=
      unitLocallyInjective S F G
    have hlocsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology S)
        ((PresheafOfModules.toPresheaf (S.presheaf ⋙ forget₂ CommRingCat RingCat)).map η) :=
      unitLocallySurjective S F G
    have hP : ∀ f : Γ(S, (U : S.Opens)), IsLocalizedModule (.powers f)
        ((((F.val ⊗ G.val : PresheafOfModulesOfCommRing S.presheaf)).map
          (homOfLE (S.basicOpen_le f)).op).hom) :=
      fun f => tensorLocalization S F G (U : S.Opens) hU f
    exact @AlgebraicGeometry.IsAffineOpen.bijective_app_of_isLocalizedModule _ _ _ _
      η hlocinj hlocsurj hU hP
  have hψ : Function.Bijective ⇑(ψ.app (op (U : S.Opens))) := by
    let e := (TauCeti.PresheafOfModulesOfCommRing.evaluation (R := S.presheaf)
      (op (U : S.Opens))).mapIso
      (((SheafOfModules.forget S.ringCatSheaf).mapIso (F.tensorUnderlyingIso G)).symm)
    have heq : ψ.app (op (U : S.Opens)) = e.hom := rfl
    rw [heq]
    exact @ConcreteCategory.bijective_of_isIso _ _ _ _ _ _ _ _ e.hom e.isIso_hom
  rw [hfun]
  exact hψ.comp hη

end HodgeAtoms.RelativeSegre

