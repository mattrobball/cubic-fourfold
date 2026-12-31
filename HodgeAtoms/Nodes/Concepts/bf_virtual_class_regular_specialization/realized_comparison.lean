module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.comm_pushout
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.model_sections
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.coordinate_tests

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤

set_option backward.isDefEq.respectTransparency false in
/-- A linear map transported via terminal sections agrees with the
prescribed Zariski map of sections. -/
theorem regularSpecialization_realizedArrow {U : Scheme.{u}}
    (i : (TopChart U) ≅ schemeEtaleObj U (𝟙 U))
    {M N : DifferentialStackModules (schemeStack U)} (f : M ⟶ N)
    {V W : U.Modules}
    (b : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj V.val ≅ schemeEtaleZariskiModulePresheaf U M)
    (c : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj W.val ≅ schemeEtaleZariskiModulePresheaf U N)
    (g : Γ(V, ⊤) →ₗ[Γ(U, ⊤)] Γ(W, ⊤)) :
    let Z := schemeEtaleObj U (𝟙 U)
    let H := SheafOfModules.evaluation (ringCatSheaf (structureSheafCommRing
      (schemeStack U).toSchPseudofunctor)) (op Z)
    ∀ (e : Γ(V, ⊤) ≃+ M.val.obj (op Z)) (l : Γ(W, ⊤) ≃+ N.val.obj (op Z)),
    (∀ x, e x = M.val.map i.inv.op (cast (etaleZariskiDirectImage_obj_eq_top U M ⊤)
      (b.hom.app (op ⊤) (ULift.up x)))) →
    (∀ y, l y = N.val.map i.inv.op (cast (etaleZariskiDirectImage_obj_eq_top U N ⊤)
      (c.hom.app (op ⊤) (ULift.up y)))) →
    (∀ x, l (g x) = H.map f (e x)) →
    ∀ x y, ((Sheaf.moduleDirectImage.{u+1} (etaleZariskiRingedToposMorphism U)).map f).val.app
      (op (AsSmall.up.obj (⊤ : U.Opens))) (b.hom.app (op ⊤) (ULift.up x)) =
      c.hom.app (op ⊤) (ULift.up y) → g x = y := by
  intro Z H e l he hl hg x y hxy
  exact l.injective ((hg x).trans ((congrArg (f.val.app (op Z))
    (he x)).trans ((regularSpecialization_modelNaturality U i f _ _ hxy).trans (hl y).symm)))

set_option backward.isDefEq.respectTransparency false in
/-- On an affine scheme, realizations of the four étale modules in a
strict obstruction comparison give a comparison of ordinary section
modules. It respects the prescribed action on realized sections. -/
theorem regularSpecialization_realizedComparison {U : Scheme.{u}} [IsAffine U]
    {A B M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))}
    (ha : A.IsQuasicoherent) (hb : B.IsQuasicoherent)
    (hm : M.IsQuasicoherent) (hn : N.IsQuasicoherent)
    {δ : A ⟶ B} {d : M ⟶ N} {u : A ⟶ M} {v : B ⟶ N} (w : u ≫ d = δ ≫ v)
    (h₀ : IsIso (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) u v w) 0))
    (h₁ : Epi (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) u v w) (-1)))
    (A₁ B₁ M₁ N₁ : U.Modules)
    (bA : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj A₁.val ≅ schemeEtaleZariskiModulePresheaf U A)
    (bB : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj B₁.val ≅ schemeEtaleZariskiModulePresheaf U B)
    (bM : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj M₁.val ≅ schemeEtaleZariskiModulePresheaf U M)
    (bN : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj N₁.val ≅ schemeEtaleZariskiModulePresheaf U N) :
    let G := Sheaf.moduleDirectImage.{u+1} (etaleZariskiRingedToposMorphism U)
    let V := op (AsSmall.up.obj (⊤ : U.Opens))
    ∃ (δ' : Γ(A₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(B₁, ⊤)) (d' : Γ(M₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(N₁, ⊤))
      (u' : Γ(A₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(M₁, ⊤)) (v' : Γ(B₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(N₁, ⊤)),
      (∀ x y, (G.map δ).val.app V (bA.hom.app (op ⊤) (ULift.up x)) =
        bB.hom.app (op ⊤) (ULift.up y) → δ' x = y) ∧
      (∀ x y, (G.map d).val.app V (bM.hom.app (op ⊤) (ULift.up x)) =
        bN.hom.app (op ⊤) (ULift.up y) → d' x = y) ∧
      (∀ x y, (G.map u).val.app V (bA.hom.app (op ⊤) (ULift.up x)) =
        bM.hom.app (op ⊤) (ULift.up y) → u' x = y) ∧
      (∀ x y, (G.map v).val.app V (bB.hom.app (op ⊤) (ULift.up x)) =
        bN.hom.app (op ⊤) (ULift.up y) → v' x = y) ∧
      (∀ x, v' (δ' x) = d' (u' x)) ∧
      (∀ y, d' y = 0 → ∃ x, δ' x = 0 ∧ u' x = y) ∧
      (∀ z, v' z ∈ LinearMap.range d' → z ∈ LinearMap.range δ') ∧
      (∀ y, ∃ z, v' z - y ∈ LinearMap.range d') := by
  intro G V
  obtain ⟨i⟩ := regularSpecialization_topIso U
  obtain ⟨k, hk⟩ := regularSpecialization_modelSections U i
  obtain ⟨eA, heA, hsA⟩ := hk A A₁ bA
  obtain ⟨eB, heB, hsB⟩ := hk B B₁ bB
  obtain ⟨eM, heM, hsM⟩ := hk M M₁ bM
  obtain ⟨eN, heN, hsN⟩ := hk N N₁ bN
  have h := regularSpecialization_commPushout ha hb hm hn w h₀ h₁
  obtain ⟨δ', d', u', v', hδ, hd, hu, hv, rest⟩ := regularSpecialization_coordinateTests
    (R := Γ(U, ⊤)) (S := (structureSheafCommRing (schemeStack U).toSchPseudofunctor).obj.obj
      (op (schemeEtaleObj U (𝟙 U))))
    (A' := Γ(A₁, ⊤)) (B' := Γ(B₁, ⊤)) (M' := Γ(M₁, ⊤)) (N' := Γ(N₁, ⊤))
    h k eA eB eM eN hsA hsB hsM hsN
  refine ⟨δ', d', u', v', ?_, ?_, ?_, ?_, rest⟩
  · exact regularSpecialization_realizedArrow i δ bA bB δ' eA eB heA heB hδ
  · exact regularSpecialization_realizedArrow i d bM bN d' eM eN heM heN hd
  · exact regularSpecialization_realizedArrow i u bA bM u' eA eM heA heM hu
  · exact regularSpecialization_realizedArrow i v bB bN v' eB eN heB heN hv

end HodgeAtoms.Stack
