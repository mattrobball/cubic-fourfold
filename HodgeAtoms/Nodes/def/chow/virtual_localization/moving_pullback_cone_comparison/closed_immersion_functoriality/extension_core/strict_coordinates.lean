module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_sections

import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorExteriorSymmetricConstruction
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

set_option quotPrecheck false in
local notation "TopChart" S =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj ⊤

open HomologicalComplex
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_strictCoordinates
    {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (c : RelativeConeEmbeddingChart p)
    (P : DifferentialStackModules X ⥤ DifferentialStackModules (schemeStack c.U))
    [IsAffine c.U] {Y Y₀ : DifferentialStackModules X} (d : Y ⟶ Y₀)
    {M₁ J N₁ : c.U.Modules} (a : M₁ ≅ J) (f : M₁ ⟶ N₁)
    (hm : M₁.IsQuasicoherent) (hn : N₁.IsQuasicoherent) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject c).object
    let G := Sheaf.moduleDirectImage.{1} (etaleZariskiRingedToposMorphism c.U)
    let opens : c.U.Opens ≌ AsSmall.{1} c.U.Opens := AsSmall.equiv
    let V := op (opens.functor.obj ⊤)
    let A := P.obj Y
    let B := P.obj Y₀
    let F := normalChartEtaleModule c.U
    let M := F.obj M₁
    let N := F.obj N₁
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism c.U))
    ∀ (k : R.obj.obj (op Z) ≃+* Γ(c.U, ⊤))
      (s : ∀ W : DifferentialStackModules X, W.val.obj (op Z) → (P.obj W).val.obj (op (TopChart c.U)))
      (_ : ∀ (W : DifferentialStackModules X) (V₁ : c.U.Modules)
        (bV : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj V₁.val ≅ schemeEtaleZariskiModulePresheaf c.U (P.obj W)),
        ∃ l : W.val.obj (op Z) ≃+ Γ(V₁, ⊤),
          (∀ (r : R.obj.obj (op Z)) x, l (r • x) = k r • l x) ∧
          ∀ x, cast (etaleZariskiDirectImage_obj_eq_top c.U (P.obj W) ⊤)
            (bV.hom.app (op ⊤) (ULift.up (l x))) = s W x)
      (_ : A.IsQuasicoherent) (_ : B.IsQuasicoherent)
      (A₁ B₁ : c.U.Modules)
      (bA : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj A₁.val ≅ schemeEtaleZariskiModulePresheaf c.U A)
      (bB : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj B₁.val ≅ schemeEtaleZariskiModulePresheaf c.U B)
      {T : DifferentialStackModules (schemeStack c.U)} (γ : A ⟶ T) (b : T ≅ M)
      (r : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf c.U T)
      (t : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf c.U M)
      (_ : isChartEtaleModuleComparison c.U J M t (F.map a.inv))
      (_ : ∀ (D : c.U.Opens) (z : J.val.obj (op D)),
        (G.map b.hom).val.app (op (AsSmall.equiv.functor.obj D)) (r.hom.app (op D) (ULift.up z)) =
          t.hom.app (op D) (ULift.up z))
      (δ : A ⟶ B)
      (_ : ∀ x, s Y₀ (d.val.app (op Z) x) =
        δ.val.app (op (TopChart c.U)) (s Y x))
      (v : B ⟶ N) (w : (γ ≫ b.hom) ≫ F.map f = δ ≫ v)
    (_ : IsIso (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) (γ ≫ b.hom) v w) 0))
    (_ : Epi (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) (γ ≫ b.hom) v w) (-1)))
      (_ : Epi γ),
    ∃ (q : Y.val.obj (op Z) → Γ(M₁, ⊤)),
      (∀ x, γ.val.app (op (TopChart c.U)) (s Y x) =
        (uD.hom.app T).hom.app V (r.hom.app (op ⊤) (ULift.up (Scheme.Modules.Hom.app a.hom ⊤ (q x))))) ∧
    ∃ (j : Y₀.val.obj (op Z) ≃+ Γ(B₁, ⊤)) (v' : Γ(B₁, ⊤) →ₗ[Γ(c.U, ⊤)] Γ(N₁, ⊤)),
      (∀ (r : R.obj.obj (op Z)) x, j (r • x) = k r • j x) ∧ Function.Surjective v' ∧
      ∀ x, v' (j (d.val.app (op Z) x)) = Scheme.Modules.Hom.app f ⊤ (q x) := by
  intro R Z G opens V A B F M N uD k s coords ha hb A₁ B₁ bA bB T γ b r t ht hbt δ hδ v w h₀ h₁ hepi
  have lift (x : T.val.obj (op (TopChart c.U))) : ∃ y : Γ(M₁, ⊤),
      x = (uD.hom.app T).hom.app V (r.hom.app (op ⊤) (ULift.up (Scheme.Modules.Hom.app a.hom ⊤ y))) := by
    obtain ⟨z,hz⟩ := (ConcreteCategory.bijective_of_isIso ((uD.hom.app T).hom.app V)).2 x
    let t := r.inv.app (op ⊤) z
    have hr : r.hom.app (op ⊤) t = z := Stacks.PresheafOfModules.iso_hom_app_inv_apply r _ z
    have : IsIso (Scheme.Modules.Hom.app a.hom ⊤) :=
      (Scheme.Modules.Hom.isIso_iff_isIso_app.mp a.isIso_hom) ⊤
    obtain ⟨y,hy⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.Modules.Hom.app a.hom ⊤)).2 t.down
    exact ⟨y, by rw [hy, show ULift.up t.down = t from rfl, hr, hz]⟩
  choose q hq using fun x => lift (γ.val.app (op (TopChart c.U)) (s Y x))
  refine ⟨q,hq,?_⟩
  obtain ⟨l,_,el⟩ := coords Y A₁ bA
  obtain ⟨j,hj,ej⟩ := coords Y₀ B₁ bB
  obtain ⟨v',hv⟩ := coneSpecialization_strictSections (U := c.U) (A := A) (B := B)
    (d.val.app (op Z)) (s Y) (s Y₀) a f hm hn ha hb A₁ B₁ bA bB δ hδ l j el ej
    γ b r t ht (hbt ⊤) v w h₀ h₁ hepi q hq
  exact ⟨j,v',hj,hv⟩

end HodgeAtoms.Stack
