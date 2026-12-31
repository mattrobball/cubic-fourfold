module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_square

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
/-- From a strict comparison on the embedding chart and models of the
source terms, choose coordinates for the ordinary comparison preserving
the point of the frame and the action of the source differential. -/
theorem regularSpecialization_chartSquare
    {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (c : RelativeConeEmbeddingChart p)
    (P : DifferentialStackModules X ⥤ DifferentialStackModules (schemeStack c.U))
    [IsAffine c.U] {Y Y₀ : DifferentialStackModules X} (d : Y ⟶ Y₀)
    {M₁ J N₁ : c.U.Modules} (a : M₁ ≅ J) (f : M₁ ⟶ N₁)
    (hm : M₁.IsQuasicoherent) (hn : N₁.IsQuasicoherent) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject c).object
    let G := Sheaf.moduleDirectImage.{1} (etaleZariskiRingedToposMorphism c.U)
    let V := op (AsSmall.up.obj (⊤ : c.U.Opens))
    let A := P.obj Y
    let B := P.obj Y₀
    let F := normalChartEtaleModule c.U
    let M := F.obj M₁
    let N := F.obj N₁
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism c.U))
    ∀ (k : R.obj.obj (op Z) ≃+* Γ(c.U, ⊤))
      (s : ∀ W : DifferentialStackModules X, W.val.obj (op Z) → (P.obj W).val.obj (op (TopChart c.U)))
      (_ : ∀ (W : DifferentialStackModules X), SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) W →
        (P.obj W).IsQuasicoherent ∧ ∃ V₁ : c.U.Modules,
        Scheme.Modules.isFiniteLocallyFree c.U V₁ ∧ Module.Finite Γ(c.U, ⊤) Γ(V₁, ⊤) ∧
        Module.Projective Γ(c.U, ⊤) Γ(V₁, ⊤) ∧
        Nonempty (uliftModulePresheaf.{1} c.U.ringCatSheaf.obj V₁.val ≅ schemeEtaleZariskiModulePresheaf c.U (P.obj W)))
      (_ : ∀ (W : DifferentialStackModules X) (V₁ : c.U.Modules)
        (bV : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj V₁.val ≅ schemeEtaleZariskiModulePresheaf c.U (P.obj W)),
        ∃ l : W.val.obj (op Z) ≃+ Γ(V₁, ⊤),
          (∀ (r : R.obj.obj (op Z)) x, l (r • x) = k r • l x) ∧
          ∀ x, cast (etaleZariskiDirectImage_obj_eq_top c.U (P.obj W) ⊤)
            (bV.hom.app (op ⊤) (ULift.up (l x))) = s W x)
      (_ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) Y)
      (_ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) Y₀)
      {T : DifferentialStackModules (schemeStack c.U)} (γ : A ⟶ T) (b : T ≅ M)
      (r : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf c.U T)
      (t : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf c.U M)
      (_ : isChartEtaleModuleComparison c.U J M t (F.map a.inv))
      (_ : ∀ z : Γ(J, ⊤), (G.map b.hom).val.app V (r.hom.app (op ⊤) (ULift.up z)) =
        t.hom.app (op ⊤) (ULift.up z))
      (δ : A ⟶ B)
      (_ : ∀ x, s Y₀ (d.val.app (op Z) x) =
        δ.val.app (op (TopChart c.U)) (s Y x))
      (v : B ⟶ N) (w : (γ ≫ b.hom) ≫ F.map f = δ ≫ v)
    (_ : IsIso (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) (γ ≫ b.hom) v w) 0))
    (_ : Epi (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) (γ ≫ b.hom) v w) (-1)))
      {n : ℕ} (e : Fin n → Y.val.obj (op Z)) (q : Fin n → Γ(M₁, ⊤)),
      (∀ i, γ.val.app (op (TopChart c.U))
        (s Y (e i)) =
        (uD.hom.app T).hom.app V (r.hom.app (op ⊤) (ULift.up (a.hom.val.app (op ⊤) (q i))))) →
    let d' := (f.val.app (op ⊤)).hom
    ∃ (A₁ B₁ : c.U.Modules),
      Module.Finite Γ(c.U, ⊤) Γ(A₁, ⊤) ∧ Module.Projective Γ(c.U, ⊤) Γ(A₁, ⊤) ∧
      Module.Finite Γ(c.U, ⊤) Γ(B₁, ⊤) ∧ Module.Projective Γ(c.U, ⊤) Γ(B₁, ⊤) ∧
    ∃ (l : Y.val.obj (op Z) ≃+ Γ(A₁, ⊤)) (j : Y₀.val.obj (op Z) ≃+ Γ(B₁, ⊤)),
      (∀ (r : R.obj.obj (op Z)) x, l (r • x) = k r • l x) ∧
      (∀ (r : R.obj.obj (op Z)) x, j (r • x) = k r • j x) ∧
    ∃ (δ' : Γ(A₁, ⊤) →ₗ[Γ(c.U, ⊤)] Γ(B₁, ⊤))
      (u' : Γ(A₁, ⊤) →ₗ[Γ(c.U, ⊤)] Γ(M₁, ⊤)) (v' : Γ(B₁, ⊤) →ₗ[Γ(c.U, ⊤)] Γ(N₁, ⊤)),
      (∀ x, δ' (l x) = j (d.val.app (op Z) x)) ∧
      (∀ i, q i = u' (l (e i))) ∧
      (∀ x, v' (δ' x) = d' (u' x)) ∧
      (∀ y, d' y = 0 → ∃ x, δ' x = 0 ∧ u' x = y) ∧
      (∀ z, v' z ∈ LinearMap.range d' → z ∈ LinearMap.range δ') ∧
      (∀ y, ∃ z, v' z - y ∈ LinearMap.range d') := by
  intro R Z G V A B F M N uD k s models coords hY hY₀ T γ b r t ht hbt δ hδ v w h₀ h₁ n e q hq d'
  obtain ⟨ha, A₁, _, fa, pa, ⟨bA⟩⟩ := models Y hY
  obtain ⟨hb, B₁, _, fb, pb, ⟨bB⟩⟩ := models Y₀ hY₀
  obtain ⟨l, hl, el⟩ := coords Y A₁ bA
  obtain ⟨j, hj, ej⟩ := coords Y₀ B₁ bB
  refine ⟨A₁, B₁, fa, pa, fb, pb, l, j, hl, hj, ?_⟩
  exact regularSpecialization_markedSquare (U := c.U) (A := A) (B := B) (d.val.app (op Z))
    (s Y)
    (s Y₀)
    a f hm hn ha hb A₁ B₁ bA bB δ hδ l j el ej γ b r t ht hbt v w h₀ h₁ e q hq

end HodgeAtoms.Stack
