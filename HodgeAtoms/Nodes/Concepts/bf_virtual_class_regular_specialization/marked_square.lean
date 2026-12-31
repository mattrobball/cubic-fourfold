module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_value
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.native_sections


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
/-- Read the prescribed section in the negative column of a strict
square on the marked generators. -/
theorem regularSpecialization_markedColumn
    {U : Scheme.{0}} {A : DifferentialStackModules (schemeStack U)}
    {Y : Type 1} (s : Y → A.val.obj (op (TopChart U)))
    {M₁ J : U.Modules} (a : M₁ ≅ J) :
    let G := Sheaf.moduleDirectImage.{1} (etaleZariskiRingedToposMorphism U)
    let V := op (AsSmall.up.obj (⊤ : U.Opens))
    let F := normalChartEtaleModule U
    let M := F.obj M₁
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    ∀
      (A₁ : U.Modules)
    (bA : uliftModulePresheaf.{1} U.ringCatSheaf.obj A₁.val ≅ schemeEtaleZariskiModulePresheaf U A)
      {T : DifferentialStackModules (schemeStack U)} (γ : A ⟶ T) (b : T ≅ M)
      (r : uliftModulePresheaf.{1} U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf U T)
      (t : uliftModulePresheaf.{1} U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf U M)
      (_ : isChartEtaleModuleComparison U J M t (F.map a.inv))
      (_ : ∀ z : Γ(J, ⊤), (G.map b.hom).val.app V (r.hom.app (op ⊤) (ULift.up z)) =
        t.hom.app (op ⊤) (ULift.up z))
      (bM : uliftModulePresheaf.{1} U.ringCatSheaf.obj M₁.val ≅ schemeEtaleZariskiModulePresheaf U M)
      (_ : isChartEtaleModuleComparison U M₁ M bM (𝟙 M))
      (l : Y → Γ(A₁, ⊤))
      (_ : ∀ x, cast (etaleZariskiDirectImage_obj_eq_top U A ⊤)
          (bA.hom.app (op ⊤) (ULift.up (l x))) =
          s x)
      (u' : Γ(A₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(M₁, ⊤))
      (_ : ∀ x y, (G.map (γ ≫ b.hom)).val.app V (bA.hom.app (op ⊤) (ULift.up x)) =
        bM.hom.app (op ⊤) (ULift.up y) → u' x = y)
      {n : ℕ} (e : Fin n → Y) (q : Fin n → Γ(M₁, ⊤)),
      (∀ i, γ.val.app (op (TopChart U))
        (s (e i)) =
        (uD.hom.app T).hom.app V (r.hom.app (op ⊤) (ULift.up (a.hom.val.app (op ⊤) (q i))))) →
      ∀ i, q i = u' (l (e i)) := by
  intro G V F M uD A₁ bA T γ b r t ht hbt bM hM l el u' hu n e q hq i
  let x := bA.hom.app (op ⊤) (ULift.up (l (e i)))
  let z := r.hom.app (op ⊤) (ULift.up (a.hom.val.app (op ⊤) (q i)))
  have hz := regularSpecialization_directValue U γ x
    (s (e i)) z (el (e i)) (hq i)
  exact (hu (l (e i)) (q i) (regularSpecialization_frameValue a γ b r t bM ht hM hbt x (q i) hz)).symm

set_option backward.isDefEq.respectTransparency false in
/-- In prescribed top-section coordinates the realized differential
agrees with the action of the original differential. -/
theorem regularSpecialization_markedRows
    {U : Scheme.{0}}
    {A B : DifferentialStackModules (schemeStack U)}
    {Y Y₀ : Type 1} (d : Y → Y₀)
    (s : Y → A.val.obj (op (TopChart U))) (s₀ : Y₀ → B.val.obj (op (TopChart U))) :
    let G := Sheaf.moduleDirectImage.{1} (etaleZariskiRingedToposMorphism U)
    let V := op (AsSmall.up.obj (⊤ : U.Opens))
    ∀
      (A₁ B₁ : U.Modules)
      (α : Γ(A₁, ⊤) → (G.obj A).val.obj V) (β : Γ(B₁, ⊤) → (G.obj B).val.obj V)
      (δ : A ⟶ B)
      (_ : ∀ x, s₀ (d x) =
        δ.val.app (op (TopChart U)) (s x))
      (l : Y → Γ(A₁, ⊤)) (j : Y₀ → Γ(B₁, ⊤))
      (_ : ∀ x, cast (etaleZariskiDirectImage_obj_eq_top U A ⊤)
          (α (l x)) =
          s x)
      (_ : ∀ x, cast (etaleZariskiDirectImage_obj_eq_top U B ⊤)
          (β (j x)) =
          s₀ x)
      (δ' : Γ(A₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(B₁, ⊤)),
      (∀ x y, (G.map δ).val.app V (α x) = β y → δ' x = y) →
      ∀ x, δ' (l x) = j (d x) := by
  intro G V A₁ B₁ α β δ hδ₀ l j el ej δ' hδ x
  let y := d x
  exact hδ (l x) (j y) (regularSpecialization_modelAction U δ
    (α (l x)) (β (j y)) _ _ (el x) (ej y) (hδ₀ x))

set_option backward.isDefEq.respectTransparency false in
/-- The chart comparison on sections carries the marked frame to the
specified conormal values and realizes the original differential. -/
theorem regularSpecialization_markedSquare
    {U : Scheme.{0}} [IsAffine U]
    {A B : DifferentialStackModules (schemeStack U)}
    {Y Y₀ : Type 1} (d : Y → Y₀)
    (s : Y → A.val.obj (op (TopChart U))) (s₀ : Y₀ → B.val.obj (op (TopChart U)))
    {M₁ J N₁ : U.Modules} (a : M₁ ≅ J) (f : M₁ ⟶ N₁)
    (hm : M₁.IsQuasicoherent) (hn : N₁.IsQuasicoherent) :
    let G := Sheaf.moduleDirectImage.{1} (etaleZariskiRingedToposMorphism U)
    let V := op (AsSmall.up.obj (⊤ : U.Opens))
    let F := normalChartEtaleModule U
    let M := F.obj M₁
    let N := F.obj N₁
    let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying (etaleZariskiRingedToposMorphism U))
    ∀
      (_ : A.IsQuasicoherent) (_ : B.IsQuasicoherent)
      (A₁ B₁ : U.Modules)
    (bA : uliftModulePresheaf.{1} U.ringCatSheaf.obj A₁.val ≅ schemeEtaleZariskiModulePresheaf U A)
    (bB : uliftModulePresheaf.{1} U.ringCatSheaf.obj B₁.val ≅ schemeEtaleZariskiModulePresheaf U B)
      (δ : A ⟶ B)
      (_ : ∀ x, s₀ (d x) =
        δ.val.app (op (TopChart U)) (s x))
      (l : Y → Γ(A₁, ⊤)) (j : Y₀ → Γ(B₁, ⊤))
      (_ : ∀ x, cast (etaleZariskiDirectImage_obj_eq_top U A ⊤)
          (bA.hom.app (op ⊤) (ULift.up (l x))) =
          s x)
      (_ : ∀ x, cast (etaleZariskiDirectImage_obj_eq_top U B ⊤)
          (bB.hom.app (op ⊤) (ULift.up (j x))) =
          s₀ x)
      {T : DifferentialStackModules (schemeStack U)} (γ : A ⟶ T) (b : T ≅ M)
      (r : uliftModulePresheaf.{1} U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf U T)
      (t : uliftModulePresheaf.{1} U.ringCatSheaf.obj J.val ≅ schemeEtaleZariskiModulePresheaf U M)
      (_ : isChartEtaleModuleComparison U J M t (F.map a.inv))
      (_ : ∀ z : Γ(J, ⊤), (G.map b.hom).val.app V (r.hom.app (op ⊤) (ULift.up z)) =
        t.hom.app (op ⊤) (ULift.up z))
      (v : B ⟶ N) (w : (γ ≫ b.hom) ≫ F.map f = δ ≫ v)
    (_ : IsIso (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) (γ ≫ b.hom) v w) 0))
    (_ : Epi (homologyMap (doubleMap (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
      (by decide) (γ ≫ b.hom) v w) (-1)))
      {n : ℕ} (e : Fin n → Y) (q : Fin n → Γ(M₁, ⊤)),
      (∀ i, γ.val.app (op (TopChart U))
        (s (e i)) =
        (uD.hom.app T).hom.app V (r.hom.app (op ⊤) (ULift.up (a.hom.val.app (op ⊤) (q i))))) →
    let d' := (f.val.app (op ⊤)).hom
    ∃ (δ' : Γ(A₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(B₁, ⊤))
      (u' : Γ(A₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(M₁, ⊤)) (v' : Γ(B₁, ⊤) →ₗ[Γ(U, ⊤)] Γ(N₁, ⊤)),
      (∀ x, δ' (l x) = j (d x)) ∧
      (∀ i, q i = u' (l (e i))) ∧
      (∀ x, v' (δ' x) = d' (u' x)) ∧
      (∀ y, d' y = 0 → ∃ x, δ' x = 0 ∧ u' x = y) ∧
      (∀ z, v' z ∈ LinearMap.range d' → z ∈ LinearMap.range δ') ∧
      (∀ y, ∃ z, v' z - y ∈ LinearMap.range d') := by
  intro G V F M N uD ha hb A₁ B₁ bA bB δ hδ₀ l j el ej T γ b r t ht hbt v w h₀ h₁ n e q hq d'
  obtain ⟨bM, hM⟩ := exists_chartEtaleModel U M₁ hm M (Iso.refl _)
  obtain ⟨δ', u', v', hδ, hu, h⟩ := regularSpecialization_nativeSections ha hb A₁ B₁ M₁ N₁ hm hn f
    w h₀ h₁ bA bB bM hM
  exact ⟨δ', u', v',
    regularSpecialization_markedRows d s s₀ A₁ B₁
      (fun x => bA.hom.app (op ⊤) (ULift.up x)) (fun y => bB.hom.app (op ⊤) (ULift.up y))
      δ hδ₀ l j el ej δ' hδ,
    regularSpecialization_markedColumn s a A₁ bA γ b r t ht hbt bM hM l el u' hu e q hq, h⟩

end HodgeAtoms.Stack
