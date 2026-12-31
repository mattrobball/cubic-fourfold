module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.ordinary_vertical_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fixed_eigenbasis
public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SemiCartesianMonoidalCategory AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

attribute [local instance] pointVarietyAction
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "P" => puncturedPlane

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [MulAction ℂˣ (ComplexPoint Y.over)]
open Scheme.Modules Stacks.AlgebraicGeometry.Scheme.Hom


set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "U" => 𝟙_ (S).Modules
attribute [local instance high] SubMulAction.mulAction
open TauCeti.AlgebraicGeometry
open scoped MonObj
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Evaluate a projected functional after transporting to the common
point of a fibre inclusion and a marked section. -/
theorem seidelEvaluationRestriction {A B C F : Scheme.{0}} [A.Over S] [B.Over S]
    (s : F ⟶ A) (j : A ⟶ B) [j.IsOver S] (i : F ⟶ B) (hi : s ≫ j = i)
    (x : S ⟶ F) (z : S ⟶ C) (c : C ⟶ B) (h : x ≫ i = z ≫ c)
    (hp : (x ≫ s) ≫ j = z ≫ c)
    {K : F.Modules} (r : (pullback s).obj (A.relativeDifferentials ℂ) ⟶ K)
    (φ : (pullback x).obj K ⟶ U) :
    let Ω := B.relativeDifferentials ℂ
    let e := (pullbackComp x s).app (A.relativeDifferentials ℂ)
    (pullbackComp x i).hom.app Ω ≫ (pullbackCongr h).hom.app Ω ≫
        pointedCotangentMap _ _ j hp ≫ e.inv ≫ (pullback x).map r ≫ φ =
      (pullback x).map (pointedCotangentMap s i j hi ≫ r) ≫ φ := by
  intro Ω e
  have H := pointedCotangentMap_restrict s i j hi x _ _ rfl h hp
  rw [← Category.assoc, ← Category.assoc, Category.assoc _ _ (pointedCotangentMap _ _ j hp),
    ← H, Functor.map_comp]
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
    Category.assoc, e, Iso.app_inv, Iso.hom_inv_id_app_assoc]

/-- Restriction of an equivariant projection turns every linear functional
on its summand into an eigenfunctional on the ambient cotangent fibre. -/
theorem seidelPointEigenfunctional {A F : Scheme.{0}} [A.Over S]
    (s : F ⟶ A) (a : A ⟶ A) [a.IsOver S] (ha : s ≫ a = s)
    (x : S ⟶ F) (hx : (x ≫ s) ≫ a = x ≫ s)
    {K : F.Modules} (r : (pullback s).obj (A.relativeDifferentials ℂ) ⟶ K)
    (φ : (pullback x).obj K ⟶ U) (w : Γ(S, ⊤)) (v : Γ(F, ⊤)) (hv : x.appTop v = w)
    (hr : pointedCotangentMap s s a ha ≫ r = r ≫ globalSectionsSmul _ v) :
    let ψ := (pullbackComp x s).inv.app (A.relativeDifferentials ℂ) ≫ (pullback x).map r ≫ φ
    pointedCotangentMap _ _ a hx ≫ ψ = ψ ≫ globalSectionsSmul U w := by
  intro ψ
  have H := pointedCotangentMap_restrict s s a ha x _ _ rfl rfl hx
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
    Category.id_comp] at H
  unfold ψ
  rw [← cancel_epi ((pullbackComp x s).hom.app (A.relativeDifferentials ℂ)),
    ← Category.assoc, ← H]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc, ← Functor.map_comp, hr, Functor.map_comp, pullback_map_globalSectionsSmul,
    hv, Category.assoc, globalSectionsSmul_naturality]

/-- A projection of fixed weight gives simultaneous marked tests after
restriction to the fibre, with one chosen mark in degree one. -/
theorem seidelMarkedProjector [ModObj (T₀).X Y.over]
    (hact : ∀ (s : ℂˣ) (z : ComplexPoint Y.over),
      Point.map ((toUnit Y.over ≫ ClosedPointAction.pointsEquiv.symm s) • (𝟙 Y.over)) z = s • z)
    (F : SmoothProjectiveComplexVariety) (s : F.over ⟶ Y.over) [IsClosedImmersion s.left]
    {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F s Wt V)
    (E : SeidelVariety k Y) (E₀ : SeidelVariety k pointVariety)
    (j : Fin 2 → (Y.over ⟶ E.variety.over)) (z : Fin 2 → ComplexPoint P₁)
    (hj : ∀ m, ∃ v : SeidelVector, v.val = Pi.single m 1 ∧
      vectorToComplexPoint (n := 1) v.val v.property = z m ∧
      ∀ a : ComplexPoint Y.over, Point.map (j m) a = E.points (seidelMk k v a)) :
    letI : Y.scheme.Over S := ⟨Y.structureMap⟩
    letI : E.variety.scheme.Over S := ⟨E.variety.structureMap⟩
    let Ω := E.variety.scheme.relativeDifferentials ℂ
    ∀ (K : F.scheme.Modules) (r : (pullback s.left).obj (Y.scheme.relativeDifferentials ℂ) ⟶ K)
      (d : ℤ), d = 0 ∨ d = 1 →
      (∀ t : 𝟙_ (Over S) ⟶ (T₀).X,
        let a := (toUnit Y.over ≫ t) • (𝟙 Y.over)
        ∃ ha : s.left ≫ a.left = s.left, letI : a.left.IsOver S := ⟨a.w⟩
        pointedCotangentMap _ _ a.left ha ≫ r = r ≫ globalSectionsSmul K
          (F.structureMap.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
            ((ClosedPointAction.pointsEquiv t).val ^ (k * d))))) →
    ∀ (x : ComplexPoint F.over) (c : P₁ ⟶ E.variety.over)
      (_ : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v (x ≫ s))) (n : Fin 2) (φ : (pullback x.left).obj K ⟶ U),
      k * k = 1 →
    ∃ y : (pullback c.left).obj Ω ⟶ 𝟙_ (P₁).left.Modules,
      ∀ m, letI : (j m).left.IsOver S := ⟨(j m).w⟩
      ∀ h : x.left ≫ (s ≫ j m).left = (z m).left ≫ c.left,
      (pullbackComp x.left (s ≫ j m).left).hom.app Ω ≫ (pullbackCongr h).hom.app Ω ≫
        (pullbackComp (z m).left c.left).inv.app Ω ≫ (pullback (z m).left).map y ≫
        (pullbackObjUnitIso (z m).left).hom =
      (pullback x.left).map (pointedCotangentMap s.left (s ≫ j m).left (j m).left rfl ≫ r) ≫
        (if d = 0 ∨ m = n then φ else 0) := by
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  let : E.variety.scheme.Over S := ⟨E.variety.structureMap⟩
  intro Ω K r d hd hr x c hc n φ hk
  obtain ⟨J, inst, _, emb, q, _, _, _, _, hq, _⟩ := seidelFixedEigenbasis Y F s hWt V hV x
  let ψ := (pullbackComp x.left s.left).inv.app (Y.scheme.relativeDifferentials ℂ) ≫
    (pullback x.left).map r ≫ φ
  refine (seidelOrdinaryVerticalValues E E₀ (x ≫ s) c hc emb q hq ψ d hd ?_ n).elim ?_
  · intro b
    let t := ClosedPointAction.pointsEquiv.symm (b ^ k)
    let a := (toUnit Y.over ≫ t) • (𝟙 Y.over)
    let : a.left.IsOver S := ⟨a.w⟩
    obtain ⟨ha, he⟩ := hr t
    have hp : (x.left ≫ s.left) ≫ a.left = x.left ≫ s.left := by rw [Category.assoc, ha]
    refine ⟨a, hact _, hp, ?_⟩
    refine seidelPointEigenfunctional s.left a.left ha x.left hp r φ _ _ ?_ he
    have heq : (ClosedPointAction.pointsEquiv t).val ^ (k * d) = b.val ^ d := by
      rw [show ClosedPointAction.pointsEquiv t = b ^ k from MulEquiv.apply_symm_apply _ _,
        Units.val_zpow_eq_zpow_val, ← zpow_mul, ← mul_assoc, hk, one_mul]
    rw [heq]
    change (F.over.hom.appTop ≫ x.left.appTop) _ = _
    rw [← Scheme.Hom.comp_appTop, x.w]
    rfl
  · intro y hy
    refine ⟨y, ?_⟩
    intro m
    let : (j m).left.IsOver S := ⟨(j m).w⟩
    intro h
    obtain ⟨v, hv, hz, hjm⟩ := hj m
    have hp : (x.left ≫ s.left) ≫ (j m).left = (z m).left ≫ c.left :=
      (Category.assoc _ _ _).trans h
    rw [hy m v hv (z m) hz (j m) hjm hp, Iso.inv_hom_id_app_assoc]
    have H := seidelEvaluationRestriction s.left (j m).left (s ≫ j m).left rfl x.left
      (z m).left c.left h hp r (if d = 0 ∨ m = n then φ else 0)
    by_cases hm : d = 0 ∨ m = n
    · simp only [ite_eq_left hm] at H ⊢
      exact H
    · simp only [ite_eq_right hm, Limits.comp_zero] at H ⊢

end HodgeAtoms
