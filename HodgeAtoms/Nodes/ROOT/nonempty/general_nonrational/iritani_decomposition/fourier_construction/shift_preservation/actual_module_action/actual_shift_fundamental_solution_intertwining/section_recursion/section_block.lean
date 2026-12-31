module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.marked_projector
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.block_tests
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

/-- A horizontal pair and triangular vertical projections give simultaneous
tests on the two normal blocks and the fixed cotangent block. -/
theorem seidelSectionBlockTests [ModObj (T₀).X Y.over]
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
    let M := (pullback s.left).obj (Y.scheme.relativeDifferentials ℂ)
    let Z := fun m => (pullback (s ≫ j m).left).obj Ω
    let R : ∀ m, Z m ⟶ M := fun m =>
      letI : (j m).left.IsOver S := ⟨(j m).w⟩
      pointedCotangentMap s.left (s ≫ j m).left (j m).left rfl
    ∀ (A K B : F.scheme.Modules) (r : M ⟶ K) (q : M ⟶ B),
      (∀ t : 𝟙_ (Over S) ⟶ (T₀).X,
        let a := (toUnit Y.over ≫ t) • (𝟙 Y.over)
        ∃ ha : s.left ≫ a.left = s.left, letI : a.left.IsOver S := ⟨a.w⟩
        let d := pointedCotangentMap _ _ a.left ha
        d ≫ r = r ≫ globalSectionsSmul K
          (F.structureMap.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
            ((ClosedPointAction.pointsEquiv t).val ^ k))) ∧ d ≫ q = q) →
      ∀ (a : ∀ m, A ⟶ Z m) (l : ∀ m, K ⟶ Z m) (b : B ⟶ Z 0),
        (∀ m, a m ≫ R m = 0) → (∀ m, l m ≫ R m ≫ r = 𝟙 K) →
        (∀ m, l m ≫ R m ≫ q = 0) → b ≫ R 0 ≫ q = 𝟙 B → k * k = 1 →
    ∀ (x : ComplexPoint F.over) (c : P₁ ⟶ E.variety.over)
      (_ : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v (x ≫ s))) (h : ∀ m, x.left ≫ (s ≫ j m).left = (z m).left ≫ c.left),
    let T := pullback x.left
    let H := (pullback c.left).obj Ω ⟶ 𝟙_ (P₁).left.Modules
    let d := fun m (y : H) =>
      (pullbackComp x.left (s ≫ j m).left).hom.app Ω ≫ (pullbackCongr (h m)).hom.app Ω ≫
        (pullbackComp (z m).left c.left).inv.app Ω ≫ (pullback (z m).left).map y ≫
        (pullbackObjUnitIso (z m).left).hom
    (∀ f : Fin 2 → (T.obj A ⟶ U), ∃ y, ∀ m, T.map (a m) ≫ d m y = f m) →
    ∀ (f : Fin 2 → (T.obj A ⟶ U)) (g : Fin 2 → (T.obj K ⟶ U)) (w : T.obj B ⟶ U),
    ∃ y, (∀ m, T.map (a m) ≫ d m y = f m) ∧
      (∀ m, T.map (l m) ≫ d m y = g m) ∧ T.map b ≫ d 0 y = w := by
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  let : E.variety.scheme.Over S := ⟨E.variety.structureMap⟩
  intro Ω M Z R A K B r q hr a l b ha hl hl' hb hk x c hc h T H d hor
  refine seidelBlockInterpolation T d ?_ a l b (fun m => R m ≫ r) (fun m => R m ≫ q)
    (fun m => by rw [← Category.assoc, ha, Limits.zero_comp])
    (fun m => by rw [← Category.assoc, ha, Limits.zero_comp]) hl hl' hb hor ?_ ?_
  · intro m y w
    unfold d
    rw [(pullback (z m).left).map_add, Preadditive.add_comp, Preadditive.comp_add,
      Preadditive.comp_add, Preadditive.comp_add]
  · intro n φ
    obtain ⟨y, hy⟩ := seidelMarkedProjector hact F s hWt V hV E E₀ j z hj K r 1
      (Or.inr rfl) (fun t => by
        obtain ⟨e, he, _⟩ := hr t
        exact ⟨e, by simpa only [mul_one] using he⟩) x c hc n φ hk
    refine ⟨y, fun m => ?_⟩
    simpa only [one_ne_zero, false_or] using hy m (h m)
  · intro φ
    obtain ⟨y, hy⟩ := seidelMarkedProjector hact F s hWt V hV E E₀ j z hj B q 0
      (Or.inl rfl) (fun t => by
        obtain ⟨e, _, he⟩ := hr t
        exact ⟨e, by simpa only [mul_zero, zpow_zero, map_one, globalSectionsSmul_one,
          Category.comp_id] using he⟩) x c hc 0 φ hk
    refine ⟨y, fun m => ?_⟩
    simpa only [true_or, ↓reduceIte] using hy m (h m)

end HodgeAtoms
