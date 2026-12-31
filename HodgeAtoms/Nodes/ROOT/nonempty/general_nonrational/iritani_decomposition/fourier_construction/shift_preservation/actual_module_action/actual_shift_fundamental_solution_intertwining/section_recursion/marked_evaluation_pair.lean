module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_eigen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.marked_endpoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_projector
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.horizontal_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.four_weight_assembly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_block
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

/-- Combining the two endpoint action squares yields a simultaneous,
equivariant test for the entire marked weight bundle. -/
theorem seidelMarkedEvaluationPair [ModObj (T₀).X Y.over]
    (hact : ∀ (s : ℂˣ) (z : ComplexPoint Y.over),
      Point.map ((toUnit Y.over ≫ ClosedPointAction.pointsEquiv.symm s) • (𝟙 Y.over)) z = s • z)
    (F : SmoothProjectiveComplexVariety) (s : F.over ⟶ Y.over) [IsClosedImmersion s.left]
    {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F s Wt V)
    (E : SeidelVariety k Y) (E₀ : SeidelVariety k pointVariety)
    (hk : k = -1 ∨ k = 1)
    (c₁ c₂ : ℤ) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) (h₃ : c₁ - k * c₂ ≠ 0)
    (h₄ : c₁ - 2 * k * c₂ ≠ 0) (h₅ : c₁ + k * c₂ ≠ 0)
    (j : Fin 2 → (Y.over ⟶ E.variety.over))
    (hj : ∀ m, ∃ v : SeidelVector, v.val = Pi.single m 1 ∧
      vectorToComplexPoint (n := 1) v.val v.property =
        (scalingActionEndpoint (B := S) m : ComplexPoint P₁) ∧
      ∀ y : ComplexPoint Y.over, Point.map (j m) y = E.points (seidelMk k v y))
    (π : E.variety.over ⟶ P₁)
    (hπ : ∀ z : ComplexPoint E.variety.over, Point.map π z = projectivizationToComplexPoint (n := 1)
      (seidelProjection k (ComplexPoint Y.over) (E.points.symm z)))
    (n : ℤ) (hn : n ≠ 0) (act : E.variety.over ⟶ E.variety.over)
    (hsq : letI : ModObj (T₀).X P₁ := projectiveLineChartAction (k := ℂ) (index := Fin 1)
      ∀ m, ∃ (t : 𝟙_ (Over S) ⟶ (T₀).X) (β : ℂˣ),
        (ClosedPointAction.pointsEquiv t).val = (2 : ℂ) ^ (n * (c₁ - (if m = 0 then 0 else k) * c₂)) ∧
        β.val = (2 : ℂ) ^ (n * c₂) ∧
        act.left ≫ π.left = π.left ≫
          ((toUnit P₁ ≫ ClosedPointAction.pointsEquiv.symm β) • (𝟙 P₁)).left ∧
        (j m).left ≫ act.left = ((toUnit Y.over ≫ t) • (𝟙 Y.over)).left ≫ (j m).left)
    (hsec : ∀ (x : ComplexPoint Y.over) (c : P₁ ⟶ E.variety.over),
      (∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v x)) → c.left ≫ π.left = 𝟙 _)
    (hsep : letI : (P₁).left.Over S := ⟨(P₁).hom⟩
      let z := fun j => (scalingActionEndpoint (B := S) j).left
      let M := (P₁).left.relativeDifferentials ℂ
      ∀ j, ∃ a : M ⟶ 𝟙_ (P₁).left.Modules, IsIso ((pullback (z j)).map a) ∧
        ∀ m, m ≠ j → (pullback (z m)).map a = 0) :
    letI : E.variety.scheme.Over S := ⟨E.variety.structureMap⟩
    letI : F.scheme.Over S := ⟨F.structureMap⟩
    letI : act.left.IsOver S := ⟨act.w⟩
    let Ω := E.variety.scheme.relativeDifferentials ℂ
    let R := F.scheme.relativeDifferentials ℂ
    let B := seidelSectionBundle V k c₁ c₂
    let K := (Limits.biproduct B).dual.obj
    let w := fun a : ℤ => F.structureMap.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
      ((2 : ℂ) ^ (-(n * a))))
    let τ := (MonoidalClosed.pre (Limits.biproduct.map (fun v => (ObjectProperty.homMk
      (globalSectionsSmul (B v).obj (w v.val)) : B v ⟶ B v))).hom).app (𝟙_ F.scheme.Modules)
    let i := fun m => (s ≫ j m).left
    ∃ (ca : ∀ m, i m ≫ act.left = i m) (L : ∀ m, (K ⊞ R) ⟶ (pullback (i m)).obj Ω),
      (∀ m, Limits.biprod.map τ (𝟙 R) ≫ L m ≫ pointedCotangentMap _ _ act.left (ca m) = L m) ∧
      ∀ (x : ComplexPoint F.over) (c : P₁ ⟶ E.variety.over),
        (∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
          E.points (seidelMk k v (x ≫ s))) →
        seidelEvaluationTests Ω i (K ⊞ R) L x.left c.left
          (fun m => (scalingActionEndpoint (B := S) m).left) := by
  let : E.variety.scheme.Over S := ⟨E.variety.structureMap⟩
  let : F.scheme.Over S := ⟨F.structureMap⟩
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  let : (P₁).left.Over S := ⟨(P₁).hom⟩
  let : act.left.IsOver S := ⟨act.w⟩
  let : s.left.IsOver S := ⟨s.w⟩
  let : π.left.IsOver S := ⟨π.w⟩
  intro Ω R B K w τ i
  let z := fun m => (scalingActionEndpoint (B := S) m : ComplexPoint P₁)
  let C := fun (x : S ⟶ F.scheme) (c : (P₁).left ⟶ E.variety.scheme) =>
    ∃ (x' : ComplexPoint F.over) (c' : P₁ ⟶ E.variety.over), x = x'.left ∧ c = c'.left ∧
      ∀ v : SeidelVector, Point.map c' (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v (x' ≫ s))
  obtain ⟨_, _, _, _, _, he⟩ := bigJFixed_conormal_eigen Y F s V hV
  have ca (m) : i m ≫ act.left = i m := by
    obtain ⟨t, _, _, _, _, h⟩ := hsq m
    obtain ⟨e, _⟩ := he t
    change (s.left ≫ (j m).left) ≫ act.left = s.left ≫ (j m).left
    rw [Category.assoc, h, ← Category.assoc, e, Category.id_comp]
  let Φ := fun m => pointedCotangentMap _ _ act.left (ca m)
  obtain ⟨N, hN, assemble⟩ := seidelFourWeightAssembly V k c₁ c₂ hk h₁ h₂ h₃ h₄ h₅ w Ω i R Φ
    (fun m => (z m).left) C
  obtain ⟨l, r, hlr, hlq, hproj⟩ := seidelFibreProjector Y F s hWt V hV k N hN
  choose v hv hz hf using hj
  choose t β ht hβ ha hfib using hsq
  choose ca' hi e q p hs using fun m =>
    seidelMarkedEndpoint k hk Y E F s hWt V hV c₁ c₂ h₁ h₂ h₃ m (v m) (hv m) (j m)
      (hf m) π hπ n hn act (t m) (β m) (ht m) (hβ m) (ha m) (hfib m) N l
      (fun u => by obtain ⟨c, h, _⟩ := hproj u; exact ⟨c, h⟩)
  let a := fun m => (e m).hom ≫ pointedCotangentMap _ _ π.left (hi m)
  refine ⟨ca, ?_⟩
  refine (assemble a q (p 0) (fun m => (hs m).1) (fun m => (hs m).2.2.1)
    (hs 0).2.2.2.2.1 ?_).elim ?_
  · rintro _ _ ⟨x, c, rfl, rfl, hc⟩ h
    let : c.left.IsOver S := ⟨c.w⟩
    refine seidelSectionBlockTests hact F s hWt V hV E E₀ j z (fun m => ⟨v m, hv m, hz m, hf m⟩) _ N R r (cotangentMap ℂ s.left)
      (fun u => by obtain ⟨c, _, h⟩ := hproj u; exact ⟨c, h⟩)
      a q (p 0) (fun m => (hs m).2.1) ?_ ?_ (hs 0).2.2.2.2.2
      (by rcases hk with rfl | rfl <;> norm_num) x c hc h ?_
    · intro m
      rw [← Category.assoc, (hs m).2.2.2.1, Category.assoc, hlr]
    · intro m
      rw [← Category.assoc, (hs m).2.2.2.1, Category.assoc, hlq]
    · exact seidelHorizontalTestValues π.left c.left (hsec _ _ hc) i _ hi e x.left
        (fun m => (z m).left) h (seidelHorizontalInterpolation (P₁).hom _
          (fun m => (z m).w) _ hsep)
  · rintro L ⟨hL, htest⟩
    exact ⟨L, hL, fun x c hc => htest _ _ ⟨x, c, rfl, rfl, hc⟩⟩

end HodgeAtoms
