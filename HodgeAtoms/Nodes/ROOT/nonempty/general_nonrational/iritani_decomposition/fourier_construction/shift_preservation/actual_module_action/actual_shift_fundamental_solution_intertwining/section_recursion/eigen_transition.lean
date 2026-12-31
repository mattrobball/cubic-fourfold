module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fixed_eigenbasis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_cotangent_transition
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


open scoped MonObj
open TauCeti.AlgebraicGeometry
set_option quotPrecheck false
local notation "U" => _root_.SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
attribute [local instance high] SubMulAction.mulAction

/-- In the cotangent eigenbasis, the transition for rescaling a lift
by s has diagonal entries given by the powers s^(k*w). -/
theorem seidelEigenTransition [ModObj (T₀).X Y.over]
    (hact : ∀ (s : ℂˣ) (z : ComplexPoint Y.over),
      Point.map ((toUnit Y.over ≫ ClosedPointAction.pointsEquiv.symm s) • (𝟙 Y.over)) z = s • z)
    (F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V) (p : ComplexPoint F.over)
    (E : SeidelVariety k Y) (E₀ : SeidelVariety k pointVariety)
    (f : E.variety.over ⟶ E₀.variety.over)
    (hf : ∀ v y, Point.map f (E.points (seidelMk k v y)) =
        E₀.points (seidelMk k v pointVarietyPoint))
    (c : P₁ ⟶ E.variety.over)
    (hc : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v (p ≫ i))) :
    let B := (pullback (p ≫ i).left).obj (relativeDifferentials Y.structureMap)
    ∃ (J : Type) (_ : Fintype J) (w : J → ℤ) (m : J → (U ⟶ B)) (r : J → (B ⟶ U))
      (π : P ⟶ P₁)
      (e : (pullback (π.left ≫ c.left)).obj (relativeDifferentials f.left) ≅
        (pullback ((P).hom ≫ (p ≫ i).left)).obj (relativeDifferentials Y.structureMap)),
      (∀ a, w a = 0 ∨ w a ∈ Wt) ∧
      (∀ j : Wt, Fintype.card {a // w a = j.val} = (V j).rank (genericPoint F.scheme)) ∧
      (∀ a, m a ≫ r a = 𝟙 _) ∧ (∀ a b, a ≠ b → m a ≫ r b = 0) ∧
      (∑ a, r a ≫ m a = 𝟙 _) ∧
      (∀ u : ComplexPoint P, u ≫ π = vectorToComplexPoint (n := 1)
        (puncturedPlaneVector u).val (puncturedPlaneVector u).property) ∧
      ∀ (u v : ComplexPoint P) (s : ℂˣ) (_ : puncturedPlaneVector v = s • puncturedPlaneVector u)
        (b : S ⟶ E.variety.scheme) (hu : u.left ≫ π.left ≫ c.left = b)
        (hv : v.left ≫ π.left ≫ c.left = b)
        (hp : u.left ≫ (P).hom ≫ (p ≫ i).left = (p ≫ i).left)
        (hp' : v.left ≫ (P).hom ≫ (p ≫ i).left = (p ≫ i).left),
        ∃ d : B ⟶ B, (pointedFrameValue e u.left hu hp).hom =
            (pointedFrameValue e v.left hv hp').hom ≫ d ∧
          ∀ a, m a ≫ d = globalSectionsSmul U ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
            (s.val ^ (k * w a))) ≫ m a := by
  intro B
  obtain ⟨J,inst,w,m,r,hw,hn,hm,ho,hr,ha⟩ := seidelFixedEigenbasis Y F i hWt V hV p
  obtain ⟨π,e,hπ,he⟩ := seidelCotangentTransition E E₀ f hf (p ≫ i) c hc
  refine ⟨J,inst,w,m,r,π,e,hw,hn,hm,ho,hr,hπ,?_⟩
  intro u v s hs b hu hv hp hp'
  let t := ClosedPointAction.pointsEquiv.symm (s ^ k)
  obtain ⟨ht,hd⟩ := ha t
  refine ⟨_,he u v s hs _ (hact (s ^ k)) ht b hu hv hp hp',?_⟩
  intro a
  have h : ClosedPointAction.pointsEquiv t = s ^ k := MulEquiv.apply_symm_apply _ _
  rw [zpow_mul, ← Units.val_zpow_eq_zpow_val]
  have H := hd a
  rw [h] at H
  exact H
end HodgeAtoms
