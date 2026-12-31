module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.plane_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.frame_agreement
public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SemiCartesianMonoidalCategory AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

attribute [local instance] pointVarietyAction
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "P" => puncturedPlane

open Scheme.Modules TopologicalSpace
attribute [local instance high] SubMulAction.mulAction


/-- A frame with diagonal transitions descends to the direct sum of
line bundles with reciprocal frame factors. -/
theorem seidelDescendEigenlines {k : ℤ} (E₀ : SeidelVariety k pointVariety)
    (c : P₁ ⟶ E₀.variety.over)
    (hc : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E₀.points (seidelMk k v pointVarietyPoint))
    (π : P ⟶ P₁)
    (hπ : ∀ u : ComplexPoint P, u ≫ π = vectorToComplexPoint (n := 1)
      (puncturedPlaneVector u).val (puncturedPlaneVector u).property)
    {C D : Scheme.{0}} (b : (P₁).left ⟶ C) (p : S ⟶ D)
    (M : C.Modules) (N : D.Modules) [(pullback b |>.obj M).IsQuasicoherent]
    (e : (pullback (π.left ≫ b)).obj M ≅ (pullback ((P).hom ≫ p)).obj N)
    (U : (S).Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (P).left
      ((pullback (P).hom).obj U)]
    {J : Type} [Fintype J] (L : J → (P₁).left.Modules)
    [(Limits.biproduct L).IsQuasicoherent]
    (i : J → (U ⟶ (pullback p).obj N)) (r : J → ((pullback p).obj N ⟶ U))
    (hi : ∀ a, i a ≫ r a = 𝟙 _) (ho : ∀ a b, a ≠ b → i a ≫ r b = 0)
    (hr : ∑ a, r a ≫ i a = 𝟙 _)
    (l : ∀ a, (pullback π.left).obj (L a) ≅ (pullback (P).hom).obj U)
    (h : ∀ (u v : ComplexPoint P) (s : ℂˣ) (_ : puncturedPlaneVector v = s • puncturedPlaneVector u)
      (x : S ⟶ (P₁).left) (hu : u.left ≫ π.left = x) (hv : v.left ≫ π.left = x)
      (xu : u.left ≫ π.left ≫ b = x ≫ b) (xv : v.left ≫ π.left ≫ b = x ≫ b)
      (pu : u.left ≫ (P).hom ≫ p = p) (pv : v.left ≫ (P).hom ≫ p = p),
      ∃ (d : (pullback p).obj N ⟶ (pullback p).obj N) (σ τ : J → Γ(S, ⊤)),
        (pointedFrameValue e u.left xu pu).hom = (pointedFrameValue e v.left xv pv).hom ≫ d ∧
        (∀ a, σ a * τ a = 1) ∧ (∀ a, i a ≫ d = globalSectionsSmul U (σ a) ≫ i a) ∧
        ∀ a, (pointedFrameValue (l a) v.left hv v.w).hom =
          (pointedFrameValue (l a) u.left hu u.w).hom ≫ globalSectionsSmul _ (τ a)) :
    Nonempty ((pullback b).obj M ≅ Limits.biproduct L) := by
  classical
  let R := pullback (P).hom
  let Q := pullback π.left
  obtain ⟨ha,hb,ht⟩ := seidelMapBasis R (A := fun _ => U) i r hi ho hr
  obtain ⟨hm,hn,hq⟩ := seidelMapBasis Q (Limits.biproduct.ι L) (Limits.biproduct.π L)
    (fun j => by simp) (fun j k hj => by simp [hj]) Limits.biproduct.total
  obtain ⟨g,hg⟩ := seidelMatrixIso (A := fun a => Q.obj (L a)) (B := fun _ => R.obj U)
    _ _ hm hn hq _ _ ha hb ht l
  let F := g ≪≫ (pullbackComp (P).hom p).app N ≪≫ e.symm ≪≫ ((pullbackComp π.left b).app M).symm
  refine seidelDescendWeightComparison E₀ c hc π hπ _ _ F.symm (R.obj U)
    (fun a => R.map (i a) ≫ g.inv) (fun a => g.hom ≫ R.map (r a)) ?_ ?_
  · simp only [Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (R.map (r _)), ← Preadditive.sum_comp, ht, Category.id_comp,
      Iso.hom_inv_id]
  intro u v s hs x hu hv
  have xu : u.left ≫ π.left ≫ b = x ≫ b := by rw [← Category.assoc, hu]
  have xv : v.left ≫ π.left ≫ b = x ≫ b := by rw [← Category.assoc, hv]
  have pu : u.left ≫ (P).hom ≫ p = p := by rw [← Category.assoc, u.w]; exact Category.id_comp _
  have pv : v.left ≫ (P).hom ≫ p = p := by rw [← Category.assoc, v.w]; exact Category.id_comp _
  obtain ⟨d,σ,τ,he,hsτ,hd,hl⟩ := h u v s hs x hu hv xu xv pu pv
  have hh := seidelFrameAgreement e g l (Limits.biproduct.ι L) (Limits.biproduct.π L)
    Limits.biproduct.total i hg u.left v.left hu hv u.w v.w xu xv pu pv d he σ τ hsτ hd hl
  rw [pointedFrameValue_symm, pointedFrameValue_symm, Iso.ext hh]

end HodgeAtoms
