module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Mathlib.Analysis.NormedSpace.WedgeCovectors

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_section
import all TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
@[expose] public section
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower
open CategoryTheory TopologicalSpace Opposite Bundle
namespace HodgeAtoms
/-- Evaluate a holomorphic exterior cotangent section as an alternating form. -/
noncomputable def holomorphicFormValue (n p : ℕ) (Y : Type)
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    (V : Opens Y) (s : (holomorphicFormSheaf n p Y).val.obj (op V))
    (y : V) : (Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ := by
  let Z := (holomorphicExteriorCotangentBundle n p
    (E := Fin n → ℂ) (by simp) Y).1
  letI : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω :=
    ⟨(holomorphicExteriorCotangentBundle n p (E := Fin n → ℂ) (by simp) Y).2.1⟩
  exact exteriorCotangentToAlternating (E := Fin n → ℂ) p
    (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
      (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s y)

/-- The map evaluating a holomorphic exterior cotangent section as an alternating form
at each point is injective. -/
theorem holomorphicFormValueInjective
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] (V : Opens Y) :

  Function.Injective (holomorphicFormValue n p Y V) := by
  let Z := (holomorphicExteriorCotangentBundle n p
    (E := Fin n → ℂ) (by simp) Y).1
  let : Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω :=
    ⟨(holomorphicExteriorCotangentBundle n p (E := Fin n → ℂ) (by simp) Y).2.1⟩
  intro a b h
  exact TauCeti.holomorphicSectionSheaf.ext (I := 𝓘(ℂ, Fin n → ℂ))
    (F := ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) (V := Z.Fiber)
    (fun y => (exteriorCotangentToAlternating (E := Fin n → ℂ) p).injective (congrFun h y))

variable (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
  [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
theorem holomorphicFormValue_add (V : Opens Y)
    (s t : (holomorphicFormSheaf n p Y).val.obj (op V)) (y : V) :
    holomorphicFormValue n p Y V (s + t) y =
      holomorphicFormValue n p Y V s y + holomorphicFormValue n p Y V t y := by
  let E := Fin n → ℂ
  let J : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
  let W := ⋀[ℂ]^p (E →L[ℂ] ℂ)
  let B := holomorphicExteriorCotangentBundle n p (E := E) (by simp [E]) Y
  let Z := B.1
  let : Z.IsContMDiff J ω := ⟨B.2.1⟩
  let pairing := exteriorCotangentToAlternating (𝕜 := ℂ) (E := E) p
  let value (s : (holomorphicFormSheaf n p Y).val.obj (op V)) :=
    TauCeti.holomorphicSectionSheaf.toFun J W Z.Fiber s y
  change pairing (value (s + t)) = pairing (value s) + pairing (value t)
  have h : value (s + t) = value s + value t :=
    TauCeti.holomorphicSectionSheaf.add_apply s t y
  exact (congrArg pairing h).trans (map_add pairing _ _)

theorem holomorphicFormValue_zero (V : Opens Y) (y : V) :
    holomorphicFormValue n p Y V 0 y = 0 := by
  let E := Fin n → ℂ
  let J : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
  let W := ⋀[ℂ]^p (E →L[ℂ] ℂ)
  let B := holomorphicExteriorCotangentBundle n p (E := E) (by simp [E]) Y
  let Z := B.1
  let : Z.IsContMDiff J ω := ⟨B.2.1⟩
  let pairing := exteriorCotangentToAlternating (𝕜 := ℂ) (E := E) p
  let value (s : (holomorphicFormSheaf n p Y).val.obj (op V)) :=
    TauCeti.holomorphicSectionSheaf.toFun J W Z.Fiber s y
  change pairing (value 0) = 0
  have h : value 0 = 0 := TauCeti.holomorphicSectionSheaf.zero_apply y
  exact (congrArg pairing h).trans (map_zero pairing)

theorem holomorphicFormValue_smul (V : Opens Y) :
    let J : ModelWithCorners ℂ (Fin n → ℂ) (Fin n → ℂ) := 𝓘(ℂ, Fin n → ℂ)
    let R := ((sheafCompose (Opens.grothendieckTopology Y)
      (forget₂ CommRingCat RingCat)).obj (TauCeti.holomorphicStructureSheaf J Y)).obj.obj (op V)
    ∀ (f : R) (s : (holomorphicFormSheaf n p Y).val.obj (op V)) (y : V),
      holomorphicFormValue n p Y V (f • s) y =
        TauCeti.holomorphicStructureSheaf.toFun J Y (op V) f y • holomorphicFormValue n p Y V s y := by
  intro _ R f s y
  let E := Fin n → ℂ
  let J : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
  let W := ⋀[ℂ]^p (E →L[ℂ] ℂ)
  let B := holomorphicExteriorCotangentBundle n p (E := E) (by simp [E]) Y
  let Z := B.1
  let : Z.IsContMDiff J ω := ⟨B.2.1⟩
  let pairing := exteriorCotangentToAlternating (𝕜 := ℂ) (E := E) p
  let value (s : (holomorphicFormSheaf n p Y).val.obj (op V)) :=
    TauCeti.holomorphicSectionSheaf.toFun J W Z.Fiber s y
  let c := TauCeti.holomorphicStructureSheaf.toFun J Y (op V) f y
  change pairing (value (f • s)) = c • pairing (value s)
  have h : value (f • s) = c • value s :=
    TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ _
  exact (congrArg pairing h).trans (map_smul pairing _ _)

/-- The wedge section evaluates to the pointwise determinant wedge. -/
theorem holomorphicDeterminantWedgeSection_value (V : Opens Y)
    (α : Fin p → (holomorphicFormSheaf n 1 Y).val.obj (op V)) (y : V) :
    holomorphicFormValue n p Y V (holomorphicDeterminantWedgeSection n p Y V α) y =
      ContinuousAlternatingMap.wedgeCovectors ℂ (Fin n → ℂ)
        (fun k => (ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ (0 : Fin 1)).symm
          (holomorphicFormValue n 1 Y V (α k) y)) := by
  dsimp only [holomorphicFormValue, holomorphicDeterminantWedgeSection]
  refine Eq.trans (congrArg (exteriorCotangentToAlternating (E := Fin n → ℂ) p) ?_)
    (LinearEquiv.apply_symm_apply _ _)
  exact TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ _


/-- The determinant wedge is alternating and multilinear over holomorphic functions. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating"]
noncomputable def holomorphicDeterminantWedgeAlternating (V : Opens Y) :
      (PresheafOfModulesOfCommRing.obj (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj)
        (holomorphicFormSheaf n 1 Y).val (op V)).AlternatingMap
      (PresheafOfModulesOfCommRing.obj (R := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y).obj)
        (holomorphicFormSheaf n p Y).val (op V)) p :=
  let holomorphicWedgeSection := holomorphicDeterminantWedgeSection
  by
    have hwedge := holomorphicDeterminantWedgeSection_value n p Y V
    exact {
    toFun := holomorphicWedgeSection n p Y V
    map_update_add' := by
      intro inst α i a b
      have hinst : inst = instDecidableEqFin p := Subsingleton.elim _ _
      subst inst
      apply holomorphicFormValueInjective n p Y V
      funext y
      rw [hwedge]
      rw [holomorphicFormValue_add, hwedge, hwedge]
      have hup (a) (k) : holomorphicFormValue n 1 Y V ((Function.update α i a) k) y =
          Function.update (fun k => holomorphicFormValue n 1 Y V (α k) y) i
            (holomorphicFormValue n 1 Y V a y) k :=
        Function.apply_update (fun _ a => holomorphicFormValue n 1 Y V a y) α i a k
      simp_rw [hup]
      rw [holomorphicFormValue_add n 1 Y V a b y]
      let e := (ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ (0 : Fin 1)).symm
      have h (b : (Fin n → ℂ) [⋀^Fin 1]→L[ℂ] ℂ) :
          (fun k => e ((Function.update
            (fun k => holomorphicFormValue n 1 Y V (α k) y) i b) k)) =
          Function.update (fun k => e (holomorphicFormValue n 1 Y V (α k) y)) i (e b) := by
        funext k
        by_cases hk : k = i <;> simp [hk]
      have he : e (holomorphicFormValue n 1 Y V a y + holomorphicFormValue n 1 Y V b y) =
          e (holomorphicFormValue n 1 Y V a y) + e (holomorphicFormValue n 1 Y V b y) := by
        ext x
        rfl
      rw [h, h, h, he, ContinuousAlternatingMap.wedgeCovectors_update_add]
    map_update_smul' := by
      intro inst α i c a
      have hinst : inst = instDecidableEqFin p := Subsingleton.elim _ _
      subst inst
      apply holomorphicFormValueInjective n p Y V
      funext y
      let c' : V → ℂ := fun y => c y
      rw [hwedge]
      let w := holomorphicDeterminantWedgeSection n p Y V (Function.update α i a)
      change _ = holomorphicFormValue n p Y V (c • w) y
      refine Eq.trans ?_ (holomorphicFormValue_smul n p Y V c w y).symm
      change _ = c' y • holomorphicFormValue n p Y V
        (holomorphicDeterminantWedgeSection n p Y V (Function.update α i a)) y
      rw [hwedge]
      have hup (a) (k) : holomorphicFormValue n 1 Y V ((Function.update α i a) k) y =
          Function.update (fun k => holomorphicFormValue n 1 Y V (α k) y) i
            (holomorphicFormValue n 1 Y V a y) k :=
        Function.apply_update (fun _ a => holomorphicFormValue n 1 Y V a y) α i a k
      simp_rw [hup]
      let values := fun k => holomorphicFormValue n 1 Y V (α k) y
      let wedge (b : (Fin n → ℂ) [⋀^Fin 1]→L[ℂ] ℂ) :=
        ContinuousAlternatingMap.wedgeCovectors ℂ (Fin n → ℂ) (fun k =>
          (ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ (0 : Fin 1)).symm
            (Function.update values i b k))
      refine (congrArg wedge (holomorphicFormValue_smul n 1 Y V c a y)).trans ?_
      let e := (ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ (0 : Fin 1)).symm
      change ContinuousAlternatingMap.wedgeCovectors ℂ (Fin n → ℂ) (fun k =>
          e (Function.update values i
            (c' y • holomorphicFormValue n 1 Y V a y) k)) =
        c' y • ContinuousAlternatingMap.wedgeCovectors ℂ (Fin n → ℂ) (fun k =>
          e (Function.update values i (holomorphicFormValue n 1 Y V a y) k))
      have h (b : (Fin n → ℂ) [⋀^Fin 1]→L[ℂ] ℂ) :
          (fun k => e ((Function.update values i b) k)) =
          Function.update (fun k => e (values k)) i (e b) := by
        funext k
        by_cases hk : k = i <;> simp [hk]
      have he : e (c' y • holomorphicFormValue n 1 Y V a y) =
          c' y • e (holomorphicFormValue n 1 Y V a y) := by
        ext x
        rfl
      rw [h, h, he, ContinuousAlternatingMap.wedgeCovectors_update_smul]
    map_eq_zero_of_eq' := by
      intro α i j h hij
      apply holomorphicFormValueInjective n p Y V
      funext y
      rw [hwedge, holomorphicFormValue_zero]
      exact ContinuousAlternatingMap.wedgeCovectors_eq_zero_of_eq _ i j
        (congrArg (fun a => (ContinuousAlternatingMap.ofSubsingleton ℂ (Fin n → ℂ) ℂ
          (0 : Fin 1)).symm (holomorphicFormValue n 1 Y V a y)) h) hij }
end HodgeAtoms
