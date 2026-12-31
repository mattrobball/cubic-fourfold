module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.SmallZariskiOpens

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Common germ representative for the native comparison: if `p₁ : C ⟶ V₁` and
`p₂ : C ⟶ V₂` are open immersions of integral schemes, dominant, and a ring isomorphism
`Φ : κ(V₁) ≃+* κ(V₂)` satisfies `p₂^* (Φ x) = p₁^* x` for every `x`, then for every
`x : κ(V₁)` there is a nonempty affine scheme `D` with an open immersion `q : D ⟶ C` and a
global function `s` on `D` whose germs in `κ(V₁)` and `κ(V₂)` along `q ≫ p₁` and
`q ≫ p₂` are `x` and `Φ x` respectively. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.child1.common_germ_repr"]
theorem coarsePairCommonGermRepr {C V₁ V₂ : Scheme.{u}} [AlgebraicGeometry.IsIntegral C] [AlgebraicGeometry.IsIntegral V₁]
    [AlgebraicGeometry.IsIntegral V₂] (p₁ : C ⟶ V₁) (p₂ : C ⟶ V₂) [IsOpenImmersion p₁] [IsOpenImmersion p₂]
    [IsDominant p₁] [IsDominant p₂] (Φ : V₁.functionField ≃+* V₂.functionField)
    (hΦ : ∀ x : V₁.functionField,
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₂) (Φ x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁) x)
    (x : V₁.functionField) :
    ∃ (D : { D : Scheme.{u} // IsAffine D ∧ Nonempty D }) (q : D.1 ⟶ C)
      (_ : IsOpenImmersion q) (s : globalFunctions (yoneda.obj D.1)),
      letI : Nonempty D.1 := D.2.2
      letI : Nonempty (q ≫ p₁).opensRange :=
        Nonempty.map (fun y : D.1 =>
          (⟨(q ≫ p₁) y, Scheme.Hom.mem_opensRange.mpr ⟨y, rfl⟩⟩ : (q ≫ p₁).opensRange)) D.2.2
      letI : Nonempty (q ≫ p₂).opensRange :=
        Nonempty.map (fun y : D.1 =>
          (⟨(q ≫ p₂) y, Scheme.Hom.mem_opensRange.mpr ⟨y, rfl⟩⟩ : (q ≫ p₂).opensRange)) D.2.2
      V₁.germToFunctionField (q ≫ p₁).opensRange
          ((IsOpenImmersion.ΓIsoTop (q ≫ p₁)).hom
            (representedGlobalSectionsEvaluation D.1 s)) = x ∧
        V₂.germToFunctionField (q ≫ p₂).opensRange
          ((IsOpenImmersion.ΓIsoTop (q ≫ p₂)).hom
            (representedGlobalSectionsEvaluation D.1 s)) = Φ x := by
  classical
  -- The element `y = p₁^* x` of `κ(C)`, represented over a nonempty affine open of `C`.
  set y := (AlgebraicGeometry.Scheme.Hom.functionFieldMap p₁) x with hy_def
  obtain ⟨U, hne, hUaff, a, hga⟩ :
      ∃ U : C.Opens, ∃ hneU : Nonempty U, IsAffineOpen U ∧
        ∃ a : Γ(C, U), @Scheme.germToFunctionField C _ U hneU a = y := by
    by_cases hy0 : y = 0
    · obtain ⟨W, hWaff, hηW, -⟩ := exists_isAffineOpen_mem_and_subset
        (x := genericPoint C) (U := ⊤) (by simp)
      refine ⟨W, ⟨⟨genericPoint C, hηW⟩⟩, hWaff, 0, ?_⟩
      rw [map_zero, hy0]
    · obtain ⟨U, hU, f', hne', hg, -⟩ := exists_isUnit_germ_eq C y hy0
      exact ⟨U, hne', hU, f', hg⟩
  haveI : Nonempty U := hne
  have hηU : genericPoint C ∈ U :=
    ((genericPoint_spec C).mem_open_set_iff U.isOpen).mpr (by simpa using hne)
  haveI : Nonempty U.toScheme := hne
  haveI : AlgebraicGeometry.IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  haveI : IsDominant U.ι := by
    apply Opens.isDominant_ι
    rw [dense_iff_closure_eq]
    have hsub : closure ({genericPoint C} : Set C) ⊆ closure (U : Set C) :=
      closure_mono (Set.singleton_subset_iff.mpr hηU)
    rw [genericPoint_spec C] at hsub
    exact Set.eq_univ_of_univ_subset hsub
  have hΩ : U.ι.opensRange = U := Scheme.Opens.opensRange_ι U
  let hf : Γ(C, U.ι.opensRange) := C.presheaf.map (homOfLE (le_of_eq hΩ)).op a
  letI : Nonempty (U.ι.opensRange) :=
    Nonempty.map (fun x : U => (⟨x.1, by rw [hΩ]; exact x.2⟩ : U.ι.opensRange)) hne
  have hghf : C.germToFunctionField U.ι.opensRange hf = y :=
    (TopCat.Presheaf.germ_res_apply C.presheaf (homOfLE (le_of_eq hΩ))
      (genericPoint C) (by rw [hΩ]; exact hηU) a).trans hga
  let t : Γ(U.toScheme, ⊤) := (IsOpenImmersion.ΓIsoTop U.ι).inv hf
  have hinj : ∀ {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] (f : X ⟶ Y)
      [IsOpenImmersion f] [IsDominant f],
      Function.Injective (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) := by
    intro X Y _ _ f _ _
    exact ((CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mp
      inferInstance).1
  have hDt : U.toScheme.germToFunctionField ⊤ t =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap U.ι) y := by
    have happ : U.toScheme.germToFunctionField ⊤
        (U.ι.appLE U.ι.opensRange ⊤ (by simp) hf) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap U.ι)
          (C.germToFunctionField U.ι.opensRange hf) := by
      simp only [← CategoryTheory.comp_apply]
      rw [Scheme.Hom.appLE_germToFunctionField]
    have h2 : U.ι.appLE U.ι.opensRange ⊤ (by simp) hf = t := by
      rw [← Stacks.AlgebraicGeometry.openImmersion_ΓIsoTop_inv]
    rw [h2, hghf] at happ
    exact happ
  have key : ∀ {V : Scheme.{u}} [AlgebraicGeometry.IsIntegral V] (p : C ⟶ V) [IsOpenImmersion p]
      [IsDominant p],
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap p)
        (@Scheme.germToFunctionField V _ (U.ι ≫ p).opensRange
          (Nonempty.map (fun y : U.toScheme =>
            (⟨(U.ι ≫ p) y, Scheme.Hom.mem_opensRange.mpr ⟨y, rfl⟩⟩ :
              (U.ι ≫ p).opensRange)) hne)
          ((IsOpenImmersion.ΓIsoTop (U.ι ≫ p)).hom t)) = y := by
    intro V _ p _ _
    haveI : Nonempty (U.ι ≫ p).opensRange :=
      Nonempty.map (fun y : U.toScheme =>
        (⟨(U.ι ≫ p) y, Scheme.Hom.mem_opensRange.mpr ⟨y, rfl⟩⟩ :
          (U.ι ≫ p).opensRange)) hne
    have hle : (⊤ : U.toScheme.Opens) ≤ (U.ι ≫ p) ⁻¹ᵁ (U.ι ≫ p).opensRange :=
      fun x _ => Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩
    have happ := congrArg
      (fun φ : Γ(V, (U.ι ≫ p).opensRange) ⟶ U.toScheme.functionField =>
        φ ((IsOpenImmersion.ΓIsoTop (U.ι ≫ p)).hom t))
      (Scheme.Hom.appLE_germToFunctionField (U.ι ≫ p) (U.ι ≫ p).opensRange ⊤ hle)
    simp only [CategoryTheory.comp_apply] at happ
    have h2 : (U.ι ≫ p).appLE (U.ι ≫ p).opensRange ⊤ hle
        ((IsOpenImmersion.ΓIsoTop (U.ι ≫ p)).hom t) = t := by
      have h2 : (IsOpenImmersion.ΓIsoTop (U.ι ≫ p)).inv
          ((IsOpenImmersion.ΓIsoTop (U.ι ≫ p)).hom t) =
          (U.ι ≫ p).appLE (U.ι ≫ p).opensRange ⊤ hle
            ((IsOpenImmersion.ΓIsoTop (U.ι ≫ p)).hom t) := by
        rw [Stacks.AlgebraicGeometry.openImmersion_ΓIsoTop_inv]
      rw [← h2]
      simp
    rw [h2] at happ
    -- `happ : germ t = F_{U.ι ≫ p} (germ …)` and `hDt : germ t = F_{U.ι} y`.
    apply hinj U.ι
    rw [← hDt, happ]
    simp [Scheme.Hom.functionFieldMap_comp]
  refine ⟨⟨U.toScheme, hUaff, hne⟩, U.ι, inferInstance,
    (representedGlobalSectionsEvaluation U.toScheme).symm t, ?_⟩
  rw [(representedGlobalSectionsEvaluation U.toScheme).apply_symm_apply]
  constructor
  · apply hinj p₁
    exact key p₁
  · apply hinj p₂
    exact (key p₂).trans (hΦ x).symm

end HodgeAtoms.Stack
