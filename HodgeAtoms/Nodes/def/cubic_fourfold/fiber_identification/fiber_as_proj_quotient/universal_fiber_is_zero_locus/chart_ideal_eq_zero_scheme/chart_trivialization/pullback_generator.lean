module

public import Mathlib.CategoryTheory.Limits.IsConnected
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

public section

open CategoryTheory AlgebraicGeometry

universe u

set_option backward.isDefEq.respectTransparency.types false in
/-- Let `g : Y ⟶ X` be a morphism of schemes and `F` an `𝒪_X`-module; for a global section `s`
of `F` write `g^* s` for the image of `s` under the unit `F ⟶ g_* g^* F`. Then: (1) if the map
`𝒪_X → F`, `1 ↦ s` is an isomorphism, the map `𝒪_Y → g^* F`, `1 ↦ g^* s` exists and is an
isomorphism; (2) `g^*` is additive and `g^* (a • s) = g^♯ a • g^* s`; (3) the isomorphism
`(h ≫ g)^* F ≅ h^* (g^* F)` of `Scheme.Modules.pullbackComp` sends `(h ≫ g)^* s` to
`h^* (g^* s)`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator»
    {X Y : Scheme.{u}} (g : Y ⟶ X) (F : X.Modules) :
    (∀ s : Γ(F, ⊤),
      (∃ φ : (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶ F,
        φ.app ⊤ (1 : Γ(X, ⊤)) = s ∧ IsIso φ) →
      (∃ ψ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
          (Scheme.Modules.pullback g).obj F,
        ψ.app ⊤ (1 : Γ(Y, ⊤)) =
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app ⊤ s) ∧
      ∀ ψ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
          (Scheme.Modules.pullback g).obj F,
        ψ.app ⊤ (1 : Γ(Y, ⊤)) =
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app ⊤ s → IsIso ψ) ∧
    (∀ (s s' : Γ(F, ⊤)) (a : Γ(X, ⊤)),
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app ⊤ (s + s') =
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app ⊤ s +
            ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app ⊤ s' ∧
      (show Γ((Scheme.Modules.pullback g).obj F, ⊤) from
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app ⊤ (a • s)) =
        g.appTop a • (show Γ((Scheme.Modules.pullback g).obj F, ⊤) from
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app ⊤ s)) ∧
    ∀ {Z : Scheme.{u}} (h : Z ⟶ Y) (s : Γ(F, ⊤)),
      ((Scheme.Modules.pullbackComp h g).inv.app F).app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction (h ≫ g)).unit.app F).app ⊤ s) =
        ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app
            ((Scheme.Modules.pullback g).obj F)).app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app ⊤ s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s ⟨φ, hφs, hφ⟩
    -- The preimage functor on opens is final: `⊤` is terminal among opens over any open.
    have : (TopologicalSpace.Opens.map g.base).Final := by
      constructor
      intro d
      refine isConnected_of_isTerminal _
        (x := StructuredArrow.mk
          (homOfLE le_top : d ⟶ (TopologicalSpace.Opens.map g.base).obj ⊤)) ?_
      refine Limits.IsTerminal.ofUniqueHom
        (fun A => StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _)) ?_
      intro A m
      ext
      exact Subsingleton.elim _ _
    -- A morphism out of `𝒪_Y` is determined by the image of `1` on global sections.
    have uniq : ∀ (M : Y.Modules)
        (χ χ' : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶ M),
        χ.app ⊤ (1 : Γ(Y, ⊤)) = χ'.app ⊤ (1 : Γ(Y, ⊤)) → χ = χ' := by
      intro M χ χ' h
      apply (SheafOfModules.unitHomEquiv M).injective
      apply Subtype.ext
      funext U
      have h1 := ((SheafOfModules.unitHomEquiv M) χ).property (homOfLE le_top : U.unop ⟶ ⊤).op
      have h2 := ((SheafOfModules.unitHomEquiv M) χ').property (homOfLE le_top : U.unop ⟶ ⊤).op
      exact h1.symm.trans ((congrArg _ h).trans h2)
    let adj := Scheme.Modules.pullbackPushforwardAdjunction g
    let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
    let e : (Scheme.Modules.pullback g).obj OX ⟶ OY :=
      SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom
    have he : IsIso e := inferInstanceAs (IsIso (SheafOfModules.pullbackObjUnitToUnit _))
    -- `e` sends the pulled back unit section to `1`.
    have he1 : e.app ⊤ ((adj.unit.app OX).app ⊤ (1 : Γ(X, ⊤))) = (1 : Γ(Y, ⊤)) := by
      have key := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
        g.toRingCatSheafHom
      rw [Adjunction.homEquiv_unit] at key
      have := congrArg (fun f => f.val.app (Opposite.op (⊤ : X.Opens)) (1 : Γ(X, ⊤))) key
      exact this.trans (map_one (g.c.app _).hom)
    let ψ : OY ⟶ (Scheme.Modules.pullback g).obj F := inv e ≫ (Scheme.Modules.pullback g).map φ
    have hψ1 : ψ.app ⊤ (1 : Γ(Y, ⊤)) = (adj.unit.app F).app ⊤ s := by
      have hinv : (inv e).app ⊤ (1 : Γ(Y, ⊤)) = (adj.unit.app OX).app ⊤ (1 : Γ(X, ⊤)) := by
        rw [← he1]
        change (e ≫ inv e).app ⊤ _ = _
        rw [IsIso.hom_inv_id]
        rfl
      have nat := congrArg (fun f => f.app (⊤ : X.Opens) (1 : Γ(X, ⊤))) (adj.unit.naturality φ)
      simp only [Scheme.Modules.Hom.comp_app] at nat
      rw [← hφs]
      change ((Scheme.Modules.pullback g).map φ).app ⊤ ((inv e).app ⊤ (1 : Γ(Y, ⊤))) = _
      rw [hinv]
      exact nat.symm
    refine ⟨⟨ψ, hψ1⟩, fun ψ' hψ' => ?_⟩
    rw [uniq _ ψ' ψ (hψ'.trans hψ1.symm)]
    exact IsIso.comp_isIso
  · intro s s' a
    exact ⟨map_add _ _ _, Scheme.Modules.Hom.app_smul _ _ _⟩
  · intro Z h s
    have key := unit_conjugateEquiv
      ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
        (Scheme.Modules.pullbackPushforwardAdjunction h))
      (Scheme.Modules.pullbackPushforwardAdjunction (h ≫ g))
      (Scheme.Modules.pullbackComp h g).inv F
    rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at key
    have := congrArg (fun f => f.app (⊤ : X.Opens) s) key
    exact this.symm
