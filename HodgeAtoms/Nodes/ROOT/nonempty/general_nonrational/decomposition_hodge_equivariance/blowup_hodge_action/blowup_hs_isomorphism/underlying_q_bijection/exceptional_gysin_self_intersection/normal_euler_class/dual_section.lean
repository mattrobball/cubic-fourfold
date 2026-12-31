module

public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.pullback_curry_comparison

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- The tensor of two sections, through the tensor map of the sections functor or through that of
the inclusion of sheaves of modules in presheaves of modules. -/
private theorem tmulRight_eq_forget_μ {X : Scheme.{u}} (M N : X.Modules) (V : X.Opens)
    (n : Γ(N, V)) (m : Γ(M, V)) :
    Scheme.Modules.tmulRight M n m =
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))
        M N).app (op V) (m ⊗ₜ[X.sheaf.obj.obj (op V)] n) : Γ(M ⊗ N, V)) := by
  have hiso : IsIso (C := X.Modules) (M.tensorUnderlyingIso N).hom :=
    (M.tensorUnderlyingIso N).isIso_hom
  have happ : IsIso (Scheme.Modules.Hom.app (X := X) (M.tensorUnderlyingIso N).hom V) :=
    Scheme.Modules.Hom.isIso_iff_isIso_app.1 hiso V
  refine (ConcreteCategory.bijective_of_isIso
    (Scheme.Modules.Hom.app (X := X) (M.tensorUnderlyingIso N).hom V)).injective ?_
  refine (Scheme.Modules.tensorUnderlyingIso_hom_app_tmulRight M n m).trans ?_
  have h := TauCeti.SheafOfModules.forget_μ_comp_tensorUnderlyingIso_hom X.sheaf M N
  have hu := TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app
    X.sheaf (M.val ⊗ N.val)
  exact (congrArg (fun φ ↦ (φ.app (op V)).hom (m ⊗ₜ n)) (h.trans hu)).symm

/-- The evaluation of the transpose of `f : M ⟶ O` at a section of `M`. -/
private theorem ihomObjEquiv_curry_app {X : Scheme.{u}} (M : X.Modules) (f : M ⟶ 𝟙_ X.Modules)
    (V : X.Opens) (m : Γ(M, V)) :
    ((M.ihomObjEquiv (𝟙_ X.Modules) V (Scheme.Modules.Hom.app (curry ((ρ_ M).hom ≫ f)) V
      (1 : Γ(X, V)))).val.app (op (Over.mk (𝟙 V)))) m = Scheme.Modules.Hom.app f V m := by
  let c : 𝟙_ X.Modules ⟶ (ihom M).obj (𝟙_ X.Modules) := curry ((ρ_ M).hom ≫ f)
  let x : Γ(M ⊗ 𝟙_ X.Modules, V) := Scheme.Modules.tmulRight M (L := 𝟙_ X.Modules) (1 : Γ(X, V)) m
  have h1 : Scheme.Modules.Hom.app ((ihom.ev M).app (𝟙_ X.Modules)) V
      (Scheme.Modules.tmulRight M (Scheme.Modules.Hom.app c V (1 : Γ(X, V))) m) =
      ((M.ihomObjEquiv (𝟙_ X.Modules) V (Scheme.Modules.Hom.app c V
        (1 : Γ(X, V)))).val.app (op (Over.mk (𝟙 V)))) m :=
    (congrArg (Scheme.Modules.Hom.app ((ihom.ev M).app (𝟙_ X.Modules)) V)
      (tmulRight_eq_forget_μ M _ V _ m)).trans
      (M.ihom_ev_app_tmul (𝟙_ X.Modules) V m (Scheme.Modules.Hom.app c V (1 : Γ(X, V))))
  have h2 : Scheme.Modules.Hom.app (M ◁ c) V x =
      Scheme.Modules.tmulRight M (Scheme.Modules.Hom.app c V (1 : Γ(X, V))) m :=
    Scheme.Modules.whiskerLeft_app_tmulRight M c (1 : Γ(X, V)) m
  have h3 : M ◁ c ≫ (ihom.ev M).app (𝟙_ X.Modules) = (ρ_ M).hom ≫ f :=
    (uncurry_eq c).symm.trans (uncurry_curry _)
  have h4 : Scheme.Modules.Hom.app (ρ_ M).hom V x = m :=
    (Scheme.Modules.rightUnitor_hom_app_tmulRight M (1 : Γ(X, V)) m).trans (one_smul _ m)
  have h5 := congrArg (fun k : M ⊗ 𝟙_ X.Modules ⟶ 𝟙_ X.Modules ↦ Scheme.Modules.Hom.app k V x) h3
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h5
  rw [h2, h4] at h5
  exact h1.symm.trans h5

/-- The transpose of `f : M ⟶ O` is the morphism attached to the global section of the dual of `M`
given by the restrictions of `f`. -/
theorem curry_rightUnitor_eq_unitHomEquivTop_symm {X : Scheme.{u}} (M : X.Modules)
    (f : M ⟶ 𝟙_ X.Modules) :
    curry ((ρ_ M).hom ≫ f) =
      (Scheme.Modules.unitHomEquivTop ((ihom M).obj (𝟙_ X.Modules))).symm
        ((M.ihomObjEquiv (𝟙_ X.Modules) ⊤).symm (SheafOfModules.Hom.over f ⊤)) := by
  let c : 𝟙_ X.Modules ⟶ (ihom M).obj (𝟙_ X.Modules) := curry ((ρ_ M).hom ≫ f)
  let s : Γ((ihom M).obj (𝟙_ X.Modules), ⊤) := Scheme.Modules.Hom.app c ⊤ (1 : Γ(X, ⊤))
  refine (Equiv.eq_symm_apply (Scheme.Modules.unitHomEquivTop _)).mpr ?_
  refine (Scheme.Modules.unitHomEquivTop_apply _ c).trans ?_
  refine (Equiv.eq_symm_apply (M.ihomObjEquiv (𝟙_ X.Modules) ⊤)).mpr ?_
  ext ⟨V, ⟨⟨⟩⟩, g⟩ m
  have h1 := M.ihomObjEquiv_map_app (𝟙_ X.Modules) s g (𝟙 V) m
  have h3 : ((ihom M).obj (𝟙_ X.Modules)).val.map g.op s =
      Scheme.Modules.Hom.app c V (1 : Γ(X, V)) :=
    (PresheafOfModules.naturality_apply c.val g.op (1 : Γ(X, ⊤))).symm.trans
      (congrArg (Scheme.Modules.Hom.app c V) (map_one (X.presheaf.map g.op).hom))
  have h4 : ((M.ihomObjEquiv (𝟙_ X.Modules) V
      (((ihom M).obj (𝟙_ X.Modules)).val.map g.op s)).val.app (op (Over.mk (𝟙 V)))) m =
      Scheme.Modules.Hom.app f V m :=
    (congrArg (fun x ↦ ((M.ihomObjEquiv (𝟙_ X.Modules) V x).val.app (op (Over.mk (𝟙 V)))) m)
      h3).trans (ihomObjEquiv_curry_app M f V m)
  exact h1.symm.trans h4

/-- The transpose of `i : L ⟶ O`, read in an object `N` with a morphism to the dual of `L`, pulls
back to the transpose of the pullback of `i`. -/
private theorem pullback_section_comp_dual {W' W : Scheme.{u}} (b : W' ⟶ W) (L N : W.Modules)
    (i : L ⟶ 𝟙_ W.Modules) (e : N ⟶ (ihom L).obj (𝟙_ W.Modules)) (τ : 𝟙_ W.Modules ⟶ N)
    (hτ : τ ≫ e = curry ((ρ_ L).hom ≫ i)) :
    (Scheme.Modules.pullbackObjUnitIso b).inv ≫ (Scheme.Modules.pullback b).map τ ≫
        (Scheme.Modules.pullback b).map e ≫
        ((Scheme.Modules.pullback b).ihomComparison L).app (𝟙_ W.Modules) ≫
        (ihom ((Scheme.Modules.pullback b).obj L)).map
          (Scheme.Modules.pullbackObjUnitIso b).hom =
      curry ((ρ_ ((Scheme.Modules.pullback b).obj L)).hom ≫
        (Scheme.Modules.pullback b).map i ≫ (Scheme.Modules.pullbackObjUnitIso b).hom) := by
  have h := curry_rightUnitor_map_ihomComparison (Scheme.Modules.pullback b) i
  rw [Scheme.Modules.pullback_ε, Scheme.Modules.pullback_η] at h
  rw [← h, ← hτ, Functor.map_comp]
  simp only [Category.assoc]

/-- **Invariance of the section attached to an invariant functional.** Let `ψ` compare the two
pullbacks of `L` compatibly with `i : L ⟶ O`, and let `Φ` compare the two pullbacks of `N`
compatibly with `ψ` through a morphism from `N` to the dual of `L`. If the comparison to the dual
is a monomorphism along `q`, then `Φ` carries the pullback along `a` of the global section of `N`
given by the transpose of `i` to its pullback along `q`. -/
theorem app_pullbackSections_eq_of_dual {W' W : Scheme.{u}} (a q : W' ⟶ W) (L N : W.Modules)
    (i : L ⟶ 𝟙_ W.Modules) (e : N ⟶ (ihom L).obj (𝟙_ W.Modules)) (τ : 𝟙_ W.Modules ⟶ N)
    (hτ : τ ≫ e = curry ((ρ_ L).hom ≫ i))
    (ψ : (Scheme.Modules.pullback a).obj L ≅ (Scheme.Modules.pullback q).obj L)
    (hψ : ψ.hom ≫ (Scheme.Modules.pullback q).map i ≫ (Scheme.Modules.pullbackObjUnitIso q).hom =
      (Scheme.Modules.pullback a).map i ≫ (Scheme.Modules.pullbackObjUnitIso a).hom)
    (Φ : (Scheme.Modules.pullback a).obj N ⟶ (Scheme.Modules.pullback q).obj N)
    [Mono ((Scheme.Modules.pullback q).map e ≫
        ((Scheme.Modules.pullback q).ihomComparison L).app (𝟙_ W.Modules) ≫
        (ihom ((Scheme.Modules.pullback q).obj L)).map (Scheme.Modules.pullbackObjUnitIso q).hom)]
    (hΦ : ((Scheme.Modules.pullback a).map e ≫
        ((Scheme.Modules.pullback a).ihomComparison L).app (𝟙_ W.Modules) ≫
        (ihom ((Scheme.Modules.pullback a).obj L)).map
          (Scheme.Modules.pullbackObjUnitIso a).hom) ≫ (pre ψ.inv).app (𝟙_ W'.Modules) =
      Φ ≫ (Scheme.Modules.pullback q).map e ≫
        ((Scheme.Modules.pullback q).ihomComparison L).app (𝟙_ W.Modules) ≫
        (ihom ((Scheme.Modules.pullback q).obj L)).map
          (Scheme.Modules.pullbackObjUnitIso q).hom) :
    Φ.app ⊤ (a.pullbackSectionsLE N ⊤ ⊤ a.preimage_top.ge
        (Scheme.Modules.unitHomEquivTop N τ)) =
      q.pullbackSectionsLE N ⊤ ⊤ q.preimage_top.ge (Scheme.Modules.unitHomEquivTop N τ) := by
  have key : ((Scheme.Modules.pullbackObjUnitIso a).inv ≫ (Scheme.Modules.pullback a).map τ) ≫ Φ =
      (Scheme.Modules.pullbackObjUnitIso q).inv ≫ (Scheme.Modules.pullback q).map τ := by
    rw [← cancel_mono ((Scheme.Modules.pullback q).map e ≫
        ((Scheme.Modules.pullback q).ihomComparison L).app (𝟙_ W.Modules) ≫
        (ihom ((Scheme.Modules.pullback q).obj L)).map (Scheme.Modules.pullbackObjUnitIso q).hom),
      Category.assoc, ← hΦ]
    have ha := congrArg (· ≫ (pre ψ.inv).app (𝟙_ W'.Modules))
      (pullback_section_comp_dual a L N i e τ hτ)
    have hq := pullback_section_comp_dual q L N i e τ hτ
    simp only [Category.assoc] at ha hq ⊢
    rw [ha, hq, curry_rightUnitor_comp_pre_app, ← hψ, Iso.inv_hom_id_assoc]
  rw [Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSectionsLE_top]
  have ha :
      AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback a).obj N)
          ((Scheme.Modules.pullbackObjUnitIso a).inv ≫ (Scheme.Modules.pullback a).map τ) =
        a.pullbackSections N ⊤ (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop N τ) :=
    (Equiv.eq_symm_apply
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        ((Scheme.Modules.pullback a).obj N))).mp
      ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_symm_pullbackSections a N
          (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop N τ)).trans
        (congrArg (fun t ↦ (Scheme.Modules.pullbackObjUnitIso a).inv ≫
            (Scheme.Modules.pullback a).map t)
          (Equiv.symm_apply_apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop N) τ))).symm
  have hq :
      AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback q).obj N)
          ((Scheme.Modules.pullbackObjUnitIso q).inv ≫ (Scheme.Modules.pullback q).map τ) =
        q.pullbackSections N ⊤ (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop N τ) :=
    (Equiv.eq_symm_apply
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        ((Scheme.Modules.pullback q).obj N))).mp
      ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_symm_pullbackSections q N
          (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop N τ)).trans
        (congrArg (fun t ↦ (Scheme.Modules.pullbackObjUnitIso q).inv ≫
            (Scheme.Modules.pullback q).map t)
          (Equiv.symm_apply_apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop N) τ))).symm
  refine (congrArg (Scheme.Modules.Hom.app Φ ⊤) ha.symm).trans (Eq.trans ?_ hq)
  exact (Scheme.Modules.unitHomEquivTop_comp _ _ Φ).symm.trans
    (congrArg (Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback q).obj N)) key)

end HodgeAtoms
