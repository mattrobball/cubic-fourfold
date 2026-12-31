module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Transport module maps across a change of tests and of section universes,
with the map on sections determined by the two additive comparisons. -/
@[blueprint "HodgeAtoms.Stack.chartModuleHomTransport"]
theorem chartModuleHomTransport {C D : Type*} [Category* C] [Category* D]
    (F : Cᵒᵖ ⥤ Dᵒᵖ) [F.IsEquivalence] {R : Cᵒᵖ ⥤ RingCat.{1}} {S : Dᵒᵖ ⥤ RingCat.{0}}
    (M N : PresheafOfModules.{1} R) (P Q : PresheafOfModules.{0} S)
    (r : ∀ X, R.obj X ≃+* S.obj (F.obj X))
    (a : ∀ X, M.obj X ≃+ P.obj (F.obj X)) (b : ∀ X, N.obj X ≃+ Q.obj (F.obj X))
    (ha : ∀ {X Y} (f : X ⟶ Y) x, a Y (M.map f x) = P.map (F.map f) (a X x))
    (hb : ∀ {X Y} (f : X ⟶ Y) x, b Y (N.map f x) = Q.map (F.map f) (b X x))
    (sa : ∀ X c x, a X (c • x) = r X c • a X x)
    (sb : ∀ X c x, b X (c • x) = r X c • b X x) :
    ∃ e : (P ⟶ Q) ≃ (M ⟶ N), ∀ φ X x, b X ((e φ).app X x) = φ.app (F.obj X) (a X x) := by
  let t (φ : P ⟶ Q) : M ⟶ N :=
    { app := fun X => ModuleCat.ofHom
        { toFun := fun x => (b X).symm (φ.app (F.obj X) (a X x))
          map_add' := by intro x y; simp
          map_smul' := by
            intro c x
            apply (b X).injective
            simp only [sa, sb, map_smul, AddEquiv.apply_symm_apply, RingHom.id_apply] }
      naturality := by
        intro X Y f
        ext x
        change (b Y).symm (φ.app _ (a Y (M.map f x))) =
          N.map f ((b X).symm (φ.app _ (a X x)))
        apply (b Y).injective
        rw [hb, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ha,
          PresheafOfModules.naturality_apply] }
  have ht (φ : P ⟶ Q) X x : b X ((t φ).app X x) = φ.app (F.obj X) (a X x) :=
    (b X).apply_symm_apply _
  let L := (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ AddCommGrpCat.{0}).obj F
  have : L.IsEquivalence := (F.asEquivalence.congrLeft (E := AddCommGrpCat.{0})).isEquivalence_inverse
  refine ⟨Equiv.ofBijective t ⟨?_, ?_⟩, ht⟩
  · intro φ ψ h
    apply (PresheafOfModules.toPresheaf S).map_injective
    apply L.map_injective
    ext X x
    obtain ⟨y, rfl⟩ := (a X).surjective x
    exact (ht φ X y).symm.trans (h ▸ ht ψ X y)
  · intro ψ
    let u : F ⋙ P.presheaf ⟶ F ⋙ Q.presheaf :=
      { app := fun X => AddCommGrpCat.ofHom
          { toFun := fun x => b X (ψ.app X ((a X).symm x))
            map_zero' := by simp
            map_add' := by intro x y; simp }
        naturality := by
          intro X Y f
          ext x
          obtain ⟨y, rfl⟩ := (a X).surjective x
          change b Y (ψ.app Y ((a Y).symm (P.map (F.map f) (a X y)))) =
            Q.map (F.map f) (b X (ψ.app X ((a X).symm (a X y))))
          rw [← ha, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
            PresheafOfModules.naturality_apply, hb] }
    let v : P.presheaf ⟶ Q.presheaf := L.preimage u
    have hv (X : Cᵒᵖ) (x : M.obj X) :
        v.app (F.obj X) (a X x) = b X (ψ.app X x) := by
      have h : L.map v = u := L.map_preimage u
      change (L.map v).app X (a X x) = _
      rw [h]
      change b X (ψ.app X ((a X).symm (a X x))) = _
      rw [AddEquiv.symm_apply_apply]
    have lin (X : Cᵒᵖ) (c : S.obj (F.obj X)) (x : P.obj (F.obj X)) :
        v.app (F.obj X) (c • x) = c • v.app (F.obj X) x := by
      obtain ⟨d, rfl⟩ := (r X).surjective c
      obtain ⟨y, rfl⟩ := (a X).surjective x
      rw [← sa, hv, hv, map_smul, sb]
    refine ⟨PresheafOfModules.homMk v ?_, ?_⟩
    · intro Y c x
      let i := F.objObjPreimageIso Y
      apply (ConcreteCategory.bijective_of_isIso (Q.presheaf.map i.inv)).1
      change Q.presheaf.map i.inv (v.app Y (c • x)) =
        Q.presheaf.map i.inv (c • v.app Y x)
      have hn (z : P.obj Y) : v.app _ (P.map i.inv z) = Q.map i.inv (v.app Y z) :=
        ConcreteCategory.congr_hom (v.naturality i.inv) z
      change Q.map i.inv (v.app Y (c • x)) = Q.map i.inv (c • v.app Y x)
      rw [← hn, P.map_smul, lin, Q.map_smul, hn]
    · apply PresheafOfModules.hom_ext
      intro X
      ext x
      apply (b X).injective
      exact (ht _ X x).trans (hv X x)

end HodgeAtoms.Stack
