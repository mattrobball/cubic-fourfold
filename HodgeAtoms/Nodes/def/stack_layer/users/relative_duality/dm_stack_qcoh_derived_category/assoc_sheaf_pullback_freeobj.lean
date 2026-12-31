module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe v

/-- On a small category, pulling back presheaves of modules along a morphism of presheaves of
rings `φ : S ⟶ R` (over the identity functor of the base) sends the free presheaf of modules on
a presheaf of types `F` to the free presheaf of modules on `F` over `R`; moreover the pullback
unit inserts the generators: at every object `X` and every `x : F(X)`, the pushforward of the
isomorphism maps the image under the pullback unit of the generator `x` of the free `S(X)`-module
to the generator `x` of the free `R(X)`-module. -/
@[blueprint "HodgeAtoms.Stack.assocSheaf_pullback_freeObj_iso"]
theorem assocSheaf_pullback_freeObj_iso {C : Type v} [SmallCategory C]
    {S R₀ : Cᵒᵖ ⥤ RingCat.{v}} (φ : S ⟶ R₀) (F : Cᵒᵖ ⥤ Type v) :
    ∃ e : (PresheafOfModules.pullback (F := 𝟭 C) φ).obj (PresheafOfModules.freeObj (R := S) F) ≅
        PresheafOfModules.freeObj (R := R₀) F,
      ∀ (X : C) (x : F.obj (op X)),
        ((PresheafOfModules.pushforward (F := 𝟭 C) φ).map e.hom).app (op X)
          (((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φ).unit.app
            (PresheafOfModules.freeObj (R := S) F)).app (op X)
            (ModuleCat.freeMk (R := S.obj (op X)) x)) =
        ModuleCat.freeMk (R := R₀.obj (op X)) x := by
  let η := (PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φ).unit.app
    (PresheafOfModules.freeObj (R := S) F)
  let g : PresheafOfModules.freeObj (R := S) F ⟶
      (PresheafOfModules.pushforward (F := 𝟭 C) φ).obj
        (PresheafOfModules.freeObj (R := R₀) F) :=
    PresheafOfModules.freeObjDesc (PresheafOfModules.freeAdjunctionUnit R₀ F)
  let h := ((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φ).homEquiv
    (PresheafOfModules.freeObj (R := S) F) (PresheafOfModules.freeObj (R := R₀) F)).symm g
  let α := (PresheafOfModules.pushforwardCompToPresheaf (F := 𝟭 C) φ).app
    ((PresheafOfModules.pullback (F := 𝟭 C) φ).obj
      (PresheafOfModules.freeObj (R := S) F))
  let u : F ⟶
      ((PresheafOfModules.pullback (F := 𝟭 C) φ).obj
        (PresheafOfModules.freeObj (R := S) F)).presheaf ⋙ forget Ab :=
    PresheafOfModules.freeHomEquiv η ≫ Functor.whiskerRight α.hom (forget Ab)
  let i : PresheafOfModules.freeObj (R := R₀) F ⟶
      (PresheafOfModules.pullback (F := 𝟭 C) φ).obj
        (PresheafOfModules.freeObj (R := S) F) :=
    PresheafOfModules.freeObjDesc u
  have hgen (X : C) (x : F.obj (op X)) :
      ((PresheafOfModules.pushforward (F := 𝟭 C) φ).map h).app (op X)
        (η.app (op X) (ModuleCat.freeMk (R := S.obj (op X)) x)) =
      ModuleCat.freeMk (R := R₀.obj (op X)) x := by
    have hmate : η ≫ (PresheafOfModules.pushforward (F := 𝟭 C) φ).map h = g := by
      change (PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φ).unit.app
          (PresheafOfModules.freeObj (R := S) F) ≫
        (PresheafOfModules.pushforward (F := 𝟭 C) φ).map h = g
      calc
        _ = (PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φ).homEquiv
              (PresheafOfModules.freeObj (R := S) F)
              (PresheafOfModules.freeObj (R := R₀) F) h :=
          (CategoryTheory.Adjunction.homEquiv_apply
            (PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φ)
            _ _ h).symm
        _ = g := Equiv.apply_symm_apply _ _
    have hgen' := congrArg (fun k => k.app (op X)
      (ModuleCat.freeMk (R := S.obj (op X)) x)) hmate
    change (η.app (op X) ≫
        ((PresheafOfModules.pushforward (F := 𝟭 C) φ).map h).app (op X))
        (ModuleCat.freeMk (R := S.obj (op X)) x) =
      (g.app (op X)) (ModuleCat.freeMk (R := S.obj (op X)) x) at hgen'
    change (ConcreteCategory.hom (((PresheafOfModules.pushforward (F := 𝟭 C) φ).map h).app (op X)))
        ((ConcreteCategory.hom (η.app (op X))) (ModuleCat.freeMk (R := S.obj (op X)) x)) =
      (ConcreteCategory.hom (g.app (op X))) (ModuleCat.freeMk (R := S.obj (op X)) x) at hgen'
    have hdesc : (g.app (op X)) =
        ModuleCat.freeDesc (R := S.obj (op X))
          ((PresheafOfModules.freeAdjunctionUnit R₀ F).app (op X)) := by
      unfold g
      exact PresheafOfModules.freeObjDesc_app _ _
    rw [hdesc] at hgen'
    have hfree :
        (ConcreteCategory.hom (ModuleCat.freeDesc (R := S.obj (op X))
          (M := ((PresheafOfModules.pushforward (F := 𝟭 C) φ).obj
            (PresheafOfModules.freeObj (R := R₀) F)).obj (op X))
          ((PresheafOfModules.freeAdjunctionUnit R₀ F).app (op X))))
          (ModuleCat.freeMk (R := S.obj (op X)) x) =
          (show ((PresheafOfModules.pushforward (F := 𝟭 C) φ).obj
            (PresheafOfModules.freeObj (R := R₀) F)).obj (op X) from
            ModuleCat.freeMk (R := R₀.obj (op X)) x) := by
      calc
        _ = (show ((PresheafOfModules.pushforward (F := 𝟭 C) φ).obj
              (PresheafOfModules.freeObj (R := R₀) F)).obj (op X) from
              (PresheafOfModules.freeAdjunctionUnit R₀ F).app (op X) x) :=
          ModuleCat.freeDesc_apply (R := S.obj (op X))
          (M := ((PresheafOfModules.pushforward (F := 𝟭 C) φ).obj
            (PresheafOfModules.freeObj (R := R₀) F)).obj (op X))
          ((PresheafOfModules.freeAdjunctionUnit R₀ F).app (op X)) x
        _ = (show ((PresheafOfModules.pushforward (F := 𝟭 C) φ).obj
              (PresheafOfModules.freeObj (R := R₀) F)).obj (op X) from
              ModuleCat.freeMk (R := R₀.obj (op X)) x) := by
          rw [PresheafOfModules.freeAdjunctionUnit_app]
          exact TypeCat.ofHom_apply _ _
    change _ = (show ((PresheafOfModules.pushforward (F := 𝟭 C) φ).obj
      (PresheafOfModules.freeObj (R := R₀) F)).obj (op X) from
      ModuleCat.freeMk (R := R₀.obj (op X)) x)
    exact hgen'.trans hfree
  have igen (X : C) (x : F.obj (op X)) :
      i.app (op X) (ModuleCat.freeMk (R := R₀.obj (op X)) x) =
        η.app (op X) (ModuleCat.freeMk (R := S.obj (op X)) x) := by
    change (ModuleCat.freeDesc (R := R₀.obj (op X)) (u.app (op X)))
        (ModuleCat.freeMk (R := R₀.obj (op X)) x) = _
    have hu : (u.app (op X)) x =
        η.app (op X) (ModuleCat.freeMk (R := S.obj (op X)) x) := by
      change (((PresheafOfModules.freeAdjunctionUnit S F).app (op X) ≫
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf S).map η)
          (forget Ab)).app (op X)) x) = _
      change ((Functor.whiskerRight ((PresheafOfModules.toPresheaf S).map η)
        (forget Ab)).app (op X))
          ((PresheafOfModules.freeAdjunctionUnit S F).app (op X) x) = _
      rw [PresheafOfModules.freeAdjunctionUnit_app]
      change (ConcreteCategory.hom (η.app (op X)))
        (ModuleCat.freeMk (R := S.obj (op X)) x) = _
      rfl
    have hu' : (show ((PresheafOfModules.pullback (F := 𝟭 C) φ).obj
        (PresheafOfModules.freeObj (R := S) F)).obj (op X) from
          (u.app (op X)) x) =
        η.app (op X) (ModuleCat.freeMk (R := S.obj (op X)) x) := hu
    have hdesc :
        (ModuleCat.freeDesc (R := R₀.obj (op X)) (u.app (op X)))
          (ModuleCat.freeMk (R := R₀.obj (op X)) x) =
        (show ((PresheafOfModules.pullback (F := 𝟭 C) φ).obj
          (PresheafOfModules.freeObj (R := S) F)).obj (op X) from
          (u.app (op X)) x) := by
      exact ModuleCat.freeDesc_apply (R := R₀.obj (op X))
        (M := ((PresheafOfModules.pullback (F := 𝟭 C) φ).obj
          (PresheafOfModules.freeObj (R := S) F)).obj (op X))
        (u.app (op X)) x
    exact hdesc.trans hu'
  have i_then_h : i ≫ h = 𝟙 _ := by
    apply PresheafOfModules.free_hom_ext
    ext X x
    change (h.app X) (i.app X
        (show (PresheafOfModules.freeObj (R := R₀) F).obj X from
          ModuleCat.freeMk (R := R₀.obj X) x)) =
      ModuleCat.freeMk (R := R₀.obj X) x
    rw [igen X.unop x]
    have hh := hgen X.unop x
    change (h.app X) (η.app X (ModuleCat.freeMk (R := S.obj X) x)) = _ at hh
    exact hh
  have h_then_i : h ≫ i = 𝟙 _ := by
    apply Equiv.injective
      ((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C) φ).homEquiv
        (PresheafOfModules.freeObj (R := S) F)
        ((PresheafOfModules.pullback (F := 𝟭 C) φ).obj
          (PresheafOfModules.freeObj (R := S) F)))
    apply PresheafOfModules.free_hom_ext
    ext X x
    change ((PresheafOfModules.pushforward (F := 𝟭 C) φ).map (h ≫ i)).app X
        ((η.app X) (ModuleCat.freeMk (R := S.obj X) x)) =
      η.app X (ModuleCat.freeMk (R := S.obj X) x)
    rw [Functor.map_comp, PresheafOfModules.comp_app]
    rw [ModuleCat.comp_apply, hgen X.unop x]
    change ((PresheafOfModules.pushforward (F := 𝟭 C) φ).map i).app X
        (show ((PresheafOfModules.pushforward (F := 𝟭 C) φ).obj
          (PresheafOfModules.freeObj (R := R₀) F)).obj X from
          ModuleCat.freeMk (R := R₀.obj X) x) = _
    have hmapI := PresheafOfModules.pushforward_map_app_apply
      (F := 𝟭 C) (φ := φ) i X
      (show ((PresheafOfModules.pushforward (F := 𝟭 C) φ).obj
          (PresheafOfModules.freeObj (R := R₀) F)).obj X from
        ModuleCat.freeMk (R := R₀.obj X) x)
    rw [hmapI]
    change i.app X (ModuleCat.freeMk (R := R₀.obj X) x) = _
    exact igen X.unop x
  refine ⟨⟨h, i, ?_, ?_⟩, ?_⟩
  · exact h_then_i
  · exact i_then_h
  · exact hgen

end HodgeAtoms.Stack
