module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_big_functional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_module_hom_transport

public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Functional comparison on an equivalent family of chart tests, allowing a
propositionally equal composite structure map on each test. -/
@[blueprint "HodgeAtoms.Stack.chartFlatSliceFunctional"]
theorem chartFlatSliceFunctional {U V : Scheme.{0}} (g : V ⟶ U) (N : U.Modules)
    {C : Type 1} [SmallCategory C] (T : C ⥤ Over V) [T.IsEquivalence]
    {R : Cᵒᵖ ⥤ RingCat.{1}} (M : PresheafOfModules.{1} R)
    (h : ∀ X, (T.obj X).left ⟶ U) (w : ∀ X, (T.obj X).hom ≫ g = h X)
    (r : ∀ X, R.obj (op X) ≃+* Γ((T.obj X).left, ⊤))
    (a : ∀ X, M.obj (op X) ≃+ Γ((pullback (h X)).obj N, ⊤))
    (hr : ∀ {X Y} (f : X ⟶ Y) c,
      r X (R.map f.op c) = (T.map f).left.appTop (r Y c))
    (ha : ∀ {X Y} (f : X ⟶ Y) (hf : (T.map f).left ≫ h Y = h X) x,
      a X (M.map f.op x) = bigSectionsRestrict N
        (Over.homMk (T.map f).left hf : Over.mk (h X) ⟶ Over.mk (h Y)) (a Y x))
    (sa : ∀ X c x, a X (c • x) = r X c • a X x) :
    ∃ e : ((pullback g).obj N ⟶ 𝟙_ V.Modules) ≃ (M ⟶ PresheafOfModules.unit R),
      ∀ ℓ X s, r X ((e ℓ).app (op X) s) =
        ((pullbackCongr (w X).symm).hom.app N ≫
          (pullbackComp (T.obj X).hom g).inv.app N ≫
          (pullback (T.obj X).hom).map ℓ ≫
          (pullbackObjUnitIso (T.obj X).hom).hom).app ⊤ (a X s) := by
  let P := (PresheafOfModules.pushforward (Scheme.bigRingCatSheafPullback g).hom).obj
    N.bigPresheaf
  let Q := (SheafOfModules.unit (Scheme.bigRingCatSheaf V)).val
  let changeBase (X : C) := sectionsLinearEquiv ((pullbackCongr (w X).symm).app N) ⊤
  let b (X : Cᵒᵖ) : M.obj X ≃+ P.obj (T.op.obj X) :=
    (a X.unop).trans (changeBase X.unop).toAddEquiv
  have hn {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : M.obj X) :
      b Y (M.map f x) = P.map (T.op.map f) (b X x) := by
    have hf : (T.map f.unop).left ≫ h X.unop = h Y.unop := by
      rw [← w, ← w, ← Category.assoc, Over.w]
    change changeBase Y.unop (a Y.unop (M.map f x)) =
      bigSectionsRestrict N ((Over.map g).map (T.map f.unop))
        (changeBase X.unop (a X.unop x))
    refine (congrArg (changeBase Y.unop) (ha f.unop hf x)).trans ?_
    generalize a X.unop x = s
    simp only [changeBase, sectionsLinearEquiv_apply]
    suffices ∀ {A B : Scheme.{0}} (u : A ⟶ U) (v : B ⟶ U)
        (p : A ⟶ U) (q : B ⟶ U) (i : u = p) (j : v = q)
        (z : Over.mk u ⟶ Over.mk v) (t : Over.mk p ⟶ Over.mk q) (_ : z.left = t.left)
        (s : Γ((pullback v).obj N, ⊤)),
        ((pullbackCongr i).hom.app N).app ⊤ (bigSectionsRestrict N z s) =
          bigSectionsRestrict N t (((pullbackCongr j).hom.app N).app ⊤ s) by
      exact this _ _ _ _ (w Y.unop).symm (w X.unop).symm _ _ rfl s
    rintro A B u v _ _ rfl rfl z t he s
    obtain rfl := Over.OverMorphism.ext he
    rfl
  obtain ⟨d, hd⟩ := chartBigFunctional g N
  obtain ⟨e, he⟩ := chartModuleHomTransport T.op M (PresheafOfModules.unit R) P Q
    (fun X => r X.unop) b (fun X => (r X.unop).toAddEquiv) hn
    (fun f c => hr f.unop c)
    (fun X c x => by
      refine Eq.trans ?_ (ModuleCat.restrictScalars.smul_def
        ((Scheme.bigRingCatSheafPullback g).hom.app (T.op.obj X)).hom
        (M := N.bigPresheaf.obj ((Over.map g).op.obj (T.op.obj X)))
        (r X.unop c) (b X x)).symm
      rw [Scheme.bigRingCatSheafPullback_hom_app]
      change changeBase X.unop (a X.unop (c • x)) = r X.unop c • changeBase X.unop (a X.unop x)
      rw [sa]
      exact (changeBase X.unop).map_smul _ _)
    (fun X c x => map_mul (r X.unop) c x)
  refine ⟨d.trans e, fun ℓ X s => (he (d ℓ) (op X) s).trans ?_⟩
  refine (hd ℓ (T.obj X) (changeBase X (a X s))).trans ?_
  simp only [changeBase, sectionsLinearEquiv_apply]
  rfl

end HodgeAtoms.Stack
