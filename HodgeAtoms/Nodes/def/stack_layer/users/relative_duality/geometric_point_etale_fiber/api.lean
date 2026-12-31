module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
import all HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_point_etale_fiber_map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_point_etale_fiber_value_ext
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.points.map

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- The value of the geometric-point lift functor at a chart is its categorical-pullback
value. -/
theorem geometricPointEtaleFiber_obj_eq {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (geometricPointEtaleFiber x).obj V = geometricPointEtaleFiberValue x V := by
  rfl

/-- The point of a chart determined by a lift of a geometric point maps under a chart
morphism to the point determined by the image lift. -/
theorem geometricPointEtaleFiber_pointsMap {X : StackInGroupoids.{u}}
    (x : GeometricPoint X) {W V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (f : W ⟶ V) (z : (geometricPointEtaleFiber x.point).obj W) :
    Points.map (EtaleSiteHom.φ f).hom
        (Points.mk ⟨Spec (CommRingCat.of x.K),
          ⟨CommRingCat.of x.K, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (cast (geometricPointEtaleFiber_obj_eq x.point W) z).snd.down.as⟩) =
      Points.mk ⟨Spec (CommRingCat.of x.K),
        ⟨CommRingCat.of x.K, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (cast (geometricPointEtaleFiber_obj_eq x.point V)
          ((geometricPointEtaleFiber x.point).map f z)).snd.down.as⟩ := by
  have hsnd : ∀ z₀ : geometricPointEtaleFiberValue x.point W,
      (geometricPointEtaleFiberMap x.point f z₀).snd.down.as =
        (EtaleSiteHom.φ f).hom.app (op (Spec (CommRingCat.of x.K))) z₀.snd.down.as := by
    intro z₀
    cases z₀ with
    | mk a b e =>
      cases a
      cases b
      simp [geometricPointEtaleFiberMap,
        CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.transform,
        CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback,
        CategoryTheory.Limits.CategoricalPullback.toCatCommSqOver,
        CategoryTheory.CatCommSq.iso]
      rfl
  have hmap : cast (geometricPointEtaleFiber_obj_eq x.point V)
        ((geometricPointEtaleFiber x.point).map f z) =
      geometricPointEtaleFiberMap x.point f
        (cast (geometricPointEtaleFiber_obj_eq x.point W) z) := by
    rfl
  rw [Points.map_mk, hmap, hsnd]


/-- The fibre isomorphism from an isomorphism of values at the identity, by postcomposing
the third component. -/
noncomputable def fiberIsoOfValIso {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x y : StackInGroupoids.Hom (schemeStack T) X)
    (e : ((x.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
      ((y.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) :
    geometricPointEtaleFiber x ≅ geometricPointEtaleFiber y := by
  classical
  have hleft : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (w : geometricPointEtaleFiberValue y V),
      (⟨w.fst, w.snd, e.symm ≪≫ (e ≪≫ w.iso)⟩ :
        geometricPointEtaleFiberValue y V) = w := by
    intro V w
    cases w with | mk aa bb ee =>
    cases aa
    dsimp [geometricPointEtaleFiberValue] at ee ⊢
    congr 1
    apply Iso.ext
    simp
  have hright : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (w : geometricPointEtaleFiberValue x V),
      (⟨w.fst, w.snd, e ≪≫ (e.symm ≪≫ w.iso)⟩ :
        geometricPointEtaleFiberValue x V) = w := by
    intro V w
    cases w with | mk aa bb ee =>
    cases aa
    dsimp [geometricPointEtaleFiberValue] at ee ⊢
    congr 1
    apply Iso.ext
    simp
  have hnat : ∀ {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : V ⟶ W)
      (w : geometricPointEtaleFiberValue x V),
      (⟨(geometricPointEtaleFiberMap x f w).fst,
          (geometricPointEtaleFiberMap x f w).snd,
          e.symm ≪≫ (geometricPointEtaleFiberMap x f w).iso⟩ :
          geometricPointEtaleFiberValue y W) =
        geometricPointEtaleFiberMap y f
          (⟨w.fst, w.snd, e.symm ≪≫ w.iso⟩ : geometricPointEtaleFiberValue y V) := by
    intro V W f w
    cases w with | mk aa bb ee =>
    cases aa
    dsimp [geometricPointEtaleFiberValue] at ee ⊢
    refine geometricPointEtaleFiberValue_ext ?_ ?_
    · simp only [geometricPointEtaleFiberMap_snd]
    · simp only [geometricPointEtaleFiberMap_iso_hom, Iso.trans_hom, Iso.symm_hom,
        Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans]
  rw [geometricPointEtaleFiber_eq_functor x, geometricPointEtaleFiber_eq_functor y]
  exact NatIso.ofComponents (fun V => {
      hom := TypeCat.ofHom (fun z => (⟨z.fst, z.snd, e.symm ≪≫ z.iso⟩ :
        geometricPointEtaleFiberValue y V))
      inv := TypeCat.ofHom (fun z => (⟨z.fst, z.snd, e ≪≫ z.iso⟩ :
        geometricPointEtaleFiberValue x V))
      hom_inv_id := by
        apply ConcreteCategory.hom_ext
        intro z
        exact hright V z
      inv_hom_id := by
        apply ConcreteCategory.hom_ext
        intro z
        exact hleft V z }) (by
      intro V W f
      apply ConcreteCategory.hom_ext
      intro z
      exact hnat f z)

/-- The fibre isomorphism from a value isomorphism preserves second components (read through
the identification of fibre objects with values). -/
theorem fiberIsoOfValIso_snd {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x y : StackInGroupoids.Hom (schemeStack T) X)
    (e : ((x.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
      ((y.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (w : geometricPointEtaleFiberValue x V) :
    ((⇑(@eqToHom (Type (u + 1)) _ _ _ (geometricPointEtaleFiber_obj_eq y V))
      ((fiberIsoOfValIso x y e).hom.app V
        (⇑(@eqToHom (Type (u + 1)) _ _ _ (geometricPointEtaleFiber_obj_eq x V).symm) w))).snd =
      w.snd) := by
  cases w with | mk aa bb ee =>
  cases aa
  exact rfl

/-- The fibre isomorphism from a value isomorphism postcomposes third components (read
through the identification of fibre objects with values). -/
theorem fiberIsoOfValIso_iso_hom {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x y : StackInGroupoids.Hom (schemeStack T) X)
    (e : ((x.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
      ((y.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (w : geometricPointEtaleFiberValue x V)
    (hsnd : ((⇑(@eqToHom (Type (u + 1)) _ _ _ (geometricPointEtaleFiber_obj_eq y V))
      ((fiberIsoOfValIso x y e).hom.app V
        (⇑(@eqToHom (Type (u + 1)) _ _ _ (geometricPointEtaleFiber_obj_eq x V).symm) w))).snd =
      w.snd)) :
    (((⇑(@eqToHom (Type (u + 1)) _ _ _ (geometricPointEtaleFiber_obj_eq y V))
      ((fiberIsoOfValIso x y e).hom.app V
        (⇑(@eqToHom (Type (u + 1)) _ _ _ (geometricPointEtaleFiber_obj_eq x V).symm) w))).iso.hom ≫
      (V.v.app ⟨op T⟩).toFunctor.map (eqToHom hsnd)) =
      e.symm.hom ≫ w.iso.hom) := by
  cases w with | mk aa bb ee =>
  cases aa
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id,
    Iso.trans_hom]
  exact rfl

end HodgeAtoms.Stack
