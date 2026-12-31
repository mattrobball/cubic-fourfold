module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarExtensionData
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory.Pseudofunctor.CoGrothendieck
set_option backward.isDefEq.respectTransparency false in
theorem scalarExtensionData_of_factor {U : Scheme.{0}} {Z : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom Z (schemeStack U)}
    {D : Type*} [Category* D] {P : Z.toSchPseudofunctor.CoGrothendieck ⥤ D}
    (R : ∀ x y : Z.toSchPseudofunctor.CoGrothendieck,
      (x.base ⟶ y.base) → Γ(x.base, ⊤) → (P.obj x ⟶ P.obj y) → Prop)
    (arr : ∀ {x y : Z.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y), R x y f.base 1 (P.map f))
    (comp : ∀ {x y z : Z.toSchPseudofunctor.CoGrothendieck}
      {p : x.base ⟶ y.base} {q : y.base ⟶ z.base}
      {s : Γ(x.base, ⊤)} {t : Γ(y.base, ⊤)}
      {u : P.obj x ⟶ P.obj y} {v : P.obj y ⟶ P.obj z},
      R x y p s u → R y z q t v → R x z (p ≫ q) (p.appTop t * s) (u ≫ v))
    (obj : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
    ∃ (y : Z.toSchPseudofunctor.obj ⟨op x.base⟩)
      (_ : (π.app ⟨op x.base⟩).toFunctor.obj y ⟶ (π.app ⟨op x.base⟩).toFunctor.obj x.fiber)
      (u : P.obj x ⟶ P.obj ⟨x.base, y⟩),
      R x ⟨x.base, y⟩ (𝟙 x.base) s u)
    (fac : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck)
      (y : Z.toSchPseudofunctor.obj ⟨op x.base⟩) (s : Γ(x.base, ⊤))
      (u : P.obj x ⟶ P.obj ⟨x.base, y⟩),
      R x ⟨x.base, y⟩ (𝟙 x.base) s u →
      ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (p : x.base ⟶ z.base)
        (v : P.obj x ⟶ P.obj z),
        R x z p s v →
        ∃! f : (⟨x.base, y⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ z,
          f.base = p ∧ u ≫ P.map f = v)
    (L : ∀ z : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor,
      (∀ x, P.obj x ⟶ P.obj ((Pseudofunctor.CoGrothendieck.map (π ≫ z)).obj x)) → Prop)
    (zer : ∃ (z : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      (_ : z ≫ π ≅ 𝟙 (schemeStack U).toSchPseudofunctor),
    let F := Pseudofunctor.CoGrothendieck.map (π ≫ z)
    ∃ v : ∀ x, P.obj x ⟶ P.obj (F.obj x),
      (∀ x, R x (F.obj x) (𝟙 x.base) 0 (v x)) ∧ L z v ∧
      ∀ {x y} (f : x ⟶ y), P.map f ≫ v y =
        v x ≫ P.map (F.map f)) :
    ∃ E : ScalarExtensionData Z π P, (∀ x s,
      R x ⟨x.base, E.m x s⟩ (𝟙 x.base) s (E.unit x s)) ∧ L E.zeroSec (fun x => E.unit x 0 ≫ P.map (E.o x)) := by
  choose m πm unit hu using obj
  have hi (x : Z.toSchPseudofunctor.CoGrothendieck) :
      R x x (𝟙 x.base) 1 (𝟙 (P.obj x)) := by
    have hi : P.map (𝟙 x) = 𝟙 (P.obj x) := P.map_id x
    rw [← hi]
    exact arr (𝟙 x)
  have ext (x : Z.toSchPseudofunctor.CoGrothendieck)
      (y : Z.toSchPseudofunctor.obj ⟨op x.base⟩) (s : Γ(x.base, ⊤))
      (u : P.obj x ⟶ P.obj ⟨x.base, y⟩)
      (h : R x ⟨x.base, y⟩ (𝟙 x.base) s u)
      {z : Z.toSchPseudofunctor.CoGrothendieck}
      {f g : (⟨x.base, y⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ z}
      (hb : f.base = g.base)
      (he : u ≫ P.map f = u ≫ P.map g) :
      f = g := by
    have w := comp h (arr g)
    rw [Category.id_comp, map_one, one_mul] at w
    exact (fac x y s u h z _ _ w).unique ⟨hb, he⟩ ⟨rfl, rfl⟩
  have liftMap (x y : Z.toSchPseudofunctor.CoGrothendieck) (k : x ⟶ y)
      (s : Γ(y.base, ⊤)) (t : Γ(x.base, ⊤)) (ht : k.base.appTop s = t) :
      ∃ f : (⟨x.base, m x t⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨y.base, m y s⟩,
        f.base = k.base ∧ unit x t ≫ P.map f =
          P.map k ≫ unit y s := by
    apply (fac x _ _ _ (hu x t) _ _ _ ?_).exists
    have H := comp (arr k) (hu y s)
    rwa [Category.comp_id, mul_one, ht] at H
  choose F hF hFn using liftMap
  have liftOne (x : Z.toSchPseudofunctor.CoGrothendieck) :
      ∃ f : x ⟶ (⟨x.base, m x 1⟩ : Z.toSchPseudofunctor.CoGrothendieck),
        f.base = 𝟙 x.base ∧ P.map f = unit x 1 := by
    obtain ⟨f, hb, hf⟩ := (fac x x.fiber 1 _ (hi x) _ _ _ (hu x 1)).exists
    exact ⟨f, hb, (Category.id_comp _).symm.trans hf⟩
  choose one ho hom using liftOne
  have liftMul (x : Z.toSchPseudofunctor.CoGrothendieck) (s t : Γ(x.base, ⊤)) :
      ∃ f : (⟨x.base, m x (s*t)⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶
          ⟨x.base, m ⟨x.base, m x t⟩ s⟩, f.base = 𝟙 x.base ∧
        unit x (s*t) ≫ P.map f =
          unit x t ≫ unit ⟨x.base, m x t⟩ s := by
    apply (fac x _ _ _ (hu x (s*t)) _ _ _ ?_).exists
    have H := comp (hu x t) (hu ⟨x.base, m x t⟩ s)
    rwa [Category.id_comp, Scheme.Hom.id_appTop] at H
  choose mul hm hμ using liftMul
  obtain ⟨z, hz, v, hv, hL, hn⟩ := zer
  have liftZero := fun x => (fac x _ _ _ (hu x 0) _ _ _ (hv x)).exists
  choose zero hz' hzero using liftZero
  let E : ScalarExtensionData Z π P := {
    zeroSec := z, zeroOver := hz, m := m, πm := πm,
    M := fun {x y} => F x y, M_base := fun {x y} => hF x y,
    u := one, u_base := ho, o := zero, o_base := hz', «μ» := mul, μ_base := hm,
    unit := unit, ext := fun x s => @ext x _ s _ (hu x s),
    faithful := by
      intro x y f g h e
      apply ext x x.fiber 1 _ (hi x) h
      rw [Category.id_comp, Category.id_comp]
      exact e
    nat := fun {x y} => hFn x y, one := hom, mul := hμ
    zero := by
      intro x y k
      have w := hn k
      rw [← hzero x, ← hzero y, Category.assoc (unit x 0)] at w
      exact w }
  refine ⟨E, hu, ?_⟩
  change L z (fun x => unit x 0 ≫ P.map (zero x))
  rwa [show (fun x => unit x 0 ≫ P.map (zero x)) = v from funext hzero]

end HodgeAtoms.Stack.CotangentLocal
