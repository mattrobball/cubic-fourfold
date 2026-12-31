module

public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.exists_unique_generic

public noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Exact `ExistsUnique` wrapper around `exists_unique_of_lift_eq` parameterized over an opaque
target pseudofunctor `B'` equal to `π.comp B` and an opaque base map `baseObj` equal to `π.obj`,
so the concrete node proof avoids unfolding `B'` or `baseObj` in the kernel. -/
theorem existsUnique_of_lift_eq_exact
    {K K' : Type 1} [Bicategory.{0, 0} K] [Bicategory.{0, 0} K']
    (π : K' ⥤ᵖ K)
    (A : K' ⥤ᵖ Cat.{0, 1}) (A' : K ⥤ᵖ Cat.{0, 1}) (B : K ⥤ᵖ Cat.{0, 1})
    (B' : K' ⥤ᵖ Cat.{0, 1}) (hB' : B' = π.comp B)
    (F : K ⥤ᵖ Cat.{1, 1}) (W : B.comp catULift.{1} ⟶ F)
    (ord : (A'.comp catULift.{1}) ⟶ F)
    (ha : (π.comp B).comp catULift.{1} = π.comp (B.comp catULift.{1}))
    (reassoc : B'.comp catULift.{1} ⟶ π.comp (B.comp catULift.{1}))
    (hreassoc : HEq reassoc (eqToHom ha))
    (d₀ : A ⟶ B')
    (baseObj : K' → K) (hbaseObj : ∀ a, baseObj a = π.obj a)
    (tr : ∀ a : K', (A.comp catULift.{1}).obj a → (A'.comp catULift.{1}).obj (π.obj a))
    (R : ∀ T : K, B.obj T ⥤ F.obj T)
    (hRobj : ∀ T : K, ∀ {X Y : B.obj T}, (R T).obj X = (R T).obj Y → X = Y)
    (hRmap : ∀ T : K, ∀ {X Y : B.obj T} (f g : X ⟶ Y),
      (R T).map f = (R T).map g → f = g)
    (hWapp : ∀ T : K, (W.app T).toFunctor =
      (ULiftHom.down : ULiftHom.{1} (B.obj T) ⥤ B.obj T) ⋙ R T)
    (hRnat : ∀ {T₁ T₂ : K} (g : T₁ ⟶ T₂) (z : B.obj T₁),
      (F.map g).toFunctor.obj ((R T₁).obj z) =
        (R T₂).obj ((B.map g).toFunctor.obj z))
    (hWnat : ∀ {T₁ T₂ : K} (g : T₁ ⟶ T₂) (z : B.obj T₁),
      (W.naturality g).hom.toNatTrans.app (ULiftHom.objUp.{1, 1} z) ≍
        𝟙 ((R T₂).obj ((B.map g).toFunctor.obj z)))
    (hApp₀ : ∀ a : K',
      ((ULiftHom.down : ULiftHom.{1} (A.obj a) ⥤ A.obj a) ⋙ (d₀.app a).toFunctor ⋙
        (ULiftHom.up : B'.obj a ⥤ ULiftHom.{1} (B'.obj a)) ⋙
        (eqToHom (congrArg (fun P : K' ⥤ᵖ Cat.{0, 1} => (P.comp catULift.{1}).obj a) hB')).toFunctor ⋙
        (W.app (π.obj a)).toFunctor) ≍ (ord.app (π.obj a)).toFunctor)
    (hNat₀ : ∀ {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
      (R (π.obj b)).map ((eqToHom (congrArg (fun P : K' ⥤ᵖ Cat.{0, 1} => P.obj b) hB')).toFunctor.map
          ((d₀.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{1, 1} ξ))) ≍
        (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ)) :
    ∃! d : A ⟶ B',
      let lifted := liftStrongTrans.{1} d ≫ reassoc ≫ π.whiskerLeft W
      (∀ a, (lifted.app a).toFunctor ≍ (ord.app (baseObj a)).toFunctor) ∧
      ∀ {a b} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
        (lifted.naturality f).hom.toNatTrans.app ξ ≍
          (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ) := by
  subst hB'
  obtain rfl : reassoc = eqToHom ha := eq_of_heq hreassoc
  have hApp₀' : ∀ a : K',
      ((ULiftHom.down : ULiftHom.{1} (A.obj a) ⥤ A.obj a) ⋙ (d₀.app a).toFunctor ⋙
        (ULiftHom.up : B.obj (π.obj a) ⥤ ULiftHom.{1} (B.obj (π.obj a))) ⋙
        (W.app (π.obj a)).toFunctor) ≍ (ord.app (π.obj a)).toFunctor := by
    intro a
    have h := hApp₀ a
    rw [eqToHom_refl] at h
    exact (heq_of_eq (congrArg
      (fun G => ULiftHom.down ⋙ (d₀.app a).toFunctor ⋙ ULiftHom.up ⋙ G)
      (Functor.id_comp (W.app (π.obj a)).toFunctor).symm)).trans h
  have hNat₀' : ∀ {a b : K'} (f : a ⟶ b) (ξ : (A.comp catULift.{1}).obj a),
      (R (π.obj b)).map ((d₀.naturality f).hom.toNatTrans.app
          (ULiftHom.objDown.{1, 1} ξ)) ≍
        (ord.naturality (π.map f)).hom.toNatTrans.app (tr a ξ) := by
    intro a b f ξ
    simpa [eqToHom_refl] using hNat₀ f ξ
  obtain ⟨happ, hnat, huniq⟩ :=
    exists_unique_of_lift_eq π A A' B F W ord ha d₀ baseObj hbaseObj tr R
      hRobj hRmap hWapp hRnat hWnat hApp₀' hNat₀'
  exact ⟨d₀, ⟨happ, hnat⟩, fun d hd => huniq d hd.1 hd.2⟩

end HodgeAtoms.Stack
