module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientZeroSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionIsos
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAssoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAssocMk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionChain

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones CategoricalPullback
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

/-- The unit-restriction square on variables: `F, F'` the fibre inclusions over `T` and `T'`,
`u` the restriction of fibres, `R` the restriction of the slice quotient, `ι, ι'` the unit
comparisons of the action and `κ, κ'` those of scaling, `σ1, σ'` the comparisons between
acting on an included object and including the scaled object. -/
private lemma unitRestrict_generic {Q Q' Z Z' B' : Cat} {Rg : Type*}
    (F : Q ⥤ Z) (F' : Q' ⥤ Z') (u : Z ⥤ Z') (R : Q ⥤ Q')
    (M1 : Z ⥤ Z) (P1 : Q ⥤ Q) (n : Rg → Z' ⥤ B') (act : B' ⥤ Z') (P' : Rg → Q' ⥤ Q')
    {c₁ c₂ : Rg} (ι : 𝟭 Z ≅ M1) (κ : 𝟭 Q ≅ P1) (ι' : 𝟭 Z' ≅ (n c₁ ⋙ act)) (κ' : 𝟭 Q' ≅ P' c₁)
    (σ1 : ∀ x, M1.obj (F.obj x) ≅ F.obj (P1.obj x))
    (σ' : ∀ c y, ((n c ⋙ act)).obj (F'.obj y) ≅ F'.obj ((P' c).obj y))
    (x : Q) (hp : u.obj (F.obj x) = F'.obj (R.obj x))
    (hp1 : u.obj (F.obj (P1.obj x)) = F'.obj (R.obj (P1.obj x)))
    (pull : ((n c₂ ⋙ act)).obj (u.obj (F.obj x)) ⟶ u.obj (M1.obj (F.obj x)))
    (ρ : (P' c₂).obj (R.obj x) ⟶ R.obj (P1.obj x))
    (hpull : pull = ((n c₂ ⋙ act)).map (eqToHom hp) ≫ (σ' c₂ (R.obj x)).hom ≫ F'.map ρ ≫
      eqToHom hp1.symm ≫ u.map (σ1 x).inv)
    (hι : ι.hom.app (F.obj x) = F.map (κ.hom.app x) ≫ (σ1 x).inv)
    (hι' : ∀ y, ι'.hom.app (F'.obj y) = F'.map (κ'.hom.app y) ≫ (σ' c₁ y).inv)
    (hc : c₁ = c₂)
    (hQ : κ'.hom.app (R.obj x) ≫ eqToHom (congrArg (fun c => (P' c).obj (R.obj x)) hc) ≫ ρ =
      R.map (κ.hom.app x))
    (hmap : u.map (F.map (κ.hom.app x)) =
      eqToHom hp ≫ F'.map (R.map (κ.hom.app x)) ≫ eqToHom hp1.symm) :
    ι'.hom.app (u.obj (F.obj x)) ≫
      eqToHom (congrArg (fun c => ((n c ⋙ act)).obj (u.obj (F.obj x))) hc) ≫ pull =
      u.map (ι.hom.app (F.obj x)) := by
  subst hc
  have hn := ι'.hom.naturality (eqToHom hp)
  simp only [Functor.id_map] at hn
  simp only [eqToHom_refl, Category.id_comp] at hQ ⊢
  rw [hpull, hι, u.map_comp, hmap, ← Category.assoc (ι'.hom.app _), ← hn, hι']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← F'.map_comp_assoc, hQ]

/-- The unit-restriction clause for an abstract action, unit comparison and restriction
comparison over a scheme `X`, given a fibre presentation by a pseudofunctor `QP` on `Over X`:
fibre inclusions `F T g` (every fibre object included, compatible with restriction on objects
`hp` and on morphisms `hmap`), scaling functors `P U c` with unit comparisons `κ`, comparisons
`σ` between acting and scaling, restriction components `ρ`, and the component formulas
`hunit`, `hpull`, `hQ`. The pseudofunctor `QP` and the scaling `P` are parameters, so that
instantiating them is a plain substitution. -/
private lemma unitRestrict_cones {S₀ X : Scheme.{0}} (Xs Zs : StackInGroupoids.{0})
    (πZ : StackInGroupoids.Hom Zs Xs) (πX : StackInGroupoids.Hom Xs (schemeStack S₀))
    (action : actionDomain Xs Zs πZ πX ⟶ Zs.toSchPseudofunctor)
    (unitIso : ∀ T : Scheme.{0}, 𝟭 (Zs.toSchPseudofunctor.obj ⟨op T⟩) ≅
      scalarSectionOnTest πZ πX T 1 ⋙ (action.app ⟨op T⟩).toFunctor)
    (restrictSection : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
      (Zs.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙ scalarSectionOnTest πZ πX T' (f.appTop s) ≅
        scalarSectionOnTest πZ πX T s ⋙ ((actionDomain Xs Zs πZ πX).map f.op.toLoc).toFunctor)
    (QP : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (F : ∀ (T : Scheme.{0}) (g : T ⟶ X), QP.obj ⟨op (Over.mk g)⟩ ⥤ Zs.toSchPseudofunctor.obj ⟨op T⟩)
    (hsurj : ∀ {T : Scheme.{0}} (z : Zs.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (g : T ⟶ X) (x : QP.obj ⟨op (Over.mk g)⟩), z = (F T g).obj x)
    (P : ∀ (U : Over X), Γ(U.left, ⊤) → (QP.obj ⟨op U⟩ ⥤ QP.obj ⟨op U⟩))
    (κ : ∀ (T : Scheme.{0}) (g : T ⟶ X), 𝟭 (QP.obj ⟨op (Over.mk g)⟩) ≅ P (Over.mk g) (1 : Γ(T, ⊤)))
    (σ : ∀ (T : Scheme.{0}) (c : Γ(T, ⊤)) (g : T ⟶ X) (x : QP.obj ⟨op (Over.mk g)⟩),
      (scalarSectionOnTest πZ πX T c ⋙ (action.app ⟨op T⟩).toFunctor).obj ((F T g).obj x) ≅
        (F T g).obj ((P (Over.mk g) c).obj x))
    (ρ : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X) (r : Γ(T, ⊤)) (x : QP.obj ⟨op (Over.mk g)⟩),
      (P (Over.mk (f ≫ g)) (f.appTop r : Γ(T', ⊤))).obj
          ((QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x) ⟶
        (QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj
          ((P (Over.mk g) (r : Γ(T, ⊤))).obj x))
    (hp : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X) (x : QP.obj ⟨op (Over.mk g)⟩),
      (Zs.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((F T g).obj x) =
        (F T' (f ≫ g)).obj
          ((QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x))
    (hmap : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X) {x₁ x₂ : QP.obj ⟨op (Over.mk g)⟩}
      (u : x₁ ⟶ x₂),
      (Zs.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((F T g).map u) =
        eqToHom (hp f g x₁) ≫
        (F T' (f ≫ g)).map
          ((QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.map u) ≫
        eqToHom (hp f g x₂).symm)
    (hunit : ∀ (T : Scheme.{0}) (g : T ⟶ X) (x : QP.obj ⟨op (Over.mk g)⟩),
      (unitIso T).hom.app ((F T g).obj x) =
        (F T g).map ((κ T g).hom.app x) ≫ (σ T 1 g x).inv)
    (hpull : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (r : Γ(T, ⊤)) (g : T ⟶ X)
      (x : QP.obj ⟨op (Over.mk g)⟩),
      scalarActionPullbackAt πZ πX action f r (restrictSection f r) ((F T g).obj x) =
        (scalarSectionOnTest πZ πX T' (f.appTop r) ⋙
            (action.app ⟨op T'⟩).toFunctor).map (eqToHom (hp f g x)) ≫
        (σ T' (f.appTop r) (f ≫ g)
          ((QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x)).hom ≫
        (F T' (f ≫ g)).map (ρ f g r x) ≫
        eqToHom (hp f g ((P (Over.mk g) r).obj x)).symm ≫
        (Zs.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((σ T r g x).inv))
    (hQ : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X) (x : QP.obj ⟨op (Over.mk g)⟩),
      (κ T' (f ≫ g)).hom.app
          ((QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x) ≫
        eqToHom (congrArg (fun c : Γ(T', ⊤) => (P (Over.mk (f ≫ g)) c).obj
          ((QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x))
          (map_one f.appTop.hom).symm) ≫ ρ f g 1 x =
      (QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.map
        ((κ T g).hom.app x)) :
    coherentUnitRestrict Xs Zs πZ πX action unitIso (fun f s => restrictSection f s) := by
  intro T T' f z
  obtain ⟨g, x, rfl⟩ := hsurj z
  exact unitRestrict_generic (F T g) (F T' (f ≫ g)) (Zs.toSchPseudofunctor.map f.op.toLoc).toFunctor
    (QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor _
    (P (Over.mk g) 1) (scalarSectionOnTest πZ πX T') (action.app ⟨op T'⟩).toFunctor
    (P (Over.mk (f ≫ g))) (unitIso T) (κ T g) (unitIso T') (κ T' (f ≫ g)) (σ T 1 g)
    (fun c => σ T' c (f ≫ g)) x (hp f g x) (hp f g ((P (Over.mk g) 1).obj x)) _ (ρ f g 1 x)
    (hpull f 1 g x) (hunit T g x) (hunit T' (f ≫ g)) (map_one f.appTop.hom).symm (hQ f g x)
    (hmap f g ((κ T g).hom.app x))

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

lemma quotient_coh_unitRestrict :
    coherentUnitRestrict (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))
      S.actionTrans S.quotientUnitIso (fun f s => restrictSectionOfStackOver S.Z f s) :=
  @unitRestrict_cones X X (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X)) S.actionTrans
    S.quotientUnitIso (@restrictSectionOfStackOver X S.Z) S.Q S.fibT (@fibT_exists X S) S.scaleQ
    S.scaleQUnitIsoT S.scalarIsoT (@restrictT X S) (@pull_obj_fibT X S) (@pull_map_fibT X S)
    S.unitHom_app_fibT (@pullAt_fibT X S) (@scaleQ_unit_restrict_T X S)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
