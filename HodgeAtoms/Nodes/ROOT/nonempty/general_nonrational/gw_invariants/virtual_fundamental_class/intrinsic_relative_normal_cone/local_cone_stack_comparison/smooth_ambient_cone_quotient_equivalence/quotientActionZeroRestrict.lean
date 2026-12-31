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

/-- The zero-restriction square on variables: `F, F'` the fibre inclusions over `T` and `T'`,
`u` the restriction of fibres, `R` the restriction of the slice quotient, `ι, ι'` the zero
comparisons of the action, `σ0, σ'` the comparisons between acting on an included object and
including the scaled object, `ζ, ζ'` the zero comparisons of scaling, `pinv` the restriction of
the zero object, `ν` the naturality cell of the zero section. -/
private lemma zeroRestrict_generic {Q Q' Z Z' B' : Cat} {Rg : Type*}
    (F : Q ⥤ Z) (F' : Q' ⥤ Z') (u : Z ⥤ Z') (R : Q ⥤ Q')
    (M0 W : Z ⥤ Z) (P0 : Q ⥤ Q) (n : Rg → Z' ⥤ B') (act : B' ⥤ Z') (P' : Rg → Q' ⥤ Q')
    (W' : Z' ⥤ Z') {c₁ c₂ : Rg} (ι : M0 ⟶ W) (ι' : n c₁ ⋙ act ⟶ W')
    (x : Q) (zq : Q) (zq' : Q')
    (σ0 : M0.obj (F.obj x) ≅ F.obj (P0.obj x))
    (σ' : ∀ c, (n c ⋙ act).obj (F'.obj (R.obj x)) ≅ F'.obj ((P' c).obj (R.obj x)))
    (ζ : P0.obj x ⟶ zq) (ζ' : (P' c₁).obj (R.obj x) ⟶ zq') (pinv : zq' ⟶ R.obj zq)
    (ρ : (P' c₂).obj (R.obj x) ⟶ R.obj (P0.obj x))
    (hp : u.obj (F.obj x) = F'.obj (R.obj x))
    (hp1 : u.obj (F.obj (P0.obj x)) = F'.obj (R.obj (P0.obj x)))
    (hpz : u.obj (F.obj zq) = F'.obj (R.obj zq))
    (hw : W.obj (F.obj x) = F.obj zq)
    (hw' : W'.obj (F'.obj (R.obj x)) = F'.obj zq')
    (pull : (n c₂ ⋙ act).obj (u.obj (F.obj x)) ⟶ u.obj (M0.obj (F.obj x)))
    (ν : W'.obj (u.obj (F.obj x)) ⟶ u.obj (W.obj (F.obj x)))
    (hpull : pull = (n c₂ ⋙ act).map (eqToHom hp) ≫ (σ' c₂).hom ≫ F'.map ρ ≫
      eqToHom hp1.symm ≫ u.map σ0.inv)
    (hι : ι.app (F.obj x) = σ0.hom ≫ F.map ζ ≫ eqToHom hw.symm)
    (hι' : ι'.app (F'.obj (R.obj x)) = (σ' c₁).hom ≫ F'.map ζ' ≫ eqToHom hw'.symm)
    (hν : eqToHom ((congrArg W'.obj hp).trans hw').symm ≫ ν =
      F'.map pinv ≫ eqToHom hpz.symm ≫ eqToHom (congrArg u.obj hw.symm))
    (hc : c₁ = c₂)
    (hQ : eqToHom (congrArg (fun c => (P' c).obj (R.obj x)) hc) ≫ ρ ≫ R.map ζ = ζ' ≫ pinv)
    (hmap : u.map (F.map ζ) = eqToHom hp1 ≫ F'.map (R.map ζ) ≫ eqToHom hpz.symm) :
    eqToHom (congrArg (fun c => (n c ⋙ act).obj (u.obj (F.obj x))) hc) ≫ pull ≫
        u.map (ι.app (F.obj x)) =
      ι'.app (u.obj (F.obj x)) ≫ ν := by
  subst hc
  simp only [eqToHom_refl, Category.id_comp] at hQ ⊢
  have hι2 : ι'.app (u.obj (F.obj x)) = (n c₁ ⋙ act).map (eqToHom hp) ≫
      ι'.app (F'.obj (R.obj x)) ≫ W'.map (eqToHom hp.symm) := by
    rw [← Category.assoc, ι'.naturality, Category.assoc, ← W'.map_comp, eqToHom_trans,
      eqToHom_refl, W'.map_id, Category.comp_id]
  have hν2 : ν = eqToHom ((congrArg W'.obj hp).trans hw') ≫ F'.map pinv ≫ eqToHom hpz.symm ≫
      eqToHom (congrArg u.obj hw.symm) := by
    rw [← hν]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [hpull, hι, hι2, hι', hν2]
  simp only [Category.assoc]
  rw [← u.map_comp, Iso.inv_hom_id_assoc, u.map_comp, hmap]
  simp only [Category.assoc, eqToHom_map, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  rw [← F'.map_comp_assoc, hQ, F'.map_comp_assoc]

/-- The zero-restriction clause for an abstract zero section, action, zero comparison and
restriction comparison over a scheme `X`, given a fibre presentation by a pseudofunctor `QP` on
`Over X`: fibre inclusions `F T g` (every fibre object included), scaling functors `P U c`, zero
objects `zq U` with zero comparisons `ζ` of scaling and restrictions `pinv`, comparisons `σ`
between acting and scaling, restriction components `ρ`, and the component formulas. The
pseudofunctor `QP`, the scaling `P` and the zero objects are parameters, so that instantiating
them is a plain substitution. -/
private lemma zeroRestrict_cones {S₀ X : Scheme.{0}} (Xs Zs : StackInGroupoids.{0})
    (πZ : StackInGroupoids.Hom Zs Xs) (πX : StackInGroupoids.Hom Xs (schemeStack S₀))
    (zeroSection : Xs.toSchPseudofunctor ⟶ Zs.toSchPseudofunctor)
    (action : actionDomain Xs Zs πZ πX ⟶ Zs.toSchPseudofunctor)
    (zeroIso : ∀ T : Scheme.{0}, scalarSectionOnTest πZ πX T 0 ⋙ (action.app ⟨op T⟩).toFunctor ≅
      (πZ.app ⟨op T⟩).toFunctor ⋙ (zeroSection.app ⟨op T⟩).toFunctor)
    (restrictSection : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
      (Zs.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙ scalarSectionOnTest πZ πX T' (f.appTop s) ≅
        scalarSectionOnTest πZ πX T s ⋙ ((actionDomain Xs Zs πZ πX).map f.op.toLoc).toFunctor)
    (QP : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (F : ∀ (T : Scheme.{0}) (g : T ⟶ X), QP.obj ⟨op (Over.mk g)⟩ ⥤ Zs.toSchPseudofunctor.obj ⟨op T⟩)
    (hsurj : ∀ {T : Scheme.{0}} (z : Zs.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (g : T ⟶ X) (x : QP.obj ⟨op (Over.mk g)⟩), z = (F T g).obj x)
    (P : ∀ (U : Over X), Γ(U.left, ⊤) → (QP.obj ⟨op U⟩ ⥤ QP.obj ⟨op U⟩))
    (zq : ∀ (U : Over X), QP.obj ⟨op U⟩)
    (ζ : ∀ (T : Scheme.{0}) (g : T ⟶ X) (x : QP.obj ⟨op (Over.mk g)⟩),
      (P (Over.mk g) (0 : Γ(T, ⊤))).obj x ⟶ zq (Over.mk g))
    (pinv : ∀ (T T' : Scheme.{0}) (f : T' ⟶ T) (g : T ⟶ X),
      zq (Over.mk (f ≫ g)) ⟶
        (QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj
          (zq (Over.mk g)))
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
    (hw : ∀ (T : Scheme.{0}) (g : T ⟶ X) (x : QP.obj ⟨op (Over.mk g)⟩),
      (zeroSection.app ⟨op T⟩).toFunctor.obj ((πZ.app ⟨op T⟩).toFunctor.obj ((F T g).obj x)) =
        (F T g).obj (zq (Over.mk g)))
    (hzero : ∀ (T : Scheme.{0}) (g : T ⟶ X) (x : QP.obj ⟨op (Over.mk g)⟩),
      (zeroIso T).hom.app ((F T g).obj x) =
        (σ T 0 g x).hom ≫ (F T g).map (ζ T g x) ≫ eqToHom (hw T g x).symm)
    (hnat : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X) (x : QP.obj ⟨op (Over.mk g)⟩)
      (hdom : (F T' (f ≫ g)).obj (zq (Over.mk (f ≫ g))) =
        ((πZ.app ⟨op T'⟩).toFunctor ⋙ (zeroSection.app ⟨op T'⟩).toFunctor).obj
          ((Zs.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((F T g).obj x)))
      (hcod : (Zs.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          ((F T g).obj (zq (Over.mk g))) =
        (Zs.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (((πZ.app ⟨op T⟩).toFunctor ⋙ (zeroSection.app ⟨op T⟩).toFunctor).obj
            ((F T g).obj x))),
      eqToHom hdom ≫ ((πZ ≫ zeroSection).naturality f.op.toLoc).hom.toNatTrans.app
          ((F T g).obj x) =
        (F T' (f ≫ g)).map (pinv T T' f g) ≫ eqToHom (hp f g (zq (Over.mk g))).symm ≫
          eqToHom hcod)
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
      eqToHom (congrArg (fun c : Γ(T', ⊤) => (P (Over.mk (f ≫ g)) c).obj
          ((QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x))
          (map_zero f.appTop.hom).symm) ≫ ρ f g 0 x ≫
        (QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.map
          (ζ T g x) =
      ζ T' (f ≫ g)
          ((QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x) ≫
        pinv T T' f g) :
    coherentZeroRestrict Xs Zs πZ πX zeroSection action zeroIso (fun f s => restrictSection f s) := by
  intro T T' f z
  obtain ⟨g, x, rfl⟩ := hsurj z
  exact zeroRestrict_generic (F T g) (F T' (f ≫ g)) (Zs.toSchPseudofunctor.map f.op.toLoc).toFunctor
    (QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor _ _
    (P (Over.mk g) 0) (scalarSectionOnTest πZ πX T') (action.app ⟨op T'⟩).toFunctor
    (P (Over.mk (f ≫ g))) _ (zeroIso T).hom (zeroIso T').hom x (zq (Over.mk g))
    (zq (Over.mk (f ≫ g))) (σ T 0 g x) (fun c => σ T' c (f ≫ g) _) (ζ T g x)
    (ζ T' (f ≫ g) _) (pinv T T' f g) (ρ f g 0 x) (hp f g x) (hp f g ((P (Over.mk g) 0).obj x))
    (hp f g (zq (Over.mk g))) (hw T g x) (hw T' (f ≫ g) _) _ _ (hpull f 0 g x) (hzero T g x)
    (hzero T' (f ≫ g) _) (hnat f g x _ _) (map_zero f.appTop.hom).symm (hQ f g x)
    (hmap f g (ζ T g x))

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-- The zero comparison of the quotient action respects restriction along every map of test
schemes. -/
lemma quotient_coh_zeroRestrict :
    coherentZeroRestrict (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))
      S.zeroSectionTrans S.actionTrans S.quotientZeroIso
      (fun f s => restrictSectionOfStackOver S.Z f s) :=
  @zeroRestrict_cones X X (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))
    S.zeroSectionTrans S.actionTrans S.quotientZeroIso (@restrictSectionOfStackOver X S.Z) S.Q
    S.fibT (@fibT_exists X S) S.scaleQ S.zeroQuotObj
    (fun _T g x => (S.scaleQZeroIso (Over.mk g)).hom.app x)
    (fun _T _T' f g => (S.zeroQuotObjPullIso (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)).inv)
    S.scalarIsoT (@restrictT X S) (@pull_obj_fibT X S) (@pull_map_fibT X S) S.zeroObj_fibT
    S.zeroHom_app_fibT (@zeroNat_fibT X S) (@pullAt_fibT X S) (@scaleQ_zero_restrict_T X S)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
