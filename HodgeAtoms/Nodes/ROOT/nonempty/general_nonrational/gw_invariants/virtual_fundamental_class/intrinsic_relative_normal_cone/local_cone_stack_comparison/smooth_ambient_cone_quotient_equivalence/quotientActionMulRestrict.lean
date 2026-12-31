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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_restriction_coherence

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones CategoricalPullback
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

/-- The multiplication-restriction square on variables: `F, F'` the fibre inclusions over `T` and
`T'`, `u` the restriction of fibres, `R` the restriction of the slice quotient, `M, N` acting by
a scalar over `T` and `T'`, `P, P'` scaling the slice quotient, `σ, σ'` the comparisons between
acting on an included object and including the scaled object, `μ, μ'` the multiplication
comparisons of scaling, `ρt, ρs, ρm` restriction components of scaling, `pull*` the restriction
comparisons of the action. -/
private lemma mulRestrict_generic {Q Q' Z Z' : Cat} {Rg Rg' : Type*}
    (F : Q ⥤ Z) (F' : Q' ⥤ Z') (u : Z ⥤ Z') (R : Q ⥤ Q')
    (M : Rg → Z ⥤ Z) (N : Rg' → Z' ⥤ Z') (P : Rg → Q ⥤ Q) (P' : Rg' → Q' ⥤ Q')
    (s t m : Rg) (s' t' : Rg') {c₁ c₂ : Rg'}
    (α' : N c₁ ⟶ N t' ⋙ N s') (μ : P m ≅ P t ⋙ P s) (μ' : P' c₁ ≅ P' t' ⋙ P' s')
    (σ : ∀ c y, (M c).obj (F.obj y) ≅ F.obj ((P c).obj y))
    (σ' : ∀ c y, (N c).obj (F'.obj y) ≅ F'.obj ((P' c).obj y))
    (x : Q)
    (ρt : (P' t').obj (R.obj x) ⟶ R.obj ((P t).obj x))
    (ρs : (P' s').obj (R.obj ((P t).obj x)) ⟶ R.obj ((P s).obj ((P t).obj x)))
    (ρm : (P' c₂).obj (R.obj x) ⟶ R.obj ((P m).obj x))
    (hp : u.obj (F.obj x) = F'.obj (R.obj x))
    (hpt : u.obj (F.obj ((P t).obj x)) = F'.obj (R.obj ((P t).obj x)))
    (hpst : u.obj (F.obj ((P s).obj ((P t).obj x))) = F'.obj (R.obj ((P s).obj ((P t).obj x))))
    (hpm : u.obj (F.obj ((P m).obj x)) = F'.obj (R.obj ((P m).obj x)))
    (a : (M m).obj (F.obj x) ⟶ (M t ⋙ M s).obj (F.obj x))
    (pullt : (N t').obj (u.obj (F.obj x)) ⟶ u.obj ((M t).obj (F.obj x)))
    (pulls : (N s').obj (u.obj ((M t).obj (F.obj x))) ⟶ u.obj ((M s).obj ((M t).obj (F.obj x))))
    (pulls' : (N s').obj (u.obj (F.obj ((P t).obj x))) ⟶ u.obj ((M s).obj (F.obj ((P t).obj x))))
    (pullm : (N c₂).obj (u.obj (F.obj x)) ⟶ u.obj ((M m).obj (F.obj x)))
    (hnat : pulls ≫ u.map ((M s).map (σ t x).hom) = (N s').map (u.map (σ t x).hom) ≫ pulls')
    (hpullt : pullt = (N t').map (eqToHom hp) ≫ (σ' t' (R.obj x)).hom ≫ F'.map ρt ≫
      eqToHom hpt.symm ≫ u.map (σ t x).inv)
    (hpulls' : pulls' = (N s').map (eqToHom hpt) ≫ (σ' s' (R.obj ((P t).obj x))).hom ≫
      F'.map ρs ≫ eqToHom hpst.symm ≫ u.map (σ s ((P t).obj x)).inv)
    (hpullm : pullm = (N c₂).map (eqToHom hp) ≫ (σ' c₂ (R.obj x)).hom ≫ F'.map ρm ≫
      eqToHom hpm.symm ≫ u.map (σ m x).inv)
    (ha : a = (σ m x).hom ≫ F.map (nestedApp μ x).hom ≫ (σ s ((P t).obj x)).inv ≫
      (M s).map (σ t x).inv ≫ (compObjIso (M t) (M s) (F.obj x)).hom)
    (hα' : α'.app (F'.obj (R.obj x)) = (σ' c₁ (R.obj x)).hom ≫
      F'.map (nestedApp μ' (R.obj x)).hom ≫ (σ' s' ((P' t').obj (R.obj x))).inv ≫
      (N s').map (σ' t' (R.obj x)).inv ≫ (compObjIso (N t') (N s') (F'.obj (R.obj x))).hom)
    (hσmap : (N s').map (F'.map ρt) = (σ' s' ((P' t').obj (R.obj x))).hom ≫
      F'.map ((P' s').map ρt) ≫ (σ' s' (R.obj ((P t).obj x))).inv)
    (hc : c₁ = c₂)
    (hQ : μ'.hom.app (R.obj x) ≫ (P' s').map ρt ≫ ρs =
      eqToHom (congrArg (fun c => (P' c).obj (R.obj x)) hc) ≫ ρm ≫ R.map (μ.hom.app x))
    (hmap : u.map (F.map (nestedApp μ x).hom) =
      eqToHom hpm ≫ F'.map (R.map (nestedApp μ x).hom) ≫ eqToHom hpst.symm) :
    α'.app (u.obj (F.obj x)) ≫ (N s').map pullt ≫ pulls =
      eqToHom (congrArg (fun c => (N c).obj (u.obj (F.obj x))) hc) ≫ pullm ≫ u.map a := by
  subst hc
  simp only [eqToHom_refl, Category.id_comp] at hQ ⊢
  have hpulls : pulls = (N s').map (u.map (σ t x).hom) ≫ pulls' ≫
      u.map ((M s).map (σ t x).inv) := by
    rw [← Category.assoc, ← hnat, Category.assoc, ← u.map_comp, ← (M s).map_comp,
      Iso.hom_inv_id, (M s).map_id, u.map_id, Category.comp_id]
  have hα2 : α'.app (u.obj (F.obj x)) = (N c₁).map (eqToHom hp) ≫
      α'.app (F'.obj (R.obj x)) ≫ (N t' ⋙ N s').map (eqToHom hp.symm) := by
    rw [← Category.assoc, α'.naturality, Category.assoc, ← Functor.map_comp, eqToHom_trans,
      eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]
  have hts : ∀ {W} (k : (N s').obj (u.obj (F.obj ((P t).obj x))) ⟶ W),
      (N s').map pullt ≫ (N s').map (u.map (σ t x).hom) ≫ k =
        (N s').map ((N t').map (eqToHom hp) ≫ (σ' t' (R.obj x)).hom ≫ F'.map ρt ≫
          eqToHom hpt.symm) ≫ k := by
    intro W k
    rw [← Category.assoc, ← Functor.map_comp, hpullt]
    simp only [Category.assoc]
    rw [← u.map_comp, Iso.inv_hom_id, u.map_id, Category.comp_id]
  have hsig : ∀ {W} (k : F'.obj (R.obj ((P s).obj ((P t).obj x))) ⟶ W),
      (σ' s' ((P' t').obj (R.obj x))).inv ≫ (N s').map (F'.map ρt) ≫
        (σ' s' (R.obj ((P t).obj x))).hom ≫ F'.map ρs ≫ k =
      F'.map ((P' s').map ρt) ≫ F'.map ρs ≫ k := by
    intro W k
    rw [hσmap]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [hα2, hα', hpulls]
  simp only [Category.assoc]
  rw [hts, compObjIso_hom_comp, hpulls', hpullm, ha]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc, eqToHom_map,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id_map_assoc, hmap]
  rw [hsig, nestedApp_hom, nestedApp_hom]
  simp only [← F'.map_comp_assoc]
  have hcid : (compObjIso (M t) (M s) (F.obj x)).hom = 𝟙 _ := by
    simpa using compObjIso_hom_comp (M t) (M s) (F.obj x) (𝟙 _)
  rw [hQ, hcid, u.map_id, Category.comp_id]

/-- The multiplication-restriction clause for an abstract action, multiplication comparison and
restriction comparison over a scheme `X`, given a fibre presentation by a pseudofunctor `QP` on
`Over X`: fibre inclusions `F T g` (every fibre object included), scaling functors `P U c` with
multiplication comparisons `μ`, comparisons `σ` between acting and scaling, restriction
components `ρ`, and the component formulas. `QP`, `P` and `μ` are parameters, so that
instantiating them is a plain substitution. -/
private lemma mulRestrict_cones {S₀ X : Scheme.{0}} (Xs Zs : StackInGroupoids.{0})
    (πZ : StackInGroupoids.Hom Zs Xs) (πX : StackInGroupoids.Hom Xs (schemeStack S₀))
    (action : actionDomain Xs Zs πZ πX ⟶ Zs.toSchPseudofunctor)
    (assocIso : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)),
      scalarSectionOnTest πZ πX T (s * t) ⋙ (action.app ⟨op T⟩).toFunctor ≅
        (scalarSectionOnTest πZ πX T t ⋙ (action.app ⟨op T⟩).toFunctor) ⋙
          (scalarSectionOnTest πZ πX T s ⋙ (action.app ⟨op T⟩).toFunctor))
    (restrictSection : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (s : Γ(T, ⊤)),
      (Zs.toSchPseudofunctor.map f.op.toLoc).toFunctor ⋙ scalarSectionOnTest πZ πX T' (f.appTop s) ≅
        scalarSectionOnTest πZ πX T s ⋙ ((actionDomain Xs Zs πZ πX).map f.op.toLoc).toFunctor)
    (QP : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (F : ∀ (T : Scheme.{0}) (g : T ⟶ X), QP.obj ⟨op (Over.mk g)⟩ ⥤ Zs.toSchPseudofunctor.obj ⟨op T⟩)
    (hsurj : ∀ {T : Scheme.{0}} (z : Zs.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (g : T ⟶ X) (x : QP.obj ⟨op (Over.mk g)⟩), z = (F T g).obj x)
    (P : ∀ (U : Over X), Γ(U.left, ⊤) → (QP.obj ⟨op U⟩ ⥤ QP.obj ⟨op U⟩))
    (μ : ∀ (U : Over X) (r t : Γ(U.left, ⊤)), P U (r * t) ≅ P U t ⋙ P U r)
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
    (hassoc : ∀ (T : Scheme.{0}) (r t : Γ(T, ⊤)) (g : T ⟶ X) (x : QP.obj ⟨op (Over.mk g)⟩),
      (assocIso T r t).hom.app ((F T g).obj x) =
        (σ T (r * t) g x).hom ≫
        (F T g).map (nestedApp (P := P (Over.mk g) (r * t : Γ(T, ⊤))) (μ (Over.mk g) r t) x).hom ≫
        (σ T r g ((P (Over.mk g) t).obj x)).inv ≫
        (scalarSectionOnTest πZ πX T r ⋙ (action.app ⟨op T⟩).toFunctor).map (σ T t g x).inv ≫
        (compObjIso (scalarSectionOnTest πZ πX T t ⋙ (action.app ⟨op T⟩).toFunctor)
          (scalarSectionOnTest πZ πX T r ⋙ (action.app ⟨op T⟩).toFunctor) ((F T g).obj x)).hom)
    (hscal : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)) (g : T ⟶ X) {x₁ x₂ : QP.obj ⟨op (Over.mk g)⟩}
      (u : x₁ ⟶ x₂),
      (scalarSectionOnTest πZ πX T r ⋙ (action.app ⟨op T⟩).toFunctor).map ((F T g).map u) =
        (σ T r g x₁).hom ≫ (F T g).map ((P (Over.mk g) r).map u) ≫ (σ T r g x₂).inv)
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
    (hQ : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X) (r t : Γ(T, ⊤))
      (x : QP.obj ⟨op (Over.mk g)⟩),
      (μ (Over.mk (f ≫ g)) (f.appTop r) (f.appTop t)).hom.app
          ((QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x) ≫
        (P (Over.mk (f ≫ g)) (f.appTop r)).map (ρ f g t x) ≫
        ρ f g r ((P (Over.mk g) t).obj x) =
      eqToHom (congrArg (fun c : Γ(T', ⊤) => (P (Over.mk (f ≫ g)) c).obj
          ((QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x))
          (map_mul f.appTop.hom r t).symm) ≫
        ρ f g (r * t) x ≫
        (QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.map
          ((μ (Over.mk g) r t).hom.app x)) :
    coherentMulRestrict Xs Zs πZ πX action assocIso (fun f s => restrictSection f s) := by
  intro T T' f s t z
  obtain ⟨g, x, rfl⟩ := hsurj z
  exact mulRestrict_generic (F T g) (F T' (f ≫ g)) (Zs.toSchPseudofunctor.map f.op.toLoc).toFunctor
    (QP.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor
    (fun c => scalarSectionOnTest πZ πX T c ⋙ (action.app ⟨op T⟩).toFunctor)
    (fun c => scalarSectionOnTest πZ πX T' c ⋙ (action.app ⟨op T'⟩).toFunctor)
    (P (Over.mk g)) (P (Over.mk (f ≫ g))) s t (s * t) (f.appTop s) (f.appTop t)
    (assocIso T' (f.appTop s) (f.appTop t)).hom (μ (Over.mk g) s t)
    (μ (Over.mk (f ≫ g)) (f.appTop s) (f.appTop t)) (fun c y => σ T c g y)
    (fun c y => σ T' c (f ≫ g) y) x (ρ f g t x) (ρ f g s ((P (Over.mk g) t).obj x))
    (ρ f g (s * t) x) (hp f g x) (hp f g ((P (Over.mk g) t).obj x))
    (hp f g ((P (Over.mk g) s).obj ((P (Over.mk g) t).obj x)))
    (hp f g ((P (Over.mk g) (s * t)).obj x)) _ _ _ _ _
    (scalarActionPullbackAt_naturality_gen πZ πX action f s (restrictSection f s)
      (σ T t g x).hom)
    (hpull f t g x) (hpull f s g ((P (Over.mk g) t).obj x)) (hpull f (s * t) g x)
    (hassoc T s t g x) (hassoc T' (f.appTop s) (f.appTop t) (f ≫ g) _)
    (hscal T' (f.appTop s) (f ≫ g) (ρ f g t x)) (map_mul f.appTop.hom s t).symm
    (hQ f g s t x) (hmap f g (nestedApp (μ (Over.mk g) s t) x).hom)

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-- The multiplication comparison of the quotient action respects restriction along every map of
test schemes. -/
lemma quotient_coh_mulRestrict :
    coherentMulRestrict (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))
      S.actionTrans S.quotientAssocIso (fun f s => restrictSectionOfStackOver S.Z f s) :=
  @mulRestrict_cones X X (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X)) S.actionTrans
    S.quotientAssocIso (@restrictSectionOfStackOver X S.Z) S.Q S.fibT (@fibT_exists X S)
    S.scaleQ S.scaleQMulIso S.scalarIsoT (@restrictT X S) (@pull_obj_fibT X S)
    (@pull_map_fibT X S) S.quotientAssocIso_hom_app_mk_eq (@scalarMapT X S)
    (@pullAt_fibT X S) (@scaleQ_mul_restrict_T X S)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
