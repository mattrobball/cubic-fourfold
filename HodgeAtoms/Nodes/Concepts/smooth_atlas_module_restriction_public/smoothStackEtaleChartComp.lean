module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import TauCeti.CategoryTheory.Sites.Continuous
import TauCeti.CategoryTheory.Sites.CoverLifting
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.CategoryTheory.Sites.CommRingCat

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

universe u


set_option backward.isDefEq.respectTransparency true in
/-- Compose a representable étale algebraic-space chart with a morphism whose base-change
representations satisfy smoothness on some étale presentation. -/
@[blueprint "smooth_stack_etale_chart_comp"]
theorem smoothStackEtaleChartComp {X Q : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Q) (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (U : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Etale) :
    IsRepresentableWith (HoldsViaSome @Smooth) (U.v.vcomp p) := by
  refine ⟨U.isEtale.1, hp.2.1, ?_⟩
  have hE : ∀ {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      (M : ((schemeStack S).toSchPseudofunctor.obj ⟨b⟩)),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b M = pt (yoneda.obj S) M := by
    intro S b M
    rfl
  intro T t
  obtain ⟨R, hR⟩ := hp.2.2 T t
  obtain ⟨Qrep⟩ := compositeRepresentation U.v p U.isEtale T t R
  refine ⟨Qrep, ?_⟩
  have key : ∀ {A B C : SchPseudofunctor.{u}} (f : A.StrongTrans B) (g : B.StrongTrans C)
      (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
      (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans C)
      (R : SpaceRep g t) (hR : HoldsViaSome @Smooth R.toBase)
      (Q : SpaceRep (f.vcomp g) t), HoldsViaSome @Smooth Q.toBase := by
    intro A B C f g hf T t R hR Q
    obtain ⟨π, hπ⟩ := hR
    let pU : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
    have hpU_smooth : Smooth pU := hπ
    have hpU_eq : yoneda.map pU = π.a ≫ R.toBase := yoneda.map_preimage _
    let x₀ : R.space.obj (Opposite.op π.U) := π.a.app (Opposite.op π.U) (𝟙 π.U)
    let E₀ : Limits.CategoricalPullback (g.app ⟨Opposite.op π.U⟩).toFunctor
        (t.app ⟨Opposite.op π.U⟩).toFunctor :=
      (R.equiv (Opposite.op π.U)).obj
        (show ULift.{u + 1} (Discrete (R.space.obj (Opposite.op π.U))) from ⟨⟨x₀⟩⟩)
    let b₀ : B.obj ⟨Opposite.op π.U⟩ := E₀.fst
    let u : (schemeStack π.U).toSchPseudofunctor.StrongTrans B :=
      { app := fun V => Functor.toCatHom
          (C := (schemeStack π.U).toSchPseudofunctor.obj V) (D := B.obj V)
          { obj := fun v =>
              (B.map (pt (yoneda.obj π.U) v).op.toLoc).toFunctor.obj b₀
            map := fun {v₁ v₂} φ =>
              eqToHom (congrArg (fun x => (B.map x.op.toLoc).toFunctor.obj b₀)
                (hom_eq (yoneda.obj π.U) φ))
            map_id := fun _ => eqToHom_refl _ _
            map_comp := fun _ _ => (eqToHom_trans _ _).symm }
        naturality := fun {V₁ V₂} k => Cat.Hom.isoMk (NatIso.ofComponents
          (fun v =>
            (Cat.Hom.toNatIso (B.mapComp (pt (yoneda.obj π.U) v).op.toLoc k)).app b₀)
          (fun {v₁ v₂} φ => by
            have hv : pt (yoneda.obj π.U) v₁ = pt (yoneda.obj π.U) v₂ := hom_eq (yoneda.obj π.U) φ
            have heq : v₁ = v₂ := by
              cases v₁ with | up d₁ => cases d₁ with | mk w₁ =>
              cases v₂ with | up d₂ => cases d₂ with | mk w₂ =>
              dsimp [pt] at hv
              subst hv
              rfl
            subst heq
            dsimp only [Functor.comp_map, Functor.toCatHom_toFunctor]
            erw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]))
        naturality_naturality := fun {V₁ V₂} {k₁ k₂} η => by
          obtain rfl := LocallyDiscrete.eq_of_hom η
          rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
          ext v
          simp
        naturality_id := fun V => by
          cases V with | mk V => cases V with | op V =>
          apply Cat.Hom₂.ext
          apply NatTrans.ext
          funext v
          have hmap2 : ∀ {b : LocallyDiscrete Scheme.{u}ᵒᵖ}
              {p q : (⟨Opposite.op π.U⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ b} (hpq : p = q),
              (B.map₂ (eqToHom hpq)).toNatTrans.app b₀ =
                eqToHom (congrArg (fun k => (B.map k).toFunctor.obj b₀) hpq) := by
            rintro b p _ rfl
            simp
          have h := congrArg (fun t => t.toNatTrans.app b₀)
            (B.map₂_right_unitor (pt (yoneda.obj π.U) v).op.toLoc)
          simp [Bicategory.Strict.rightUnitor_eqToIso] at h
          rw [hmap2] at h
          simp
          exact h.symm
        naturality_comp := fun {V₀ V₁ V₂} k₁ k₂ => by
          cases V₀ with | mk V₀ => cases V₀ with | op V₀ =>
          cases V₁ with | mk V₁ => cases V₁ with | op V₁ =>
          cases V₂ with | mk V₂ => cases V₂ with | op V₂ =>
          apply Cat.Hom₂.ext
          apply NatTrans.ext
          funext v
          have hmap2 : ∀ {b : LocallyDiscrete Scheme.{u}ᵒᵖ}
              {p q : (⟨Opposite.op π.U⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ b} (hpq : p = q),
              (B.map₂ (eqToHom hpq)).toNatTrans.app b₀ =
                eqToHom (congrArg (fun k => (B.map k).toFunctor.obj b₀) hpq) := by
            rintro b p _ rfl
            simp
          have h := congrArg (fun t => t.toNatTrans.app b₀)
            (B.map₂_associator (pt (yoneda.obj π.U) v).op.toLoc k₁ k₂)
          simp [Bicategory.Strict.associator_eqToIso] at h
          rw [hmap2] at h
          let I₁ := (Cat.Hom.toNatIso (B.mapComp (pt (yoneda.obj π.U) v).op.toLoc (k₁ ≫ k₂))).app b₀
          let I₂ := (Cat.Hom.toNatIso (B.mapComp k₁ k₂)).app
            ((B.map (pt (yoneda.obj π.U) v).op.toLoc).toFunctor.obj b₀)
          have h' : eqToHom (congrArg (fun k => (B.map k).toFunctor.obj b₀)
                (Category.assoc (pt (yoneda.obj π.U) v).op.toLoc k₁ k₂)) =
              ((B.mapComp ((pt (yoneda.obj π.U) v).op.toLoc ≫ k₁) k₂).hom.toNatTrans.app b₀ ≫
                (B.map k₂).toFunctor.map
                  ((B.mapComp (pt (yoneda.obj π.U) v).op.toLoc k₁).hom.toNatTrans.app b₀)) ≫
                (I₁ ≪≫ I₂).inv := by
            simpa [I₁, I₂, Category.assoc] using h
          have h'' := (Iso.comp_inv_eq (I₁ ≪≫ I₂)).1 h'.symm
          have h''' := congrArg (fun φ =>
            eqToHom (congrArg (fun k => (B.map k).toFunctor.obj b₀)
              (Category.assoc (pt (yoneda.obj π.U) v).op.toLoc k₁ k₂).symm) ≫ φ) h''
          simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at h'''
          simp only [I₁, I₂, Iso.trans_hom, Category.assoc] at h'''
          simp
          exact h'''.symm }
    obtain ⟨S, σ, hσ⟩ := hf.2.2 π.U u
    let pV : σ.U ⟶ π.U := yoneda.preimage (σ.a ≫ S.toBase)
    have hpV_et : Etale pV := hσ
    have hpV_eq : yoneda.map pV = σ.a ≫ S.toBase := yoneda.map_preimage _
    have hq_exists : ∃ (q : Q.space ⟶ R.space) (j : S.space ⟶ Q.space),
        q ≫ R.toBase = Q.toBase ∧ IsPullback j S.toBase q π.a := by
      have hEqRep : ∀ {F' G' : SchPseudofunctor.{u}} {f' : F'.StrongTrans G'}
          {T' : Scheme.{u}} {t' : (schemeStack T').toSchPseudofunctor.StrongTrans G'}
          (M : SpaceRep f' t') (V : Opposite Scheme.{u}) {x₁ x₂ : M.space.obj V},
          ((M.equiv V).obj (show ULift.{u + 1} (Discrete (M.space.obj V)) from ⟨⟨x₁⟩⟩) ≅
            (M.equiv V).obj (show ULift.{u + 1} (Discrete (M.space.obj V)) from ⟨⟨x₂⟩⟩)) →
          x₁ = x₂ := by
        intro F' G' f' T' t' M V x₁ x₂ e
        have := M.isEquivalence V
        exact hom_eq M.space ((M.equiv V).preimage e.hom)
      have hSubR : ∀ (V : Opposite Scheme.{u})
          {X Y : Limits.CategoricalPullback (g.app ⟨V⟩).toFunctor (t.app ⟨V⟩).toFunctor}
          (α β : X ⟶ Y), α = β := by
        intro V X Y α β
        have := R.isEquivalence V
        apply (R.equiv V).inv.map_injective
        cases V with | op V' =>
        exact Subsingleton.elim _ _
      let Ev (V : Opposite Scheme.{u}) (v : V.unop ⟶ π.U) :
          Limits.CategoricalPullback (g.app ⟨V⟩).toFunctor (t.app ⟨V⟩).toFunctor :=
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v.op).obj E₀
      have hEv_iso : ∀ (V : Opposite Scheme.{u}) (v : V.unop ⟶ π.U),
          Nonempty ((R.equiv V).obj
            (show ULift.{u + 1} (Discrete (R.space.obj V)) from ⟨⟨π.a.app V v⟩⟩) ≅ Ev V v) := by
        intro V v
        have hπv : π.a.app V v = R.space.map v.op x₀ := by
          have hnat := congrArg (fun (φ : (yoneda.obj π.U).obj (Opposite.op π.U) ⟶ R.space.obj V) =>
            φ (𝟙 π.U)) (π.a.naturality v.op)
          dsimp [x₀] at hnat ⊢
          rw [Category.comp_id] at hnat
          exact hnat
        exact ⟨eqToIso (congrArg (fun r => (R.equiv V).obj
            (show ULift.{u + 1} (Discrete (R.space.obj V)) from ⟨⟨r⟩⟩)) hπv) ≪≫
          (R.naturality v.op).app
            (show ULift.{u + 1} (Discrete (R.space.obj (Opposite.op π.U))) from ⟨⟨x₀⟩⟩)⟩
      let Φ (V : Opposite Scheme.{u}) :
          Limits.CategoricalPullback ((f.vcomp g).app ⟨V⟩).toFunctor (t.app ⟨V⟩).toFunctor ⥤
            Limits.CategoricalPullback (g.app ⟨V⟩).toFunctor (t.app ⟨V⟩).toFunctor :=
        { obj := fun P => ⟨(f.app ⟨V⟩).toFunctor.obj P.fst, P.snd, P.iso⟩
          map := fun α => ⟨(f.app ⟨V⟩).toFunctor.map α.fst, α.snd, α.w⟩
          map_id := fun _ => by ext <;> simp
          map_comp := fun _ _ => by ext <;> simp }
      have hΦ_nat : ∀ {V V' : Opposite Scheme.{u}} (k : V ⟶ V')
          (P : Limits.CategoricalPullback ((f.vcomp g).app ⟨V⟩).toFunctor (t.app ⟨V⟩).toFunctor),
          Nonempty ((Φ V').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t k).obj P) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k).obj ((Φ V).obj P)) := by
        intro V V' k P
        refine ⟨Limits.CategoricalPullback.mkIso
          ((Cat.Hom.toNatIso (f.naturality k.toLoc)).app P.fst) (Iso.refl _) ?_⟩
        have h_iso_gt : ∀ (X : Limits.CategoricalPullback (g.app ⟨V⟩).toFunctor (t.app ⟨V⟩).toFunctor),
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k).obj X).iso.hom =
              (g.naturality k.toLoc).hom.toNatTrans.app X.fst ≫
                (C.map k.toLoc).toFunctor.map X.iso.hom ≫
                (t.naturality k.toLoc).inv.toNatTrans.app X.snd := by
          intro X
          rfl
        have h_iso_fgt : ∀ (X : Limits.CategoricalPullback
              ((f.vcomp g).app ⟨V⟩).toFunctor (t.app ⟨V⟩).toFunctor),
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t k).obj X).iso.hom =
              ((f.vcomp g).naturality k.toLoc).hom.toNatTrans.app X.fst ≫
                (C.map k.toLoc).toFunctor.map X.iso.hom ≫
                (t.naturality k.toLoc).inv.toNatTrans.app X.snd := by
          intro X
          rfl
        have h2 : ((Φ V').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t k).obj P)).iso.hom =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t k).obj P).iso.hom := rfl
        rw [h_iso_gt ((Φ V).obj P), h2, h_iso_fgt P]
        change (g.app ⟨V'⟩).toFunctor.map ((f.naturality k.toLoc).hom.toNatTrans.app P.fst) ≫
            ((g.naturality k.toLoc).hom.toNatTrans.app ((f.app ⟨V⟩).toFunctor.obj P.fst) ≫
              (C.map k.toLoc).toFunctor.map P.iso.hom ≫
              (t.naturality k.toLoc).inv.toNatTrans.app P.snd) =
          (((f.vcomp g).naturality k.toLoc).hom.toNatTrans.app P.fst ≫
            (C.map k.toLoc).toFunctor.map P.iso.hom ≫
            (t.naturality k.toLoc).inv.toNatTrans.app P.snd) ≫
            (t.app ⟨V'⟩).toFunctor.map (𝟙 _)
        have hcomp := Pseudofunctor.StrongTrans.comp_naturality_hom_app f g k.toLoc P.fst
        change ((f.vcomp g).naturality k.toLoc).hom.toNatTrans.app P.fst = _ at hcomp
        erw [CategoryTheory.Functor.map_id, Category.comp_id]
        rw [hcomp]
        exact (Category.assoc _ _ _).symm
      let q : Q.space ⟶ R.space :=
        { app := fun V => TypeCat.ofHom fun y =>
            letI := R.isEquivalence V
            pt R.space ((R.equiv V).inv.obj ((Φ V).obj ((Q.equiv V).obj
              (show ULift.{u + 1} (Discrete (Q.space.obj V)) from ⟨⟨y⟩⟩))))
          naturality := fun V V' k => by
            ext y
            have := R.isEquivalence V
            have := R.isEquivalence V'
            apply hEqRep R V'
            have h1 : (R.equiv V').obj (show ULift.{u + 1} (Discrete (R.space.obj V')) from
                ⟨⟨pt R.space ((R.equiv V').inv.obj ((Φ V').obj ((Q.equiv V').obj
                  (show ULift.{u + 1} (Discrete (Q.space.obj V')) from
                    ⟨⟨Q.space.map k y⟩⟩))))⟩⟩) ≅
                (Φ V').obj ((Q.equiv V').obj (show ULift.{u + 1} (Discrete (Q.space.obj V')) from
                  ⟨⟨Q.space.map k y⟩⟩)) :=
              (R.equiv V').asEquivalence.counitIso.app _
            have h2 : (Φ V').obj ((Q.equiv V').obj (show ULift.{u + 1} (Discrete (Q.space.obj V')) from
                  ⟨⟨Q.space.map k y⟩⟩)) ≅
                (Φ V').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t k).obj ((Q.equiv V).obj
                  (show ULift.{u + 1} (Discrete (Q.space.obj V)) from ⟨⟨y⟩⟩))) :=
              (Φ V').mapIso ((Q.naturality k).app
                (show ULift.{u + 1} (Discrete (Q.space.obj V)) from ⟨⟨y⟩⟩))
            have h3 := (hΦ_nat k ((Q.equiv V).obj
              (show ULift.{u + 1} (Discrete (Q.space.obj V)) from ⟨⟨y⟩⟩))).some
            have h4 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k).obj ((Φ V).obj ((Q.equiv V).obj
                  (show ULift.{u + 1} (Discrete (Q.space.obj V)) from ⟨⟨y⟩⟩))) ≅
                (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k).obj ((R.equiv V).obj
                  (show ULift.{u + 1} (Discrete (R.space.obj V)) from
                    ⟨⟨pt R.space ((R.equiv V).inv.obj ((Φ V).obj ((Q.equiv V).obj
                      (show ULift.{u + 1} (Discrete (Q.space.obj V)) from ⟨⟨y⟩⟩))))⟩⟩)) :=
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k).mapIso ((R.equiv V).asEquivalence.counitIso.app _).symm
            have h5 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k).obj ((R.equiv V).obj
                  (show ULift.{u + 1} (Discrete (R.space.obj V)) from
                    ⟨⟨pt R.space ((R.equiv V).inv.obj ((Φ V).obj ((Q.equiv V).obj
                      (show ULift.{u + 1} (Discrete (Q.space.obj V)) from ⟨⟨y⟩⟩))))⟩⟩)) ≅
                (R.equiv V').obj (show ULift.{u + 1} (Discrete (R.space.obj V')) from
                  ⟨⟨R.space.map k (pt R.space ((R.equiv V).inv.obj ((Φ V).obj ((Q.equiv V).obj
                    (show ULift.{u + 1} (Discrete (Q.space.obj V)) from ⟨⟨y⟩⟩)))))⟩⟩) :=
              ((R.naturality k).app _).symm
            exact h1 ≪≫ h2 ≪≫ h3 ≪≫ h4 ≪≫ h5 }
      have hqIso : ∀ (V : Opposite Scheme.{u}) (y : Q.space.obj V),
          Nonempty ((R.equiv V).obj (show ULift.{u + 1} (Discrete (R.space.obj V)) from ⟨⟨q.app V y⟩⟩) ≅
            (Φ V).obj ((Q.equiv V).obj (show ULift.{u + 1} (Discrete (Q.space.obj V)) from ⟨⟨y⟩⟩))) := by
        intro V y
        have := R.isEquivalence V
        exact ⟨(R.equiv V).asEquivalence.counitIso.app _⟩
      have hqBase : q ≫ R.toBase = Q.toBase := by
        ext V y
        exact hom_eq (yoneda.obj T) (hqIso V y).some.hom.snd
      let Ψ (V : Opposite Scheme.{u})
          (M : Limits.CategoricalPullback (f.app ⟨V⟩).toFunctor (u.app ⟨V⟩).toFunctor) :
          Limits.CategoricalPullback ((f.vcomp g).app ⟨V⟩).toFunctor (t.app ⟨V⟩).toFunctor :=
        ⟨M.fst, (Ev V (pt (yoneda.obj π.U) M.snd)).snd,
          (g.app ⟨V⟩).toFunctor.mapIso M.iso ≪≫ (Ev V (pt (yoneda.obj π.U) M.snd)).iso⟩
      have hΨ_iso : ∀ (V : Opposite Scheme.{u})
          {M₁ M₂ : Limits.CategoricalPullback (f.app ⟨V⟩).toFunctor (u.app ⟨V⟩).toFunctor},
          (M₁ ≅ M₂) → Nonempty (Ψ V M₁ ≅ Ψ V M₂) := by
        intro V M₁ M₂ e
        have hv : pt (yoneda.obj π.U) M₁.snd = pt (yoneda.obj π.U) M₂.snd :=
          hom_eq (yoneda.obj π.U) e.hom.snd
        have hm : M₁.snd = M₂.snd := by
          cases M₁ with | mk f₁ s₁ i₁ => cases M₂ with | mk f₂ s₂ i₂ =>
          cases s₁ with | up d₁ => cases d₁ with | mk w₁ =>
          cases s₂ with | up d₂ => cases d₂ with | mk w₂ =>
          dsimp [pt] at hv
          subst hv
          rfl
        cases M₁ with | mk f₁ s₁ i₁ =>
        cases M₂ with | mk f₂ s₂ i₂ =>
        dsimp at hm
        subst hm
        refine ⟨Limits.CategoricalPullback.mkIso
          ((Limits.CategoricalPullback.π₁ _ _).mapIso e) (Iso.refl _) ?_⟩
        dsimp [Ψ]
        have hw := e.hom.w
        dsimp [u] at hw
        rw [Category.comp_id] at hw
        erw [CategoryTheory.Functor.map_id, Category.comp_id]
        change (g.app ⟨V⟩).toFunctor.map ((f.app ⟨V⟩).toFunctor.map e.hom.fst) ≫
            ((g.app ⟨V⟩).toFunctor.map i₂.hom ≫ (Ev V (pt (yoneda.obj π.U) s₁)).iso.hom) =
          (g.app ⟨V⟩).toFunctor.map i₁.hom ≫ (Ev V (pt (yoneda.obj π.U) s₁)).iso.hom
        exact (Category.assoc _ _ _).symm.trans (by rw [← CategoryTheory.Functor.map_comp, hw])
      have hΨ_nat : ∀ {V V' : Opposite Scheme.{u}} (k : V ⟶ V')
          (M : Limits.CategoricalPullback (f.app ⟨V⟩).toFunctor (u.app ⟨V⟩).toFunctor),
          Nonempty (Ψ V' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f u k).obj M) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t k).obj (Ψ V M)) := by
        intro V V' k M
        cases V with | op V =>
        cases V' with | op V' =>
        let v : V ⟶ π.U := pt (yoneda.obj π.U) M.snd
        let eComp : Ev (Opposite.op V') (k.unop ≫ v) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k).obj (Ev (Opposite.op V) v) :=
          (TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} g t v.op k (v.op ≫ k) rfl).app E₀
        refine ⟨Limits.CategoricalPullback.mkIso (Iso.refl _)
          ((Limits.CategoricalPullback.π₂ _ _).mapIso eComp) ?_⟩
        have h_iso_fu : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f u k).obj M).iso.hom =
            (f.naturality k.toLoc).hom.toNatTrans.app M.fst ≫
              (B.map k.toLoc).toFunctor.map M.iso.hom ≫
              (u.naturality k.toLoc).inv.toNatTrans.app M.snd := by
          rfl
        have h_iso_gt : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t k).obj (Ev (Opposite.op V) v)).iso.hom =
            (g.naturality k.toLoc).hom.toNatTrans.app (Ev (Opposite.op V) v).fst ≫
              (C.map k.toLoc).toFunctor.map (Ev (Opposite.op V) v).iso.hom ≫
              (t.naturality k.toLoc).inv.toNatTrans.app (Ev (Opposite.op V) v).snd := by
          rfl
        have h_iso_fgt : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t k).obj (Ψ (Opposite.op V) M)).iso.hom =
            ((f.vcomp g).naturality k.toLoc).hom.toNatTrans.app M.fst ≫
              (C.map k.toLoc).toFunctor.map (Ψ (Opposite.op V) M).iso.hom ≫
              (t.naturality k.toLoc).inv.toNatTrans.app (Ev (Opposite.op V) v).snd := by
          rfl
        have heComp_fst : eComp.hom.fst = (B.mapComp v.op.toLoc k.toLoc).hom.toNatTrans.app b₀ :=
          (twoFibreProductMapComp_app.{u, u + 1} g t v.op k E₀).1
        have heComp_w := eComp.hom.w
        rw [heComp_fst, h_iso_gt] at heComp_w
        have h_u_inv : (u.naturality k.toLoc).inv.toNatTrans.app M.snd =
            (B.mapComp v.op.toLoc k.toLoc).inv.toNatTrans.app b₀ := rfl
        rw [h_u_inv] at h_iso_fu
        have hcomp := Pseudofunctor.StrongTrans.comp_naturality_hom_app f g k.toLoc M.fst
        change ((f.vcomp g).naturality k.toLoc).hom.toNatTrans.app M.fst = _ at hcomp
        have hgnat := (Cat.Hom.toNatIso (g.naturality k.toLoc)).hom.naturality M.iso.hom
        dsimp only [Cat.Hom.toNatIso, Iso.refl_hom, Limits.CategoricalPullback.π₂_map,
          Functor.mapIso_hom] at hgnat ⊢
        change ((f.vcomp g).app ⟨Opposite.op V'⟩).toFunctor.map (𝟙 _) ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t k).obj (Ψ (Opposite.op V) M)).iso.hom =
          ((g.app ⟨Opposite.op V'⟩).toFunctor.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f u k).obj M).iso.hom ≫
            (Ev (Opposite.op V') (k.unop ≫ v)).iso.hom) ≫
            (t.app ⟨Opposite.op V'⟩).toFunctor.map eComp.hom.snd
        rw [CategoryTheory.Functor.map_id, Category.id_comp, h_iso_fgt, h_iso_fu, hcomp]
        change ((g.app ⟨Opposite.op V'⟩).toFunctor.map ((f.naturality k.toLoc).hom.toNatTrans.app M.fst) ≫
              (g.naturality k.toLoc).hom.toNatTrans.app ((f.app ⟨Opposite.op V⟩).toFunctor.obj M.fst)) ≫
            (C.map k.toLoc).toFunctor.map
              ((g.app ⟨Opposite.op V⟩).toFunctor.map M.iso.hom ≫ (Ev (Opposite.op V) v).iso.hom) ≫
            (t.naturality k.toLoc).inv.toNatTrans.app (Ev (Opposite.op V) v).snd =
          ((g.app ⟨Opposite.op V'⟩).toFunctor.map
              ((f.naturality k.toLoc).hom.toNatTrans.app M.fst ≫
                (B.map k.toLoc).toFunctor.map M.iso.hom ≫
                (B.mapComp v.op.toLoc k.toLoc).inv.toNatTrans.app b₀) ≫
            (Ev (Opposite.op V') (k.unop ≫ v)).iso.hom) ≫
            (t.app ⟨Opposite.op V'⟩).toFunctor.map eComp.hom.snd
        have hcancel :
            (g.app ⟨Opposite.op V'⟩).toFunctor.map
                ((B.mapComp v.op.toLoc k.toLoc).inv.toNatTrans.app b₀) ≫
              (g.app ⟨Opposite.op V'⟩).toFunctor.map
                ((B.mapComp v.op.toLoc k.toLoc).hom.toNatTrans.app b₀) = 𝟙 _ := by
          rw [← CategoryTheory.Functor.map_comp]
          erw [((Cat.Hom.toNatIso (B.mapComp v.op.toLoc k.toLoc)).app b₀).inv_hom_id,
            CategoryTheory.Functor.map_id]
        have hCmap : (C.map k.toLoc).toFunctor.map
            ((g.app ⟨Opposite.op V⟩).toFunctor.map M.iso.hom ≫ (Ev (Opposite.op V) v).iso.hom) =
            (C.map k.toLoc).toFunctor.map ((g.app ⟨Opposite.op V⟩).toFunctor.map M.iso.hom) ≫
            (C.map k.toLoc).toFunctor.map (Ev (Opposite.op V) v).iso.hom :=
          CategoryTheory.Functor.map_comp (C.map k.toLoc).toFunctor _ _
        have hGmap : (g.app ⟨Opposite.op V'⟩).toFunctor.map
            ((f.naturality k.toLoc).hom.toNatTrans.app M.fst ≫
              (B.map k.toLoc).toFunctor.map M.iso.hom ≫
              (B.mapComp v.op.toLoc k.toLoc).inv.toNatTrans.app b₀) =
            (g.app ⟨Opposite.op V'⟩).toFunctor.map ((f.naturality k.toLoc).hom.toNatTrans.app M.fst) ≫
            (g.app ⟨Opposite.op V'⟩).toFunctor.map ((B.map k.toLoc).toFunctor.map M.iso.hom) ≫
            (g.app ⟨Opposite.op V'⟩).toFunctor.map ((B.mapComp v.op.toLoc k.toLoc).inv.toNatTrans.app b₀) := by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        rw [hCmap, hGmap]
        have hdiag : ∀ {X₀ X₁ X₂ X₃ X₄ X₅ Y₂ Z W : C.obj ⟨Opposite.op V'⟩}
            (a₁ : X₀ ⟶ X₁) (a₂ : X₁ ⟶ X₂) (a₃ : X₂ ⟶ X₃) (a₄ : X₃ ⟶ X₄) (a₅ : X₄ ⟶ X₅)
            (b₂ : X₁ ⟶ Y₂) (b₃ : Y₂ ⟶ X₃) (c₁ : Y₂ ⟶ Z) (c₂ : Z ⟶ Y₂) (d₁ : Z ⟶ W) (d₂ : W ⟶ X₅),
            b₂ ≫ b₃ = a₂ ≫ a₃ → c₁ ≫ c₂ = 𝟙 Y₂ → c₂ ≫ b₃ ≫ a₄ ≫ a₅ = d₁ ≫ d₂ →
            (a₁ ≫ a₂) ≫ (a₃ ≫ a₄) ≫ a₅ = ((a₁ ≫ b₂ ≫ c₁) ≫ d₁) ≫ d₂ := by
          intro X₀ X₁ X₂ X₃ X₄ X₅ Y₂ Z W a₁ a₂ a₃ a₄ a₅ b₂ b₃ c₁ c₂ d₁ d₂ h1 h2 h3
          simp only [Category.assoc]
          rw [← h3, ← Category.assoc c₁, h2, Category.id_comp, ← Category.assoc b₂, h1, Category.assoc]
        exact hdiag _ _ _ _ _ _ _ _ _ _ _ hgnat hcancel heComp_w
      let j : S.space ⟶ Q.space :=
        { app := fun V => TypeCat.ofHom fun z =>
            letI := Q.isEquivalence V
            pt Q.space ((Q.equiv V).inv.obj (Ψ V ((S.equiv V).obj
              (show ULift.{u + 1} (Discrete (S.space.obj V)) from ⟨⟨z⟩⟩))))
          naturality := fun V V' k => by
            ext z
            have := Q.isEquivalence V
            have := Q.isEquivalence V'
            apply hEqRep Q V'
            have h1 : (Q.equiv V').obj (show ULift.{u + 1} (Discrete (Q.space.obj V')) from
                ⟨⟨pt Q.space ((Q.equiv V').inv.obj (Ψ V' ((S.equiv V').obj
                  (show ULift.{u + 1} (Discrete (S.space.obj V')) from
                    ⟨⟨S.space.map k z⟩⟩))))⟩⟩) ≅
                Ψ V' ((S.equiv V').obj (show ULift.{u + 1} (Discrete (S.space.obj V')) from
                  ⟨⟨S.space.map k z⟩⟩)) :=
              (Q.equiv V').asEquivalence.counitIso.app _
            have h2 := (hΨ_iso V' ((S.naturality k).app
              (show ULift.{u + 1} (Discrete (S.space.obj V)) from ⟨⟨z⟩⟩))).some
            have h3 := (hΨ_nat k ((S.equiv V).obj
              (show ULift.{u + 1} (Discrete (S.space.obj V)) from ⟨⟨z⟩⟩))).some
            have h4 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t k).obj (Ψ V ((S.equiv V).obj
                  (show ULift.{u + 1} (Discrete (S.space.obj V)) from ⟨⟨z⟩⟩))) ≅
                (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t k).obj ((Q.equiv V).obj
                  (show ULift.{u + 1} (Discrete (Q.space.obj V)) from
                    ⟨⟨pt Q.space ((Q.equiv V).inv.obj (Ψ V ((S.equiv V).obj
                      (show ULift.{u + 1} (Discrete (S.space.obj V)) from ⟨⟨z⟩⟩))))⟩⟩)) :=
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t k).mapIso ((Q.equiv V).asEquivalence.counitIso.app _).symm
            have h5 : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t k).obj ((Q.equiv V).obj
                  (show ULift.{u + 1} (Discrete (Q.space.obj V)) from
                    ⟨⟨pt Q.space ((Q.equiv V).inv.obj (Ψ V ((S.equiv V).obj
                      (show ULift.{u + 1} (Discrete (S.space.obj V)) from ⟨⟨z⟩⟩))))⟩⟩)) ≅
                (Q.equiv V').obj (show ULift.{u + 1} (Discrete (Q.space.obj V')) from
                  ⟨⟨Q.space.map k (pt Q.space ((Q.equiv V).inv.obj (Ψ V ((S.equiv V).obj
                    (show ULift.{u + 1} (Discrete (S.space.obj V)) from ⟨⟨z⟩⟩)))))⟩⟩) :=
              ((Q.naturality k).app _).symm
            exact h1 ≪≫ h2 ≪≫ h3 ≪≫ h4 ≪≫ h5 }
      have hjIso : ∀ (V : Opposite Scheme.{u}) (z : S.space.obj V),
          Nonempty ((Q.equiv V).obj (show ULift.{u + 1} (Discrete (Q.space.obj V)) from ⟨⟨j.app V z⟩⟩) ≅
            Ψ V ((S.equiv V).obj (show ULift.{u + 1} (Discrete (S.space.obj V)) from ⟨⟨z⟩⟩))) := by
        intro V z
        have := Q.isEquivalence V
        exact ⟨(Q.equiv V).asEquivalence.counitIso.app _⟩
      have hjComm : j ≫ q = S.toBase ≫ π.a := by
        ext V z
        apply hEqRep R V
        let M := (S.equiv V).obj (show ULift.{u + 1} (Discrete (S.space.obj V)) from ⟨⟨z⟩⟩)
        let v : V.unop ⟶ π.U := S.toBase.app V z
        have h1 := (hqIso V (j.app V z)).some
        have h2 := (Φ V).mapIso (hjIso V z).some
        have h3 : (Φ V).obj (Ψ V M) ≅ Ev V v :=
          Limits.CategoricalPullback.mkIso M.iso (Iso.refl _) (by
            erw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
            rfl)
        have h4 := (hEv_iso V v).some.symm
        exact h1 ≪≫ h2 ≪≫ h3 ≪≫ h4
      have huniq : ∀ (V : Opposite Scheme.{u}) (y : Q.space.obj V) (v : V.unop ⟶ π.U),
          q.app V y = π.a.app V v →
            ∃! z : S.space.obj V, j.app V z = y ∧ S.toBase.app V z = v := by
        intro V y v hyv
        let P := (Q.equiv V).obj (show ULift.{u + 1} (Discrete (Q.space.obj V)) from ⟨⟨y⟩⟩)
        have e : (Φ V).obj P ≅ Ev V v :=
          (hqIso V y).some.symm ≪≫
            eqToIso (congrArg (fun r => (R.equiv V).obj
              (show ULift.{u + 1} (Discrete (R.space.obj V)) from ⟨⟨r⟩⟩)) hyv) ≪≫
            (hEv_iso V v).some
        let M : Limits.CategoricalPullback (f.app ⟨V⟩).toFunctor (u.app ⟨V⟩).toFunctor :=
          ⟨P.fst, (show ULift.{u + 1} (Discrete (V.unop ⟶ π.U)) from ⟨⟨v⟩⟩),
            (Limits.CategoricalPullback.π₁ _ _).mapIso e⟩
        have := S.isEquivalence V
        let z : S.space.obj V := pt S.space ((S.equiv V).inv.obj M)
        have eM : (S.equiv V).obj (show ULift.{u + 1} (Discrete (S.space.obj V)) from ⟨⟨z⟩⟩) ≅ M :=
          (S.equiv V).asEquivalence.counitIso.app M
        refine ⟨z, ⟨?_, ?_⟩, ?_⟩
        · apply hEqRep Q V
          have h1 := (hjIso V z).some
          have h2 := (hΨ_iso V eM).some
          have h3 : Ψ V M ≅ P :=
            Limits.CategoricalPullback.mkIso (Iso.refl _)
              ((Limits.CategoricalPullback.π₂ _ _).mapIso e).symm (by
                have hw := e.hom.w
                dsimp [Φ] at hw
                have hss : e.hom.snd ≫ e.inv.snd = 𝟙 _ := by
                  simp
                change ((f.vcomp g).app ⟨V⟩).toFunctor.map (𝟙 P.fst) ≫ P.iso.hom =
                  ((g.app ⟨V⟩).toFunctor.map e.hom.fst ≫ (Ev V v).iso.hom) ≫
                    (t.app ⟨V⟩).toFunctor.map e.inv.snd
                rw [CategoryTheory.Functor.map_id, Category.id_comp, hw, Category.assoc,
                  ← CategoryTheory.Functor.map_comp, hss, CategoryTheory.Functor.map_id,
                  Category.comp_id])
          exact h1 ≪≫ h2 ≪≫ h3
        · exact hom_eq (yoneda.obj π.U) eM.hom.snd
        · intro z' ⟨hj', hs'⟩
          apply hEqRep S V
          let M' := (S.equiv V).obj (show ULift.{u + 1} (Discrete (S.space.obj V)) from ⟨⟨z'⟩⟩)
          have eQ : Ψ V M' ≅ P :=
            (hjIso V z').some.symm ≪≫
              eqToIso (congrArg (fun r => (Q.equiv V).obj
                (show ULift.{u + 1} (Discrete (Q.space.obj V)) from ⟨⟨r⟩⟩)) hj')
          let hm1 : (Φ V).obj (Ψ V M') ⟶ Ev V v :=
            { fst := M'.iso.hom ≫ eqToHom (congrArg (fun w => (Ev V w).fst) hs')
              snd := eqToHom (congrArg (fun w => (Ev V w).snd) hs')
              w := by
                have hw_aux : ∀ (v₁ v₂ : V.unop ⟶ π.U) (h : v₁ = v₂)
                    (A₀ : B.obj ⟨V⟩) (i : A₀ ≅ (Ev V v₁).fst),
                    (g.app ⟨V⟩).toFunctor.map (i.hom ≫ eqToHom (congrArg (fun w => (Ev V w).fst) h)) ≫
                      (Ev V v₂).iso.hom =
                    ((g.app ⟨V⟩).toFunctor.map i.hom ≫ (Ev V v₁).iso.hom) ≫
                      (t.app ⟨V⟩).toFunctor.map (eqToHom (congrArg (fun w => (Ev V w).snd) h)) := by
                  rintro v₁ _ rfl A₀ i
                  simp
                exact hw_aux _ _ hs' _ M'.iso }
          let hm2 : (Φ V).obj (Ψ V M') ⟶ Ev V v := (Φ V).map eQ.hom ≫ e.hom
          have hm_eq : hm1.fst = hm2.fst := congrArg Limits.CategoricalPullback.Hom.fst (hSubR V hm1 hm2)
          have hEqSnd : M'.snd = M.snd := by
            apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj π.U) V).injective
            exact hs'
          have hM'M : M' ≅ M :=
            Limits.CategoricalPullback.mkIso
              ((Limits.CategoricalPullback.π₁ _ _).mapIso eQ)
              (eqToIso hEqSnd)
              (by exact hm_eq.symm)
          exact hM'M ≪≫ eM.symm
      refine ⟨q, j, hqBase, IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk hjComm
        (fun s =>
          { app := fun V => TypeCat.ofHom fun w =>
              (huniq V (s.fst.app V w) (s.snd.app V w)
                (congrArg (fun (η : s.pt ⟶ R.space) => η.app V w) s.condition)).choose
            naturality := fun V V' k => by
              ext w
              have hc : q.app V (s.fst.app V w) = π.a.app V (s.snd.app V w) :=
                congrArg (fun (η : s.pt ⟶ R.space) => η.app V w) s.condition
              have hc' : q.app V' (s.fst.app V' (s.pt.map k w)) =
                  π.a.app V' (s.snd.app V' (s.pt.map k w)) :=
                congrArg (fun (η : s.pt ⟶ R.space) => η.app V' (s.pt.map k w)) s.condition
              have h1 := (huniq V (s.fst.app V w) (s.snd.app V w) hc).choose_spec.1
              have h2 := (huniq V' (s.fst.app V' (s.pt.map k w))
                (s.snd.app V' (s.pt.map k w)) hc').choose_spec.2
              symm
              apply h2
              refine ⟨?_, ?_⟩
              · have hjn := congrArg (fun (φ : S.space.obj V ⟶ Q.space.obj V') =>
                  φ ((huniq V (s.fst.app V w) (s.snd.app V w) hc).choose)) (j.naturality k)
                have hfn := congrArg (fun (φ : s.pt.obj V ⟶ Q.space.obj V') => φ w)
                  (s.fst.naturality k)
                dsimp at hjn hfn ⊢
                rw [hjn, h1.1, ← hfn]
              · have hsn := congrArg (fun (φ : S.space.obj V ⟶ (yoneda.obj π.U).obj V') =>
                  φ ((huniq V (s.fst.app V w) (s.snd.app V w) hc).choose)) (S.toBase.naturality k)
                have htn := congrArg (fun (φ : s.pt.obj V ⟶ (yoneda.obj π.U).obj V') => φ w)
                  (s.snd.naturality k)
                dsimp at hsn htn ⊢
                rw [hsn, h1.2, ← htn] })
        (fun s => by
          ext V w
          dsimp
          exact (huniq V (s.fst.app V w) (s.snd.app V w)
            (congrArg (fun (η : s.pt ⟶ R.space) => η.app V w) s.condition)).choose_spec.1.1)
        (fun s => by
          ext V w
          dsimp
          exact (huniq V (s.fst.app V w) (s.snd.app V w)
            (congrArg (fun (η : s.pt ⟶ R.space) => η.app V w) s.condition)).choose_spec.1.2)
        (fun s m hm₁ hm₂ => by
          ext V w
          dsimp
          apply (huniq V (s.fst.app V w) (s.snd.app V w)
            (congrArg (fun (η : s.pt ⟶ R.space) => η.app V w) s.condition)).choose_spec.2
          exact ⟨congrArg (fun (η : s.pt ⟶ Q.space) => η.app V w) hm₁,
            congrArg (fun (η : s.pt ⟶ yoneda.obj π.U) => η.app V w) hm₂⟩))⟩
    obtain ⟨q, j, hqBase, hpb⟩ := hq_exists
    have hAtlas : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas (σ.a ≫ j) := by
      have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
        MorphismProperty.IsMultiplicative.toIsStableUnderComposition
      have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
        MorphismProperty.IsMultiplicative.toIsStableUnderComposition
      have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
        MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
      have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
        MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Surjective.{u})
      have hj_et : MorphismProperty.presheaf @Etale j :=
        (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Etale).of_isPullback
          hpb.flip π.isEtaleAtlas.etale
      have hj_surj : MorphismProperty.presheaf @Surjective j :=
        (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Surjective).of_isPullback
          hpb.flip π.isEtaleAtlas.surjective
      exact ⟨MorphismProperty.comp_mem _ _ _ σ.isEtaleAtlas.etale hj_et,
        MorphismProperty.comp_mem _ _ _ σ.isEtaleAtlas.surjective hj_surj⟩
    have hpV_smooth : Smooth pV := Etale.instSmooth pV
    refine ⟨⟨σ.U, σ.a ≫ j, hAtlas⟩, ?_⟩
    have hcomp : (σ.a ≫ j) ≫ Q.toBase = yoneda.map (pV ≫ pU) := by
      rw [Functor.map_comp, hpV_eq, hpU_eq, ← hqBase, Category.assoc, Category.assoc,
        ← Category.assoc j q R.toBase, hpb.w, Category.assoc]
    change Smooth (yoneda.preimage ((σ.a ≫ j) ≫ Q.toBase))
    rw [hcomp, Functor.preimage_map]
    exact MorphismProperty.comp_mem _ _ _ hpV_smooth hpU_smooth

  exact key U.v p U.isEtale T t R hR Qrep





end HodgeAtoms.Stack
