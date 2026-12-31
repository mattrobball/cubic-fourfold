module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import Mathlib.CategoryTheory.Bicategory.Functor.Cat
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.«def».stack_layer.generate_singleton_mem_fppf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.cover_amalgamation

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open Pseudofunctor.LocallyDiscreteOpToCat

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- Let `F` be a groupoid-valued pseudofunctor on schemes that is a prestack for the fppf
topology. Let `p : w ⟶ x` lie over a flat, locally finitely presented surjective map of schemes,
let `b : x.base ⟶ y.base` and `t : w ⟶ y` with `t.base = p.base ≫ b`. If any two arrows
`z ⟶ w` with the same composite with `p` have the same composite with `t`, then there is an
arrow `k : x ⟶ y` with `k.base = b` and `p ≫ k = t`. -/
theorem total_arrow_descend_prestack (F : SchPseudofunctor.{0})
    (hG : ∀ V : Scheme.{0}, IsGroupoid (F.obj ⟨op V⟩))
    [F.IsPrestack Scheme.fppfTopology]
    {x y w : F.CoGrothendieck} (p : w ⟶ x)
    [Flat p.base] [LocallyOfFinitePresentation p.base] [Surjective p.base]
    (b : x.base ⟶ y.base) (t : w ⟶ y)
    (ht : t.base = p.base ≫ b)
    (hdesc : ∀ (z : F.CoGrothendieck) (i j : z ⟶ w),
      i ≫ p = j ≫ p → i ≫ t = j ≫ t) :
    ∃ k : x ⟶ y, k.base = b ∧ p ≫ k = t := by
  classical
  rcases t with ⟨tb, tf⟩
  dsimp only at ht
  subst tb
  let t' : w ⟶ y := ⟨p.base ≫ b, tf⟩
  have hdesc' : ∀ (z : F.CoGrothendieck) (i j : z ⟶ w),
      i ≫ p = j ≫ p → i ≫ t' = j ≫ t' := hdesc
  haveI : IsGroupoid (F.obj ⟨op w.base⟩) := hG w.base
  haveI : IsIso p.fiber := IsGroupoid.all_isIso p.fiber
  let N : F.obj ⟨op x.base⟩ := (F.map b.op.toLoc).toFunctor.obj y.fiber
  let φ0 : (F.map p.base.op.toLoc).toFunctor.obj x.fiber ⟶
      (F.map p.base.op.toLoc).toFunctor.obj N :=
    inv p.fiber ≫ tf ≫
      (F.mapComp b.op.toLoc p.base.op.toLoc).hom.toNatTrans.app y.fiber
  let S : Sieve x.base := Sieve.generate (Presieve.singleton p.base)
  have hS : S ∈ Scheme.fppfTopology x.base := generate_singleton_mem_fppf p.base
  have fact : ∀ ⦃T' : Scheme.{0}⦄ (a : T' ⟶ x.base), S a →
      ∃ k : T' ⟶ w.base, k ≫ p.base = a := by
    intro T' a ha
    rw [Sieve.generate_apply] at ha
    obtain ⟨Y, k, g, hg, rfl⟩ := ha
    cases hg
    exact ⟨k, rfl⟩
  let ψ : ∀ ⦃T' : Scheme.{0}⦄ (a : T' ⟶ x.base), S a →
      ((F.map a.op.toLoc).toFunctor.obj x.fiber ⟶
        (F.map a.op.toLoc).toFunctor.obj N) := fun T' a ha =>
    pullHom (F := F) (M₁ := x.fiber) (M₂ := N) φ0
      (Classical.choose (fact a ha)) a a
      (Classical.choose_spec (fact a ha))
      (Classical.choose_spec (fact a ha))
  have h_key : ∀ ⦃T' : Scheme.{0}⦄ (a : T' ⟶ x.base) (k : T' ⟶ w.base)
      (hk : k ≫ p.base = a)
      (χ : (⟨T', (F.map a.op.toLoc).toFunctor.obj x.fiber⟩ : F.CoGrothendieck) ⟶ w)
      (hχbase : χ.base = k)
      (hχfac : χ ≫ p = (⟨a, 𝟙 (F.map a.op.toLoc).toFunctor.obj x.fiber⟩ :
        (⟨T', (F.map a.op.toLoc).toFunctor.obj x.fiber⟩ : F.CoGrothendieck) ⟶ x)),
      ∃ (hs : (χ ≫ t').base = a ≫ b),
        pullHom (F := F) (M₁ := x.fiber) (M₂ := N) φ0 k a a hk hk =
          (χ ≫ t').fiber ≫
            eqToHom (congrArg (fun q : T' ⟶ y.base =>
              (F.map q.op.toLoc).toFunctor.obj y.fiber) hs) ≫
            (F.mapComp b.op.toLoc a.op.toLoc).hom.toNatTrans.app y.fiber := by
    intro T' a k hk χ hχbase hχfac
    subst a
    rcases χ with ⟨χb, χf⟩
    dsimp only at hχbase hχfac
    subst χb
    let χk : (⟨T', (F.map (k ≫ p.base).op.toLoc).toFunctor.obj x.fiber⟩ : F.CoGrothendieck) ⟶ w :=
      ⟨k, χf⟩
    have hs : k ≫ (p.base ≫ b) = (k ≫ p.base) ≫ b :=
      (Category.assoc k p.base b).symm
    refine ⟨hs, ?_⟩
    let K := F.mapComp p.base.op.toLoc k.op.toLoc
    let Kt := F.mapComp (p.base ≫ b).op.toLoc k.op.toLoc
    have hfiber : χk.fiber ≫ (F.map k.op.toLoc).toFunctor.map p.fiber ≫
        K.inv.toNatTrans.app x.fiber =
        𝟙 ((F.map (p.base.op.toLoc ≫ k.op.toLoc)).toFunctor.obj x.fiber) := by
      have h := congr_arg_heq (fun m :
        (⟨T', (F.map (k ≫ p.base).op.toLoc).toFunctor.obj x.fiber⟩ : F.CoGrothendieck) ⟶ x =>
          m.fiber) hχfac
      exact eq_of_heq h
    have hBM : (F.map k.op.toLoc).toFunctor.map (inv p.fiber) ≫
        (F.map k.op.toLoc).toFunctor.map p.fiber =
        𝟙 ((F.map k.op.toLoc).toFunctor.obj
          ((F.map p.base.op.toLoc).toFunctor.obj x.fiber)) := by
      rw [← Functor.map_comp, IsIso.inv_hom_id]
      exact (F.map k.op.toLoc).toFunctor.map_id _
    have hMB : (F.map k.op.toLoc).toFunctor.map p.fiber ≫
        (F.map k.op.toLoc).toFunctor.map (inv p.fiber) =
        𝟙 ((F.map k.op.toLoc).toFunctor.obj w.fiber) := by
      rw [← Functor.map_comp, IsIso.hom_inv_id]
      exact (F.map k.op.toLoc).toFunctor.map_id _
    have hABL : (K.hom.toNatTrans.app x.fiber ≫
        (F.map k.op.toLoc).toFunctor.map (inv p.fiber)) ≫
        ((F.map k.op.toLoc).toFunctor.map p.fiber ≫ K.inv.toNatTrans.app x.fiber) =
        𝟙 ((F.map (p.base.op.toLoc ≫ k.op.toLoc)).toFunctor.obj x.fiber) := by
      rw [Category.assoc, ← Category.assoc ((F.map k.op.toLoc).toFunctor.map (inv p.fiber))
        ((F.map k.op.toLoc).toFunctor.map p.fiber) (K.inv.toNatTrans.app x.fiber),
        hBM, Category.id_comp, Cat.Hom.hom_inv_id_toNatTrans_app]
    have hLAB : ((F.map k.op.toLoc).toFunctor.map p.fiber ≫ K.inv.toNatTrans.app x.fiber) ≫
        (K.hom.toNatTrans.app x.fiber ≫
          (F.map k.op.toLoc).toFunctor.map (inv p.fiber)) =
        𝟙 ((F.map k.op.toLoc).toFunctor.obj w.fiber) := by
      rw [Category.assoc, ← Category.assoc (K.inv.toNatTrans.app x.fiber)
        (K.hom.toNatTrans.app x.fiber)
        ((F.map k.op.toLoc).toFunctor.map (inv p.fiber)),
        Cat.Hom.inv_hom_id_toNatTrans_app, Category.id_comp, hMB]
    have hchi : χk.fiber = K.hom.toNatTrans.app x.fiber ≫
        (F.map k.op.toLoc).toFunctor.map (inv p.fiber) := by
      calc χk.fiber = χk.fiber ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = χk.fiber ≫ (((F.map k.op.toLoc).toFunctor.map p.fiber ≫
              K.inv.toNatTrans.app x.fiber) ≫
              (K.hom.toNatTrans.app x.fiber ≫
                (F.map k.op.toLoc).toFunctor.map (inv p.fiber))) := by rw [hLAB]
        _ = (χk.fiber ≫ ((F.map k.op.toLoc).toFunctor.map p.fiber ≫
              K.inv.toNatTrans.app x.fiber)) ≫
              (K.hom.toNatTrans.app x.fiber ≫
                (F.map k.op.toLoc).toFunctor.map (inv p.fiber)) := by
              simp only [Category.assoc]
        _ = 𝟙 ((F.map (p.base.op.toLoc ≫ k.op.toLoc)).toFunctor.obj x.fiber) ≫
              (K.hom.toNatTrans.app x.fiber ≫
                (F.map k.op.toLoc).toFunctor.map (inv p.fiber)) := by rw [hfiber]
        _ = K.hom.toNatTrans.app x.fiber ≫
              (F.map k.op.toLoc).toFunctor.map (inv p.fiber) := Category.id_comp _
    have mapComp'_eqToHom_inv_congr : ∀ {X₂ Y Z : Scheme.{0}} (f₂ : Y ⟶ X₂) (s : Z ⟶ Y)
        (sf₂ : Z ⟶ X₂) (h : sf₂ = s ≫ f₂) (y0 : F.obj ⟨op X₂⟩),
        (F.mapComp' f₂.op.toLoc s.op.toLoc sf₂.op.toLoc
          (by simp only [h, ← Quiver.Hom.comp_toLoc, ← op_comp])).inv.toNatTrans.app y0 ≫
          eqToHom (congrArg (fun k => (F.map k.op.toLoc).toFunctor.obj y0) h) =
        (F.mapComp' f₂.op.toLoc s.op.toLoc (s ≫ f₂).op.toLoc rfl).inv.toNatTrans.app y0 := by
      intro X₂ Y Z f₂ s sf₂ h y0
      subst h
      exact Category.comp_id _
    let M := F.mapComp' (p.base ≫ b).op.toLoc k.op.toLoc
      ((k ≫ p.base) ≫ b).op.toLoc (by
        rw [← Quiver.Hom.comp_toLoc]
        exact congrArg (fun q : T' ⟶ y.base => q.op.toLoc) hs)
    have hMinv_raw := mapComp'_eqToHom_inv_congr (X₂ := y.base)
      (p.base ≫ b) k ((k ≫ p.base) ≫ b) hs.symm y.fiber
    have hMinv : M.inv.toNatTrans.app y.fiber ≫
        eqToHom (congrArg (fun q : T' ⟶ y.base =>
          (F.map q.op.toLoc).toFunctor.obj y.fiber) hs.symm) =
        Kt.inv.toNatTrans.app y.fiber := by
      have hKt : (F.mapComp' (p.base ≫ b).op.toLoc k.op.toLoc
          (k ≫ (p.base ≫ b)).op.toLoc rfl) = Kt := by
        dsimp only [Kt]
        exact F.mapComp'_eq_mapComp _ _
      have h := hMinv_raw
      change M.inv.toNatTrans.app y.fiber ≫
          eqToHom (congrArg (fun q : T' ⟶ y.base =>
            (F.map q.op.toLoc).toFunctor.obj y.fiber) hs.symm) =
        (F.mapComp' (p.base ≫ b).op.toLoc k.op.toLoc
          (k ≫ (p.base ≫ b)).op.toLoc rfl).inv.toNatTrans.app y.fiber at h
      rw [hKt] at h
      exact h
    have hcancel : eqToHom (congrArg (fun q : T' ⟶ y.base =>
          (F.map q.op.toLoc).toFunctor.obj y.fiber) hs.symm) ≫
        eqToHom (congrArg (fun q : T' ⟶ y.base =>
          (F.map q.op.toLoc).toFunctor.obj y.fiber) hs) = 𝟙 _ := by
      rw [eqToHom_trans]
      simp
    have hMinv_eq : M.inv.toNatTrans.app y.fiber =
        Kt.inv.toNatTrans.app y.fiber ≫
          eqToHom (congrArg (fun q : T' ⟶ y.base =>
            (F.map q.op.toLoc).toFunctor.obj y.fiber) hs) := by
      calc M.inv.toNatTrans.app y.fiber
          = M.inv.toNatTrans.app y.fiber ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = M.inv.toNatTrans.app y.fiber ≫
              (eqToHom (congrArg (fun q : T' ⟶ y.base =>
                (F.map q.op.toLoc).toFunctor.obj y.fiber) hs.symm) ≫
              eqToHom (congrArg (fun q : T' ⟶ y.base =>
                (F.map q.op.toLoc).toFunctor.obj y.fiber) hs)) := by rw [hcancel]
        _ = (M.inv.toNatTrans.app y.fiber ≫
              eqToHom (congrArg (fun q : T' ⟶ y.base =>
                (F.map q.op.toLoc).toFunctor.obj y.fiber) hs.symm)) ≫
              eqToHom (congrArg (fun q : T' ⟶ y.base =>
                (F.map q.op.toLoc).toFunctor.obj y.fiber) hs) :=
              (Category.assoc _ _ _).symm
        _ = Kt.inv.toNatTrans.app y.fiber ≫
              eqToHom (congrArg (fun q : T' ⟶ y.base =>
                (F.map q.op.toLoc).toFunctor.obj y.fiber) hs) := by rw [hMinv]
    have hformula := CategoryTheory.Pseudofunctor.mapComp'₀₁₃_hom_app (F := F)
      (f₀₁ := b.op.toLoc) (f₁₂ := p.base.op.toLoc) (f₂₃ := k.op.toLoc)
      (f₀₂ := (p.base ≫ b).op.toLoc) (f₁₃ := (k ≫ p.base).op.toLoc)
      (f := ((k ≫ p.base) ≫ b).op.toLoc) rfl rfl rfl y.fiber
    have hAs :
        (F.mapComp b.op.toLoc (k ≫ p.base).op.toLoc).hom.toNatTrans.app y.fiber =
        M.hom.toNatTrans.app y.fiber ≫
          (F.map k.op.toLoc).toFunctor.map
            ((F.mapComp b.op.toLoc p.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
          K.inv.toNatTrans.app N := by
      have h1 : (F.mapComp' b.op.toLoc (k ≫ p.base).op.toLoc
          (((k ≫ p.base) ≫ b).op.toLoc) (by rfl)) =
          F.mapComp b.op.toLoc (k ≫ p.base).op.toLoc := by
        exact F.mapComp'_eq_mapComp _ _
      have h3 : (F.mapComp' b.op.toLoc p.base.op.toLoc
          ((p.base ≫ b).op.toLoc) (by rfl)) =
          F.mapComp b.op.toLoc p.base.op.toLoc := by
        exact F.mapComp'_eq_mapComp _ _
      have h4 : (F.mapComp' p.base.op.toLoc k.op.toLoc
          ((k ≫ p.base).op.toLoc) (by rfl)) =
          F.mapComp p.base.op.toLoc k.op.toLoc := by
        exact F.mapComp'_eq_mapComp _ _
      have h := hformula
      rw [h1, h3, h4] at h
      simpa only [M, K, N, Category.assoc] using h
    have hcoh :
        (F.map k.op.toLoc).toFunctor.map
            ((F.mapComp b.op.toLoc p.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
          K.inv.toNatTrans.app N =
        Kt.inv.toNatTrans.app y.fiber ≫
          eqToHom (congrArg (fun q : T' ⟶ y.base =>
            (F.map q.op.toLoc).toFunctor.obj y.fiber) hs) ≫
          (F.mapComp b.op.toLoc (k ≫ p.base).op.toLoc).hom.toNatTrans.app y.fiber := by
      have hMinv_id : M.inv.toNatTrans.app y.fiber ≫ M.hom.toNatTrans.app y.fiber = 𝟙 _ :=
        Cat.Hom.inv_hom_id_toNatTrans_app M y.fiber
      calc (F.map k.op.toLoc).toFunctor.map
              ((F.mapComp b.op.toLoc p.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
            K.inv.toNatTrans.app N
          = 𝟙 _ ≫ ((F.map k.op.toLoc).toFunctor.map
              ((F.mapComp b.op.toLoc p.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
              K.inv.toNatTrans.app N) := (Category.id_comp _).symm
        _ = (M.inv.toNatTrans.app y.fiber ≫ M.hom.toNatTrans.app y.fiber) ≫
              ((F.map k.op.toLoc).toFunctor.map
                ((F.mapComp b.op.toLoc p.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
                K.inv.toNatTrans.app N) := by
              rw [hMinv_id]
              simp only [Category.id_comp]
        _ = M.inv.toNatTrans.app y.fiber ≫ (M.hom.toNatTrans.app y.fiber ≫
              ((F.map k.op.toLoc).toFunctor.map
                ((F.mapComp b.op.toLoc p.base.op.toLoc).hom.toNatTrans.app y.fiber) ≫
                K.inv.toNatTrans.app N)) := Category.assoc _ _ _
        _ = M.inv.toNatTrans.app y.fiber ≫
              (F.mapComp b.op.toLoc (k ≫ p.base).op.toLoc).hom.toNatTrans.app y.fiber := by
              rw [← hAs]
        _ = (Kt.inv.toNatTrans.app y.fiber ≫
              eqToHom (congrArg (fun q : T' ⟶ y.base =>
                (F.map q.op.toLoc).toFunctor.obj y.fiber) hs)) ≫
              (F.mapComp b.op.toLoc (k ≫ p.base).op.toLoc).hom.toNatTrans.app y.fiber := by
              rw [hMinv_eq]
        _ = Kt.inv.toNatTrans.app y.fiber ≫
              eqToHom (congrArg (fun q : T' ⟶ y.base =>
                (F.map q.op.toLoc).toFunctor.obj y.fiber) hs) ≫
              (F.mapComp b.op.toLoc (k ≫ p.base).op.toLoc).hom.toNatTrans.app y.fiber :=
              Category.assoc _ _ _
    have hPull : pullHom (F := F) (M₁ := x.fiber) (M₂ := N) φ0 k
        (k ≫ p.base) (k ≫ p.base) rfl rfl =
        K.hom.toNatTrans.app x.fiber ≫
          (F.map k.op.toLoc).toFunctor.map φ0 ≫ K.inv.toNatTrans.app N := by
      simp only [pullHom, K]
      have h1 : (F.mapComp' p.base.op.toLoc k.op.toLoc
          ((k ≫ p.base).op.toLoc) rfl) =
          F.mapComp p.base.op.toLoc k.op.toLoc := by
        exact F.mapComp'_eq_mapComp _ _
      rw [h1]
    rw [hPull]
    simp only [φ0, Functor.map_comp, Category.assoc]
    rw [← Category.assoc, ← hchi]
    simp only [categoryStruct_comp_fiber]
    simp only [Category.assoc]
    rw [hcoh]
  have hψ_indep : ∀ ⦃T' : Scheme.{0}⦄ (a : T' ⟶ x.base)
      (k₁ k₂ : T' ⟶ w.base)
      (h₁ : k₁ ≫ p.base = a) (h₂ : k₂ ≫ p.base = a),
      pullHom (F := F) (M₁ := x.fiber) (M₂ := N) φ0 k₁ a a h₁ h₁ =
        pullHom (F := F) (M₁ := x.fiber) (M₂ := N) φ0 k₂ a a h₂ h₂ := by
    intro T' a k₁ k₂ h₁ h₂
    let canon : (⟨T', (F.map a.op.toLoc).toFunctor.obj x.fiber⟩ : F.CoGrothendieck) ⟶ x :=
      ⟨a, 𝟙 (F.map a.op.toLoc).toFunctor.obj x.fiber⟩
    haveI hcart : (forget F).IsStronglyCartesian p.base p :=
      isStronglyCartesian_of_isIso_fiber p
    haveI hcanon : (forget F).IsHomLift a canon := by
      simpa [canon, Pseudofunctor.CoGrothendieck.forget_map] using
        (IsHomLift.map (forget F) canon)
    have hu₁ := Functor.IsStronglyCartesian.universal_property (forget F) p.base p
      k₁ a h₁.symm canon
    have hu₁' : ∃ χ : (⟨T', (F.map a.op.toLoc).toFunctor.obj x.fiber⟩ : F.CoGrothendieck) ⟶ w,
        (forget F).IsHomLift k₁ χ ∧ χ ≫ p = canon := hu₁.exists
    let χ₁ : (⟨T', (F.map a.op.toLoc).toFunctor.obj x.fiber⟩ : F.CoGrothendieck) ⟶ w :=
      Classical.choose hu₁'
    have hχ₁spec : (forget F).IsHomLift k₁ χ₁ ∧ χ₁ ≫ p = canon :=
      Classical.choose_spec hu₁'
    have hχ₁base : χ₁.base = k₁ := by
      haveI : (forget F).IsHomLift k₁ χ₁ := hχ₁spec.1
      have h := IsHomLift.fac' (p := forget F) k₁ χ₁
      rw [Pseudofunctor.CoGrothendieck.forget_map] at h
      have hdom : IsHomLift.domain_eq (forget F) k₁ χ₁ = rfl := Subsingleton.elim _ _
      have hcod : IsHomLift.codomain_eq (forget F) k₁ χ₁ = rfl := Subsingleton.elim _ _
      rw [hdom, hcod] at h
      simpa using h
    have hχ₁fac : χ₁ ≫ p = canon := hχ₁spec.2
    have hu₂ := Functor.IsStronglyCartesian.universal_property (forget F) p.base p
      k₂ a h₂.symm canon
    have hu₂' : ∃ χ : (⟨T', (F.map a.op.toLoc).toFunctor.obj x.fiber⟩ : F.CoGrothendieck) ⟶ w,
        (forget F).IsHomLift k₂ χ ∧ χ ≫ p = canon := hu₂.exists
    let χ₂ : (⟨T', (F.map a.op.toLoc).toFunctor.obj x.fiber⟩ : F.CoGrothendieck) ⟶ w :=
      Classical.choose hu₂'
    have hχ₂spec : (forget F).IsHomLift k₂ χ₂ ∧ χ₂ ≫ p = canon :=
      Classical.choose_spec hu₂'
    have hχ₂base : χ₂.base = k₂ := by
      haveI : (forget F).IsHomLift k₂ χ₂ := hχ₂spec.1
      have h := IsHomLift.fac' (p := forget F) k₂ χ₂
      rw [Pseudofunctor.CoGrothendieck.forget_map] at h
      have hdom : IsHomLift.domain_eq (forget F) k₂ χ₂ = rfl := Subsingleton.elim _ _
      have hcod : IsHomLift.codomain_eq (forget F) k₂ χ₂ = rfl := Subsingleton.elim _ _
      rw [hdom, hcod] at h
      simpa using h
    have hχ₂fac : χ₂ ≫ p = canon := hχ₂spec.2
    obtain ⟨hs₁, h₁key⟩ := h_key a k₁ h₁ χ₁ hχ₁base hχ₁fac
    obtain ⟨hs₂, h₂key⟩ := h_key a k₂ h₂ χ₂ hχ₂base hχ₂fac
    have hst : χ₁ ≫ t' = χ₂ ≫ t' :=
      hdesc' ⟨T', (F.map a.op.toLoc).toFunctor.obj x.fiber⟩ χ₁ χ₂
        (by rw [hχ₁fac, hχ₂fac])
    rw [h₁key, h₂key]
    have hΦ : ∀ (s₁ s₂ : (⟨T', (F.map a.op.toLoc).toFunctor.obj x.fiber⟩ : F.CoGrothendieck) ⟶ y)
        (hs₁ : s₁.base = a ≫ b) (hs₂ : s₂.base = a ≫ b),
        s₁ = s₂ →
        s₁.fiber ≫ eqToHom (congrArg (fun q : T' ⟶ y.base =>
          (F.map q.op.toLoc).toFunctor.obj y.fiber) hs₁) ≫
          (F.mapComp b.op.toLoc a.op.toLoc).hom.toNatTrans.app y.fiber =
        s₂.fiber ≫ eqToHom (congrArg (fun q : T' ⟶ y.base =>
          (F.map q.op.toLoc).toFunctor.obj y.fiber) hs₂) ≫
          (F.mapComp b.op.toLoc a.op.toLoc).hom.toNatTrans.app y.fiber := by
      intro s₁ s₂ hs₁ hs₂ h
      cases h
      have hproof : hs₁ = hs₂ := Subsingleton.elim _ _
      rw [hproof]
    exact hΦ (χ₁ ≫ t') (χ₂ ≫ t') hs₁ hs₂ hst
  have hψK : ∀ ⦃T' : Scheme.{0}⦄ (a : T' ⟶ x.base) (ha : S a)
      (k : T' ⟶ w.base) (hk : k ≫ p.base = a),
      ψ a ha = pullHom (F := F) (M₁ := x.fiber) (M₂ := N) φ0 k a a hk hk := by
    intro T' a ha k hk
    exact hψ_indep a (Classical.choose (fact a ha)) k
      (Classical.choose_spec (fact a ha)) hk
  have hψ : ∀ ⦃T' T'' : Scheme.{0}⦄ (a : T' ⟶ x.base) (b' : T'' ⟶ T') (ha : S a),
      pullHom (F := F) (ψ a ha) b' (b' ≫ a) (b' ≫ a) rfl rfl =
        ψ (b' ≫ a) (S.downward_closed ha b') := by
    intro T' T'' a b' ha
    let k0 := Classical.choose (fact a ha)
    have hk0 : k0 ≫ p.base = a := Classical.choose_spec (fact a ha)
    let ha' : S (b' ≫ a) := S.downward_closed ha b'
    let k1 := Classical.choose (fact (b' ≫ a) ha')
    have hk1 : k1 ≫ p.base = b' ≫ a := Classical.choose_spec (fact (b' ≫ a) ha')
    have hcomp : (b' ≫ k0) ≫ p.base = b' ≫ a := by
      rw [Category.assoc, hk0]
    rw [hψK a ha k0 hk0, hψK (b' ≫ a) ha' k1 hk1]
    calc
      pullHom (F := F) (M₁ := x.fiber) (M₂ := N)
          (pullHom (F := F) (M₁ := x.fiber) (M₂ := N) φ0 k0 a a hk0 hk0)
          b' (b' ≫ a) (b' ≫ a) rfl rfl
          = pullHom (F := F) (M₁ := x.fiber) (M₂ := N) φ0
              (b' ≫ k0) (b' ≫ a) (b' ≫ a) hcomp hcomp := by
            have h := pullHom_pullHom (F := F) (M₁ := x.fiber) (M₂ := N)
              (f₁ := p.base) (f₂ := p.base) φ0 k0 a a b' (b' ≫ a) (b' ≫ a)
              hk0 hk0 rfl rfl
            simpa using h
      _ = pullHom (F := F) (M₁ := x.fiber) (M₂ := N) φ0
              k1 (b' ≫ a) (b' ≫ a) hk1 hk1 :=
            hψ_indep (b' ≫ a) (b' ≫ k0) k1 hcomp hk1
  obtain ⟨m, hm⟩ := exists_hom_of_prestack (C := Scheme.{0}) Scheme.fppfTopology
    F x.fiber N S hS ψ hψ
  refine ⟨⟨b, m⟩, rfl, ?_⟩
  have ha_p : S p.base := by
    rw [Sieve.generate_apply]
    exact ⟨w.base, 𝟙 w.base, p.base, Presieve.singleton_self p.base,
      Category.id_comp p.base⟩
  have hψp : ψ p.base ha_p =
      pullHom (F := F) (M₁ := x.fiber) (M₂ := N) φ0 (𝟙 w.base)
        p.base p.base (Category.id_comp p.base) (Category.id_comp p.base) :=
    hψK p.base ha_p (𝟙 w.base) (Category.id_comp p.base)
  have hφ0 : pullHom (F := F) (M₁ := x.fiber) (M₂ := N) φ0 (𝟙 w.base)
      p.base p.base (Category.id_comp p.base) (Category.id_comp p.base) = φ0 := by
    simp
  have hmapm : (F.map p.base.op.toLoc).toFunctor.map m = φ0 := by
    rw [hm p.base ha_p, hψp, hφ0]
  apply Hom.ext (p ≫ (⟨b, m⟩ : x ⟶ y)) t' rfl
  simp only [categoryStruct_comp_fiber, hmapm, φ0, Category.assoc]
  dsimp only [t']
  rw [← Category.assoc, IsIso.hom_inv_id p.fiber, Category.id_comp]
  rw [Cat.Hom.hom_inv_id_toNatTrans_app (F.mapComp b.op.toLoc p.base.op.toLoc) y.fiber]
  simp

end HodgeAtoms.Stack

end
