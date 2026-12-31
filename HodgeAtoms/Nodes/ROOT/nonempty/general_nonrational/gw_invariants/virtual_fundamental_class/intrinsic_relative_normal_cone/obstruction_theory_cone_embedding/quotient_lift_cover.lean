module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_term_quasi_iso_slice_fp
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Abelian.Exact
import StacksFrontier.CategoryTheory.Sites.AbelianSheavesAbelian

import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Algebra.Category.Grp.Limits
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.FormalGlueingKernelStalkChase

public section

universe w

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

/-- To cover the slice by sections of the preimage sheaf it suffices to lift
the classes of the local torsor sections, without surjectivity on all classes. -/
theorem twoTermEssSurjFpSheaf_coversTop_of_class
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [J.HasSheafCompose (forget AddCommGrpCat.{w})]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (U : C) (y : QuotientObject (J.over U) (A'.over U) (B'.over U)
      ((J.overPullback AddCommGrpCat U).map d'))
    (hc : ∀ (V : Over U) (p : y.torsor.sheaf.obj.obj (op V)),
      ∃ c : (cokernel d).obj.obj (op V.left),
        (cokernel.map d d' φ₀ φ₁ comm.symm).hom.app (op V.left) c =
          (cokernel.π d').hom.app (op V.left) (y.toB V p)) :
    (J.over U).CoversTop
      fun W : {W : Over U // Nonempty
        ((twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.obj (op W))} ↦
        W.val := by
  have hsub {M N : AddCommGrpCat.{w}} (f : M ⟶ N) (a b : M) :
      f (a - b) = f a - f b := f.hom.map_sub a b
  intro W
  refine (J.over U).transitive (y.torsor.coversTop W) _ ?_
  rintro V g ⟨Z, ⟨h⟩⟩
  obtain ⟨p₀⟩ := Z.2
  let p := y.torsor.sheaf.obj.map h.op p₀
  obtain ⟨c, hc⟩ := hc V p
  let m := cokernel.map d d' φ₀ φ₁ comm.symm
  have hπ : Sheaf.IsLocallySurjective (cokernel.π d) :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{w} _).2 inferInstance
  have hs := Presheaf.imageSieve_mem J (cokernel.π d).hom c
  refine (J.over U).transitive (J.overEquiv_symm_mem_over V _ hs) _ ?_
  intro T k hk
  obtain ⟨b, hb⟩ := (Sieve.overEquiv_symm_iff _ k).1 hk
  let r := y.torsor.sheaf.obj.map k.op p
  let v : B'.obj.obj (op T.left) := y.toB T r
  let x : B'.obj.obj (op T.left) := v - φ₁.hom.app (op T.left) b
  have hx : (cokernel.π d').hom.app (op T.left) x = 0 := by
    have hsq : cokernel.π d ≫ m = φ₁ ≫ cokernel.π d' :=
      cokernel.π_desc d (φ₁ ≫ cokernel.π d')
        (by rw [← Category.assoc, comm, Category.assoc, cokernel.condition, comp_zero])
    have h1 : m.hom.app (op T.left) ((cokernel.π d).hom.app (op T.left) b) =
        (cokernel.π d').hom.app (op T.left) (φ₁.hom.app (op T.left) b) :=
      congrArg (fun l : B ⟶ cokernel d' => l.hom.app (op T.left) b) hsq
    have h2 : m.hom.app (op T.left) ((cokernel d).obj.map k.left.op c) =
        (cokernel d').obj.map k.left.op (m.hom.app (op V.left) c) :=
      ConcreteCategory.congr_hom (m.hom.naturality k.left.op) c
    have h3 : B'.obj.map k.left.op (y.toB V p) = y.toB T r := y.toB_natural k p
    change m.hom.app (op V.left) c = _ at hc
    change (cokernel.π d).hom.app (op T.left) b = (cokernel d).obj.map k.left.op c at hb
    have h4 : (cokernel.π d').hom.app (op T.left) v =
        (cokernel d').obj.map k.left.op ((cokernel.π d').hom.app (op V.left) (y.toB V p)) := by
      dsimp only [v]
      rw [← h3]
      exact ConcreteCategory.congr_hom ((cokernel.π d').hom.naturality k.left.op) (y.toB V p)
    dsimp only [x]
    rw [hsub, sub_eq_zero, ← h1, hb, h2, hc, h4]
  have ht := Stacks.AbelianSheaves.imageSieve_mem_of_exact _ (ShortComplex.exact_cokernel d')
    T.left x hx
  refine (J.over U).superset_covering ?_ (J.overEquiv_symm_mem_over T _ ht)
  intro L l hl
  obtain ⟨a, ha⟩ := (Sieve.overEquiv_symm_iff _ l).1 hl
  let q : (twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
      ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.obj (op L) :=
    ⟨(abelianSheafToGrpSheafObjEquiv (A'.over U) (op L) (Multiplicative.ofAdd (-a)) •
        y.torsor.sheaf.obj.map l.op r, B.obj.map l.left.op b), by
      rw [y.equivariant L (-a) _, ← y.toB_natural l r]
      change d'.hom.app (op L.left) (-a) + B'.obj.map l.left.op (y.toB T r) =
        φ₁.hom.app (op L.left) (B.obj.map l.left.op b)
      change d'.hom.app (op L.left) a = B'.obj.map l.left.op x at ha
      have hn : φ₁.hom.app (op L.left) (B.obj.map l.left.op b) =
          B'.obj.map l.left.op (φ₁.hom.app (op T.left) b) :=
        ConcreteCategory.congr_hom (φ₁.hom.naturality l.left.op) b
      rw [(d'.hom.app (op L.left)).hom.map_neg, ha, hn]
      have cancel {M N : AddCommGrpCat.{w}} (f : M ⟶ N) (s t : M) :
          -f (s - t) + f s = f t := by
        rw [hsub]
        abel
      exact cancel (B'.obj.map l.left.op) v (φ₁.hom.app (op T.left) b)⟩
  exact ⟨⟨L, ⟨q⟩⟩, ⟨𝟙 L⟩⟩

/-- The action on the fibre product of a target torsor and the source right
term is simply transitive for a kernel isomorphism and cokernel monomorphism. -/
theorem twoTermEssSurjFpSheaf_bijective_of_mono
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm))
    (hcoker : Mono (Limits.cokernel.map d d' φ₀ φ₁ comm.symm))
    (U : C) (y : QuotientObject (J.over U) (A'.over U) (B'.over U)
      ((J.overPullback AddCommGrpCat U).map d'))
    (W : (Over U)ᵒᵖ) :
    Function.Bijective fun x :
      ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj W ×
        (twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.obj W ↦
        (twoTermEssSurjFpSmulAdd ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁)
          ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk comm)).w y
          ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm x.1).toAdd x.2, x.2) := by
  have hsub {M N : AddCommGrpCat.{w}} (f : M ⟶ N) (a b : M) :
      f (a - b) = f a - f b := f.hom.map_sub a b
  let Γ := sheafToPresheaf J AddCommGrpCat.{w} ⋙
    (CategoryTheory.evaluation _ _).obj (op W.unop.left) ⋙ forget AddCommGrpCat.{w}
  have hp := Stacks.CategoryTheory.Limits.isPullback_of_isIso_kernelMap_of_mono_cokernelMap
    comm hker hcoker
  obtain ⟨_, hinj, hsurj⟩ := (Types.isPullback_iff _ _ _ _).mp (Γ.map_isPullback hp)
  constructor
  · rintro ⟨g₁, q₁⟩ ⟨g₂, q₂⟩ heq
    have hq : q₁ = q₂ := congrArg Prod.snd heq
    subst hq
    have h1 := congrArg (fun t => t.1.1.1) heq
    have h2 := congrArg (fun t => t.1.1.2) heq
    let a₁ : A.obj.obj (op W.unop.left) := ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm g₁).toAdd
    let a₂ : A.obj.obj (op W.unop.left) := ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm g₂).toAdd
    let b0 : B.obj.obj (op W.unop.left) := q₁.1.2
    have hd : d.hom.app (op W.unop.left) a₁ = d.hom.app (op W.unop.left) a₂ :=
      add_right_cancel (show d.hom.app (op W.unop.left) a₁ + b0 =
        d.hom.app (op W.unop.left) a₂ + b0 from h2)
    have hφ : φ₀.hom.app (op W.unop.left) a₁ = φ₀.hom.app (op W.unop.left) a₂ := by
      have hpair := ((y.torsor.bijective W).1 (a₁ := (abelianSheafToGrpSheafObjEquiv (A'.over U) W
          (Multiplicative.ofAdd (φ₀.hom.app (op W.unop.left) a₁)), q₁.1.1))
        (a₂ := (abelianSheafToGrpSheafObjEquiv (A'.over U) W
          (Multiplicative.ofAdd (φ₀.hom.app (op W.unop.left) a₂)), q₁.1.1))
        (Prod.ext h1 rfl))
      have hEq : φ₀.hom.app (op W.unop.left) a₁ = φ₀.hom.app (op W.unop.left) a₂ :=
        Multiplicative.ofAdd.injective
          ((abelianSheafToGrpSheafObjEquiv (A'.over U) W).injective (congrArg Prod.fst hpair))
      exact hEq
    have ha : a₁ = a₂ := hinj a₁ a₂ ⟨hφ, hd⟩
    have hg : g₁ = g₂ := by
      apply (abelianSheafToGrpSheafObjEquiv (A.over U) W).symm.injective
      exact Multiplicative.toAdd.injective ha
    exact Prod.ext hg rfl
  · rintro ⟨q₁, q₂⟩
    obtain ⟨⟨g', r⟩, hgr⟩ := (y.torsor.bijective W).2 (q₁.1.1, q₂.1.1)
    have hr : r = q₂.1.1 := congrArg Prod.snd hgr
    have hg'p : g' • q₂.1.1 = q₁.1.1 := by rw [← hr]; exact congrArg Prod.fst hgr
    let a' : A'.obj.obj (op W.unop.left) :=
      ((abelianSheafToGrpSheafObjEquiv (A'.over U) W).symm g').toAdd
    have hg'_eq : g' = abelianSheafToGrpSheafObjEquiv (A'.over U) W (Multiplicative.ofAdd a') := by
      dsimp only [a']; rw [ofAdd_toAdd, MulEquiv.apply_symm_apply]
    let b1 : B.obj.obj (op W.unop.left) := q₁.1.2
    let b2 : B.obj.obj (op W.unop.left) := q₂.1.2
    have hdiff : φ₁.hom.app (op W.unop.left) (b1 - b2) = d'.hom.app (op W.unop.left) a' := by
      have heq := y.equivariant W.unop a' q₂.1.1
      rw [← hg'_eq, hg'p] at heq
      have hq1 : y.toB W.unop q₁.1.1 = φ₁.hom.app (op W.unop.left) b1 := q₁.2
      have hq2 : y.toB W.unop q₂.1.1 = φ₁.hom.app (op W.unop.left) b2 := q₂.2
      rw [hq1, hq2] at heq
      change φ₁.hom.app (op W.unop.left) b1 =
        d'.hom.app (op W.unop.left) a' + φ₁.hom.app (op W.unop.left) b2 at heq
      rw [hsub, heq]
      abel
    obtain ⟨a, hφa, hda⟩ := hsurj a' (b1 - b2) hdiff.symm
    change φ₀.hom.app (op W.unop.left) a = a' at hφa
    change d.hom.app (op W.unop.left) a = b1 - b2 at hda
    refine ⟨(abelianSheafToGrpSheafObjEquiv (A.over U) W (Multiplicative.ofAdd a), q₂), ?_⟩
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) rfl
    · change abelianSheafToGrpSheafObjEquiv (A'.over U) W
          (Multiplicative.ofAdd (φ₀.hom.app (op W.unop.left)
            ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm
              (abelianSheafToGrpSheafObjEquiv (A.over U) W (Multiplicative.ofAdd a))).toAdd)) • q₂.1.1 =
        q₁.1.1
      rw [MulEquiv.symm_apply_apply]
      change abelianSheafToGrpSheafObjEquiv (A'.over U) W
          (Multiplicative.ofAdd (φ₀.hom.app (op W.unop.left) a)) • q₂.1.1 = q₁.1.1
      rw [hφa, ← hg'_eq, hg'p]
    · change d.hom.app (op W.unop.left)
          ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm
            (abelianSheafToGrpSheafObjEquiv (A.over U) W (Multiplicative.ofAdd a))).toAdd + b2 = b1
      rw [MulEquiv.symm_apply_apply]
      change d.hom.app (op W.unop.left) a + b2 = b1
      rw [hda, sub_add_cancel]

end HodgeAtoms.Stack
