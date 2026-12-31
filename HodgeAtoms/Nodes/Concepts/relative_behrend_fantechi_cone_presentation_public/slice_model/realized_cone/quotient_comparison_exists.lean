module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.quotient_comparison
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.torsor_transport
import Mathlib.CategoryTheory.Comma.Over.Basic
import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous

/-!
# Every quotient object is compared with one on the other site

Over an equivalence `H` of sites which respects the topologies in both directions, and with sheaves
that have the same sections along `H`, every object of `[B'/A']` is compared with an object of
`[B/A]`, and every object of `[B/A]` with an object of `[B'/A']`.
-/

public section

universe w v u w' v' u'

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A B : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
  {C' : Type u'} [Category.{v'} C'] {J' : GrothendieckTopology C'}
  {A' B' : Sheaf J' AddCommGrpCat.{w'}} {d' : A' ⟶ B'}
  {H : C ⥤ C'} {c₀ : ∀ S : C, A.obj.obj (op S) ≃+ A'.obj.obj (op (H.obj S))}
  {c₁ : ∀ S : C, B.obj.obj (op S) ≃+ B'.obj.obj (op (H.obj S))}

/-- Every object of `[B'/A']` is compared with an object of `[B/A]`. -/
theorem exists_quotientComparison_left [H.IsEquivalence] [H.IsContinuous J J']
    [H.IsCocontinuous J J']
    (hc₀ : ∀ {S T : C} (f : S ⟶ T) (a : A.obj.obj (op T)),
      c₀ S (A.obj.map f.op a) = A'.obj.map (H.map f).op (c₀ T a))
    (hc₁ : ∀ {S T : C} (f : S ⟶ T) (b : B.obj.obj (op T)),
      c₁ S (B.obj.map f.op b) = B'.obj.map (H.map f).op (c₁ T b))
    (hd : ∀ (S : C) (a : A.obj.obj (op S)),
      c₁ S (d.hom.app (op S) a) = d'.hom.app (op (H.obj S)) (c₀ S a))
    (y' : (abelianQuotientStack J' A' B' d').CoGrothendieck) :
    ∃ y : (abelianQuotientStack J A B d).CoGrothendieck,
      Nonempty (QuotientComparison H c₀ c₁ y y') := by
  let U : C := H.objPreimage y'.base
  let e : H.obj U ≅ y'.base := H.objObjPreimageIso y'.base
  let F : Over U ⥤ Over y'.base := Over.post H ⋙ Over.map e.hom
  have : (Over.post (X := U) H).IsContinuous (J.over U) (J'.over (H.obj U)) :=
    Stacks.CategoryTheory.Functor.isContinuous_overPost J J' H U
  have : F.IsContinuous (J.over U) (J'.over y'.base) :=
    CategoryTheory.Functor.isContinuous_comp _ _ (J.over U) (J'.over (H.obj U)) (J'.over y'.base)
  have : F.IsCocontinuous (J.over U) (J'.over y'.base) :=
    CategoryTheory.isCocontinuous_comp _ _ (J.over U) (J'.over (H.obj U))
  obtain ⟨Q, θ, hn, hs, hB⟩ := exists_quotientObject_pullback (A := A.over U) (B := B.over U)
    (d := (J.overPullback AddCommGrpCat U).map d) (A' := A'.over y'.base) (B' := B'.over y'.base)
    (d' := (J'.overPullback AddCommGrpCat y'.base).map d') F
    (fun W => (c₀ W.left).symm)
    (fun {W W'} f x => (c₀ W.left).injective (((c₀ W.left).apply_symm_apply _).trans
      ((congrArg (A'.obj.map (H.map f.left).op) ((c₀ W'.left).apply_symm_apply x).symm).trans
        (hc₀ f.left _).symm)))
    (fun W => (c₁ W.left).symm.toAddMonoidHom)
    (fun {W W'} f x => (c₁ W.left).injective (((c₁ W.left).apply_symm_apply _).trans
      ((congrArg (B'.obj.map (H.map f.left).op) ((c₁ W'.left).apply_symm_apply x).symm).trans
        (hc₁ f.left _).symm)))
    (fun W x => (c₁ W.left).injective (((c₁ W.left).apply_symm_apply _).trans
      ((congrArg (d'.hom.app (op (H.obj W.left))) ((c₀ W.left).apply_symm_apply x).symm).trans
        (hd W.left _).symm)))
    (show sliceQuotientObjects J' A' B' d' y'.base from y'.fiber)
  refine ⟨⟨U, Q⟩, ⟨⟨e, θ, fun {W W'} f g hg p => ?_, fun W a p => ?_, fun W p => ?_⟩⟩⟩
  · obtain rfl : g = F.map f := Over.OverMorphism.ext hg
    exact hn f p
  · have h := hs W (c₀ W.left a) p
    have ha : (c₀ W.left).symm (c₀ W.left a) = a := (c₀ W.left).symm_apply_apply a
    exact (congrArg (fun x : A.obj.obj (op W.left) => θ W (abelianSheafToGrpSheafObjEquiv
      (A.over U) (op W) (Multiplicative.ofAdd x) • p)) ha.symm).trans h
  · exact (((c₁ W.left).apply_symm_apply _).symm.trans (congrArg (c₁ W.left) (hB W p).symm))

/-- Every object of `[B/A]` is compared with an object of `[B'/A']`. -/
theorem exists_quotientComparison_right [H.IsEquivalence] [H.inv.IsContinuous J' J]
    [H.inv.IsCocontinuous J' J]
    (hc₀ : ∀ {S T : C} (f : S ⟶ T) (a : A.obj.obj (op T)),
      c₀ S (A.obj.map f.op a) = A'.obj.map (H.map f).op (c₀ T a))
    (hc₁ : ∀ {S T : C} (f : S ⟶ T) (b : B.obj.obj (op T)),
      c₁ S (B.obj.map f.op b) = B'.obj.map (H.map f).op (c₁ T b))
    (hd : ∀ (S : C) (a : A.obj.obj (op S)),
      c₁ S (d.hom.app (op S) a) = d'.hom.app (op (H.obj S)) (c₀ S a))
    (y : (abelianQuotientStack J A B d).CoGrothendieck) :
    ∃ y' : (abelianQuotientStack J' A' B' d').CoGrothendieck,
      Nonempty (QuotientComparison H c₀ c₁ y y') := by
  let P := (show sliceQuotientObjects J A B d y.base from y.fiber)
  let E := H.asEquivalence
  let ε (T : C') : T ⟶ H.obj (H.inv.obj T) := E.counitIso.inv.app T
  let η (S : C) : H.inv.obj (H.obj S) ⟶ S := E.unitIso.inv.app S
  have hε {T T' : C'} (f : T ⟶ T') : ε T ≫ H.map (H.inv.map f) = f ≫ ε T' :=
    (E.counitIso.inv.naturality f).symm
  have hη {S S' : C} (f : S ⟶ S') : η S ≫ f = H.inv.map (H.map f) ≫ η S' :=
    (E.unitIso.inv.naturality f).symm
  have hεη (S : C) : ε (H.obj S) ≫ H.map (η S) = 𝟙 _ := E.counitInv_functor_comp S
  let F : Over (H.obj y.base) ⥤ Over y.base := Over.post H.inv ⋙ Over.map (η y.base)
  have : (Over.post (X := H.obj y.base) H.inv).IsContinuous (J'.over (H.obj y.base))
      (J.over (H.inv.obj (H.obj y.base))) :=
    Stacks.CategoryTheory.Functor.isContinuous_overPost J' J H.inv (H.obj y.base)
  have : F.IsContinuous (J'.over (H.obj y.base)) (J.over y.base) :=
    CategoryTheory.Functor.isContinuous_comp _ _ (J'.over (H.obj y.base))
      (J.over (H.inv.obj (H.obj y.base))) (J.over y.base)
  have : F.IsCocontinuous (J'.over (H.obj y.base)) (J.over y.base) :=
    CategoryTheory.isCocontinuous_comp _ _ (J'.over (H.obj y.base))
      (J.over (H.inv.obj (H.obj y.base)))
  let κ (G : C'ᵒᵖ ⥤ AddCommGrpCat.{w'}) (T : C') : G.obj (op (H.obj (H.inv.obj T))) ≃+
      G.obj (op T) := (G.mapIso (E.counitIso.app T).symm.op).addCommGroupIsoToAddEquiv
  have hκ (G : C'ᵒᵖ ⥤ AddCommGrpCat.{w'}) (T : C') (x) : κ G T x = G.map (ε T).op x := rfl
  have hκn (G : C'ᵒᵖ ⥤ AddCommGrpCat.{w'}) {T T' : C'} (f : T ⟶ T') (x) :
      κ G T (G.map (H.map (H.inv.map f)).op x) = G.map f.op (κ G T' x) := by
    rw [hκ, hκ]
    refine (ConcreteCategory.congr_hom (G.map_comp _ _) x).symm.trans
      (Eq.trans ?_ (ConcreteCategory.congr_hom (G.map_comp _ _) x))
    exact congrArg (fun t => G.map (Quiver.Hom.op t) x) (hε f)
  have hκη (G : C'ᵒᵖ ⥤ AddCommGrpCat.{w'}) (S : C) (x : G.obj (op (H.obj S))) :
      κ G (H.obj S) (G.map (H.map (η S)).op x) = x := by
    rw [hκ]
    refine (ConcreteCategory.congr_hom (G.map_comp _ _) x).symm.trans ?_
    refine (congrArg (fun t => G.map (Quiver.Hom.op t) x) (hεη S)).trans ?_
    exact ConcreteCategory.congr_hom (G.map_id (op (H.obj S))) x
  obtain ⟨Q, θ, hn, hs, hB⟩ := exists_quotientObject_pullback (A := A'.over (H.obj y.base))
    (B := B'.over (H.obj y.base)) (d := (J'.overPullback AddCommGrpCat (H.obj y.base)).map d')
    (A' := A.over y.base) (B' := B.over y.base) (d' := (J.overPullback AddCommGrpCat y.base).map d) F
    (fun T => (c₀ (H.inv.obj T.left)).trans (κ A'.obj T.left))
    (fun {T T'} f x => (congrArg (κ A'.obj T.left) (hc₀ (H.inv.map f.left) x)).trans
      (hκn A'.obj f.left _))
    (fun T => ((c₁ (H.inv.obj T.left)).trans (κ B'.obj T.left)).toAddMonoidHom)
    (fun {T T'} f x => (congrArg (κ B'.obj T.left) (hc₁ (H.inv.map f.left) x)).trans
      (hκn B'.obj f.left _))
    (fun T x => (congrArg (κ B'.obj T.left) (hd (H.inv.obj T.left) x)).trans
      (ConcreteCategory.congr_hom (d'.hom.naturality (ε T.left).op)
        (c₀ (H.inv.obj T.left) x)).symm) P
  let j (W : Over y.base) : F.obj (Over.mk (H.map W.hom ≫ 𝟙 (H.obj y.base))) ≅ W :=
    Over.isoMk (E.unitIso.symm.app W.left) (by
      change η W.left ≫ W.hom = H.inv.map (H.map W.hom ≫ 𝟙 _) ≫ η y.base
      rw [Category.comp_id, hη])
  have hj (W : Over y.base) : (j W).hom.left = η W.left := rfl
  let t (W : Over y.base) : P.torsor.sheaf.obj.obj (op W) ≃ P.torsor.sheaf.obj.obj
      (op (F.obj (Over.mk (H.map W.hom ≫ 𝟙 (H.obj y.base))))) :=
    (P.torsor.sheaf.obj.mapIso (j W).op).toEquiv
  have ht (W : Over y.base) (p) : t W p = P.torsor.sheaf.obj.map (j W).hom.op p := rfl
  refine ⟨⟨H.obj y.base, Q⟩, ⟨⟨Iso.refl _, fun W => (t W).trans (θ _).symm,
    fun {W W'} f g hg p => ?_, fun W a p => ?_, fun W p => ?_⟩⟩⟩
  · refine (θ _).injective (((θ _).apply_symm_apply _).trans (Eq.trans ?_ (hn g _).symm))
    refine Eq.trans ?_ (congrArg (P.torsor.sheaf.obj.map (F.map g).op)
      ((θ _).apply_symm_apply _).symm)
    refine (ConcreteCategory.congr_hom (P.torsor.sheaf.obj.map_comp _ _) p).symm.trans
      (Eq.trans ?_ (ConcreteCategory.congr_hom (P.torsor.sheaf.obj.map_comp _ _) p))
    refine congrArg (fun t => P.torsor.sheaf.obj.map t p) (Quiver.Hom.unop_inj ?_)
    refine Over.OverMorphism.ext ?_
    change η W.left ≫ f.left = H.inv.map g.left ≫ η W'.left
    rw [hg, hη]
  · refine (θ _).injective (((θ _).apply_symm_apply _).trans ?_)
    have h₁ : t W (abelianSheafToGrpSheafObjEquiv (A.over y.base) (op W)
        (Multiplicative.ofAdd a) • p) = abelianSheafToGrpSheafObjEquiv (A.over y.base)
          (op (F.obj (Over.mk (H.map W.hom ≫ 𝟙 (H.obj y.base)))))
          (Multiplicative.ofAdd (show A.obj.obj (op (H.inv.obj (H.obj W.left))) from
            A.obj.map (η W.left).op a)) • t W p :=
      (P.torsor.map_smul (j W).hom.op _ p).trans (congrArg (· • t W p)
        (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (A.over y.base)
          (j W).hom.op (Multiplicative.ofAdd a)))
    have h₂ := hs (Over.mk (H.map W.hom ≫ 𝟙 (H.obj y.base))) (A.obj.map (η W.left).op a)
      ((θ _).symm (t W p))
    have h₃ : ((c₀ (H.inv.obj (H.obj W.left))).trans (κ A'.obj (H.obj W.left)))
        (A.obj.map (η W.left).op a) = c₀ W.left a :=
      (congrArg (κ A'.obj (H.obj W.left)) (hc₀ (η W.left) a)).trans (hκη A'.obj W.left _)
    refine h₁.trans (Eq.trans ?_ (h₂.symm.trans ?_))
    · exact congrArg (_ • ·) ((θ _).apply_symm_apply _).symm
    · exact congrArg (fun x => θ (Over.mk (H.map W.hom ≫ 𝟙 (H.obj y.base)))
        (abelianSheafToGrpSheafObjEquiv (A'.over (H.obj y.base))
          (op (Over.mk (H.map W.hom ≫ 𝟙 (H.obj y.base)))) (Multiplicative.ofAdd x) •
            (θ _).symm (t W p))) h₃
  · refine (hB _ _).trans ?_
    refine (congrArg (fun x => κ B'.obj (H.obj W.left) (c₁ (H.inv.obj (H.obj W.left))
      (P.toB (F.obj (Over.mk (H.map W.hom ≫ 𝟙 (H.obj y.base)))) x)))
        ((θ _).apply_symm_apply (t W p))).trans ?_
    refine (congrArg (fun x => κ B'.obj (H.obj W.left) (c₁ (H.inv.obj (H.obj W.left)) x))
      (P.toB_natural (j W).hom p).symm).trans ?_
    exact (congrArg (κ B'.obj (H.obj W.left)) (hc₁ (η W.left) _)).trans (hκη B'.obj W.left _)

end HodgeAtoms.Stack
