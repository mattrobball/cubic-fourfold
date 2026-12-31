module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.quotient_comparison
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Maps correspond one to one along comparisons of quotient objects

Along two comparisons of objects of `[B/A]` with objects of `[B'/A']` over an equivalence of the
sites, each map on one side corresponds to exactly one map on the other side.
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
  {y z : (abelianQuotientStack J A B d).CoGrothendieck}
  {y' z' : (abelianQuotientStack J' A' B' d').CoGrothendieck}

/-- To compare the effects of two maps it is enough to look at the sections over the images. -/
theorem QuotientComparison.commutes_of_id {r : QuotientComparison H c₀ c₁ y y'}
    {s : QuotientComparison H c₀ c₁ z z'} {m : y ⟶ z} {n : y' ⟶ z'}
    (hb : H.map m.base ≫ s.base.hom = r.base.hom ≫ n.base)
    (h : ∀ {W : Over y.base}
      (p : (show sliceQuotientObjects J A B d y.base from y.fiber).torsor.sheaf.obj.obj (op W)),
      ∃ (q : (show sliceQuotientObjects J A B d z.base from z.fiber).torsor.sheaf.obj.obj
          (op ((Over.map m.base).obj W)))
        (t : (Over.map n.base).obj (Over.mk (H.map W.hom ≫ r.base.hom)) ⟶
          Over.mk (H.map ((Over.map m.base).obj W).hom ≫ s.base.hom)),
        SendsSection m p (𝟙 _) q ∧ t.left = 𝟙 _ ∧ SendsSection n (r.equiv W p) t (s.equiv _ q)) :
    r.Commutes s m n := by
  refine ⟨hb, fun {W} p {W'} u q hq t ht => ?_⟩
  obtain ⟨q₀, t₀, h₀, ht₀, hn⟩ := h p
  have h₁ : SendsSection m p (𝟙 _)
      ((show sliceQuotientObjects J A B d z.base from z.fiber).torsor.sheaf.obj.map u.op q) :=
    SendsSection.of_restrict.2 ((Category.id_comp u).symm ▸ hq)
  obtain rfl := h₀.unique_id h₁
  let g : Over.mk (H.map ((Over.map m.base).obj W).hom ≫ s.base.hom) ⟶
      Over.mk (H.map W'.hom ≫ s.base.hom) :=
    Over.homMk (H.map u.left) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ s.base.hom) ((H.map_comp _ _).symm.trans (congrArg H.map (Over.w u)))))
  rw [s.natural u g rfl q] at hn
  have ht' : t = t₀ ≫ g := Over.OverMorphism.ext
    (ht.trans ((Category.id_comp _).symm.trans (congrArg (· ≫ H.map u.left) ht₀.symm)))
  exact ht' ▸ SendsSection.of_restrict.1 hn

/-- Each map between objects of `[B'/A']` corresponds to exactly one map between the objects of
`[B/A]` compared with them. -/
theorem QuotientComparison.existsUnique_left [H.Full] [H.Faithful]
    (hc₀ : ∀ {S T : C} (f : S ⟶ T) (a : A.obj.obj (op T)),
      c₀ S (A.obj.map f.op a) = A'.obj.map (H.map f).op (c₀ T a))
    (r : QuotientComparison H c₀ c₁ y y') (s : QuotientComparison H c₀ c₁ z z') (n : y' ⟶ z') :
    ∃! m : y ⟶ z, r.Commutes s m n := by
  let P := (show sliceQuotientObjects J A B d y.base from y.fiber)
  let Q := (show sliceQuotientObjects J A B d z.base from z.fiber)
  let P' := (show sliceQuotientObjects J' A' B' d' y'.base from y'.fiber)
  let Q' := (show sliceQuotientObjects J' A' B' d' z'.base from z'.fiber)
  let g : y.base ⟶ z.base := H.preimage (r.base.hom ≫ n.base ≫ s.base.inv)
  have hg : H.map g ≫ s.base.hom = r.base.hom ≫ n.base := by
    rw [H.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hw (W : Over y.base) : H.map (W.hom ≫ g) ≫ s.base.hom =
      (H.map W.hom ≫ r.base.hom) ≫ n.base := by
    rw [H.map_comp, Category.assoc, hg, Category.assoc]
  let k (W : Over y.base) : (Over.map n.base).obj (Over.mk (H.map W.hom ≫ r.base.hom)) ≅
      Over.mk (H.map ((Over.map g).obj W).hom ≫ s.base.hom) :=
    Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (hw W))
  have hk (W : Over y.base) : (k W).hom.left = 𝟙 _ := rfl
  have hex (W : Over y.base) (p : P.torsor.sheaf.obj.obj (op W)) :
      ∃ q : Q.torsor.sheaf.obj.obj (op ((Over.map g).obj W)),
        SendsSection n (r.equiv W p) (k W).hom (s.equiv ((Over.map g).obj W) q) := by
    obtain ⟨q', hq'⟩ := SendsSection.exists n (r.equiv W p)
    refine ⟨(s.equiv ((Over.map g).obj W)).symm (Q'.torsor.sheaf.obj.map (k W).inv.op q'), ?_⟩
    rw [Equiv.apply_symm_apply]
    exact SendsSection.of_restrict.2 ((k W).hom_inv_id.symm ▸ hq')
  choose τ hτ using hex
  obtain ⟨f, hf⟩ := SendsSection.exists_hom (y := y) (y' := z) g τ
    (fun {W W'} f p => by
      let f₁ : Over.mk (H.map W.hom ≫ r.base.hom) ⟶ Over.mk (H.map W'.hom ≫ r.base.hom) :=
        Over.homMk (H.map f.left) ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ r.base.hom) ((H.map_comp _ _).symm.trans (congrArg H.map (Over.w f)))))
      let f₂ : Over.mk (H.map ((Over.map g).obj W).hom ≫ s.base.hom) ⟶
          Over.mk (H.map ((Over.map g).obj W').hom ≫ s.base.hom) :=
        Over.homMk (H.map f.left) ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ s.base.hom) ((H.map_comp _ _).symm.trans
            (congrArg H.map (Over.w ((Over.map g).map f))))))
      refine (s.equiv _).injective ?_
      refine (hτ W _).unique_iso ?_
      rw [s.natural ((Over.map g).map f) f₂ rfl, r.natural f f₁ rfl]
      refine SendsSection.of_restrict.2 ?_
      have h := (hτ W' p).restrict f₁
      have he : (Over.map n.base).map f₁ ≫ (k W').hom = (k W).hom ≫ f₂ :=
        Over.OverMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      exact he ▸ h)
    (fun W a p => by
      refine (s.equiv _).injective ((hτ W _).unique_iso ?_)
      rw [r.smul, s.smul]
      have h := (hτ W p).smul_restrict (c₀ W.left a)
      have ha : A'.obj.map (k W).hom.left.op (c₀ W.left a) = c₀ W.left a := by
        have : (k W).hom.left.op = 𝟙 (op (H.obj W.left)) := rfl
        rw [this]
        exact ConcreteCategory.congr_hom (A'.obj.map_id _) _
      rw [ha] at h
      exact h)
    (fun W p => by
      refine (c₁ W.left).injective ?_
      refine (s.toB ((Over.map g).obj W) (τ W p)).symm.trans (Eq.trans ?_ (r.toB W p))
      refine Eq.trans ?_ (hτ W p).toB.symm
      have : (k W).hom.left.op = 𝟙 (op (H.obj W.left)) := rfl
      rw [this]
      exact (ConcreteCategory.congr_hom (B'.obj.map_id _) _).symm)
  refine ⟨⟨g, f⟩, commutes_of_id hg fun {W} p => ⟨τ W p, (k W).hom, hf W p, hk W, hτ W p⟩, ?_⟩
  rintro ⟨g', f'⟩ hm
  have hb : g' = g := by
    refine H.map_injective ((cancel_mono s.base.hom).1 (hm.base.trans hg.symm))
  subst hb
  refine SendsSection.hom_ext rfl fun {W} p q u hu hq => ?_
  have hu' : u = 𝟙 _ := Over.OverMorphism.ext hu
  subst hu'
  have h₁ := hm.sends p (𝟙 _) q hq (k W).hom (H.map_id _).symm
  have h₂ := (s.equiv _).injective ((hτ W p).unique_iso h₁)
  exact h₂ ▸ hf W p

/-- Each map between objects of `[B/A]` corresponds to exactly one map between the objects of
`[B'/A']` compared with them. -/
theorem QuotientComparison.existsUnique_right [H.IsEquivalence]
    (hc₀ : ∀ {S T : C} (f : S ⟶ T) (a : A.obj.obj (op T)),
      c₀ S (A.obj.map f.op a) = A'.obj.map (H.map f).op (c₀ T a))
    (r : QuotientComparison H c₀ c₁ y y') (s : QuotientComparison H c₀ c₁ z z') (m : y ⟶ z) :
    ∃! n : y' ⟶ z', r.Commutes s m n := by
  let P := (show sliceQuotientObjects J A B d y.base from y.fiber)
  let Q := (show sliceQuotientObjects J A B d z.base from z.fiber)
  let P' := (show sliceQuotientObjects J' A' B' d' y'.base from y'.fiber)
  let Q' := (show sliceQuotientObjects J' A' B' d' z'.base from z'.fiber)
  let g : y'.base ⟶ z'.base := r.base.inv ≫ H.map m.base ≫ s.base.hom
  have hg : H.map m.base ≫ s.base.hom = r.base.hom ≫ g := (Iso.hom_inv_id_assoc _ _).symm
  let G : Over y.base ⥤ Over y'.base := Over.post H ⋙ Over.map r.base.hom
  have hG : G.IsEquivalence := inferInstance
  have hw (W : Over y.base) : (H.map W.hom ≫ r.base.hom) ≫ g =
      H.map (W.hom ≫ m.base) ≫ s.base.hom := by
    rw [Category.assoc, ← hg, H.map_comp, Category.assoc]
  let k (W : Over y.base) : (Over.map g).obj (G.obj W) ≅
      Over.mk (H.map ((Over.map m.base).obj W).hom ≫ s.base.hom) :=
    Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (hw W).symm)
  -- the map on the sections along `H`
  choose σ hσ using fun (W : Over y.base) (p : P.torsor.sheaf.obj.obj (op W)) =>
    SendsSection.exists m p
  let τ₀ (W : Over y.base) (x : P'.torsor.sheaf.obj.obj (op (G.obj W))) :
      Q'.torsor.sheaf.obj.obj (op ((Over.map g).obj (G.obj W))) :=
    Q'.torsor.sheaf.obj.map (k W).hom.op (s.equiv _ (σ W ((r.equiv W).symm x)))
  have hτ₀ {W W' : Over y.base} (f : W ⟶ W') (x : P'.torsor.sheaf.obj.obj (op (G.obj W'))) :
      τ₀ W (P'.torsor.sheaf.obj.map (G.map f).op x) =
        Q'.torsor.sheaf.obj.map ((Over.map g).map (G.map f)).op (τ₀ W' x) := by
    obtain ⟨p, rfl⟩ := (r.equiv W').surjective x
    let f₂ : Over.mk (H.map ((Over.map m.base).obj W).hom ≫ s.base.hom) ⟶
        Over.mk (H.map ((Over.map m.base).obj W').hom ≫ s.base.hom) :=
      Over.homMk (H.map f.left) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ s.base.hom) ((H.map_comp _ _).symm.trans
          (congrArg H.map (Over.w ((Over.map m.base).map f))))))
    have h₁ : P'.torsor.sheaf.obj.map (G.map f).op (r.equiv W' p) =
        r.equiv W (P.torsor.sheaf.obj.map f.op p) := (r.natural f (G.map f) rfl p).symm
    have h₂ : σ W (P.torsor.sheaf.obj.map f.op p) =
        Q.torsor.sheaf.obj.map ((Over.map m.base).map f).op (σ W' p) := by
      refine (hσ W _).unique_id (SendsSection.of_restrict.2 ?_)
      have h := (hσ W' p).restrict f
      have he : (Over.map m.base).map f ≫ 𝟙 _ = 𝟙 _ ≫ (Over.map m.base).map f :=
        (Category.comp_id _).trans (Category.id_comp _).symm
      exact he ▸ h
    change Q'.torsor.sheaf.obj.map _ (s.equiv _ (σ W ((r.equiv W).symm _))) =
      Q'.torsor.sheaf.obj.map _ (Q'.torsor.sheaf.obj.map _
        (s.equiv _ (σ W' ((r.equiv W').symm (r.equiv W' p)))))
    rw [h₁, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h₂,
      s.natural ((Over.map m.base).map f) f₂ rfl]
    refine (ConcreteCategory.congr_hom (Q'.torsor.sheaf.obj.map_comp _ _) _).symm.trans
      (Eq.trans ?_ (ConcreteCategory.congr_hom (Q'.torsor.sheaf.obj.map_comp _ _) _))
    refine congrArg (fun t => Q'.torsor.sheaf.obj.map t _) (Quiver.Hom.unop_inj ?_)
    exact Over.OverMorphism.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
  -- extended to all sections
  let i (T : Over y'.base) : G.obj (G.objPreimage T) ≅ T := G.objObjPreimageIso T
  let τ (T : Over y'.base) (x : P'.torsor.sheaf.obj.obj (op T)) :
      Q'.torsor.sheaf.obj.obj (op ((Over.map g).obj T)) :=
    Q'.torsor.sheaf.obj.map ((Over.map g).map (i T).inv).op
      (τ₀ _ (P'.torsor.sheaf.obj.map (i T).hom.op x))
  have hτ {W : Over y.base} {T : Over y'.base} (e : G.obj W ⟶ T)
      (x : P'.torsor.sheaf.obj.obj (op T)) :
      τ₀ W (P'.torsor.sheaf.obj.map e.op x) =
        Q'.torsor.sheaf.obj.map ((Over.map g).map e).op (τ T x) := by
    let e' : W ⟶ G.objPreimage T := G.preimage (e ≫ (i T).inv)
    have he : e = G.map e' ≫ (i T).hom := by
      rw [G.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h₁ : P'.torsor.sheaf.obj.map e.op x = P'.torsor.sheaf.obj.map (G.map e').op
        (P'.torsor.sheaf.obj.map (i T).hom.op x) :=
      (congrArg (fun t : G.obj W ⟶ T => P'.torsor.sheaf.obj.map t.op x) he).trans
        (ConcreteCategory.congr_hom (P'.torsor.sheaf.obj.map_comp (i T).hom.op (G.map e').op) x)
    rw [h₁, hτ₀]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (Q'.torsor.sheaf.obj.map_comp _ _) _)
    refine congrArg (fun t => Q'.torsor.sheaf.obj.map t _) (Quiver.Hom.unop_inj ?_)
    refine Eq.trans ?_ ((Over.map g).map_comp _ _)
    exact congrArg (Over.map g).map (G.map_preimage _)
  -- every object is the image of an object of the first slice, up to isomorphism
  have hdense {T : Over y'.base} {a b : Q'.torsor.sheaf.obj.obj (op ((Over.map g).obj T))}
      (h : Q'.torsor.sheaf.obj.map ((Over.map g).map (i T).hom).op a =
        Q'.torsor.sheaf.obj.map ((Over.map g).map (i T).hom).op b) : a = b := by
    have hid (t : Q'.torsor.sheaf.obj.obj (op ((Over.map g).obj T))) :
        Q'.torsor.sheaf.obj.map ((Over.map g).map (i T).inv).op
          (Q'.torsor.sheaf.obj.map ((Over.map g).map (i T).hom).op t) = t := by
      refine (ConcreteCategory.congr_hom (Q'.torsor.sheaf.obj.map_comp _ _) t).symm.trans ?_
      rw [← op_comp, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, op_id]
      exact ConcreteCategory.congr_hom (Q'.torsor.sheaf.obj.map_id _) t
    exact (hid a).symm.trans ((congrArg _ h).trans (hid b))
  have hsmul₀ (W : Over y.base) (a : A.obj.obj (op W.left))
      (x : P'.torsor.sheaf.obj.obj (op (G.obj W))) :
      τ₀ W (abelianSheafToGrpSheafObjEquiv (A'.over y'.base) (op (G.obj W))
        (Multiplicative.ofAdd (c₀ W.left a)) • x) =
      abelianSheafToGrpSheafObjEquiv (A'.over z'.base) (op ((Over.map g).obj (G.obj W)))
        (Multiplicative.ofAdd (c₀ W.left a)) • τ₀ W x := by
    obtain ⟨p, rfl⟩ := (r.equiv W).surjective x
    have h₁ := r.smul W a p
    have h₂ : σ W (abelianSheafToGrpSheafObjEquiv (A.over y.base) (op W)
        (Multiplicative.ofAdd a) • p) = abelianSheafToGrpSheafObjEquiv (A.over z.base)
          (op ((Over.map m.base).obj W)) (Multiplicative.ofAdd a) • σ W p :=
      (hσ W _).unique_id ((hσ W p).smul a)
    change Q'.torsor.sheaf.obj.map _ (s.equiv _ (σ W ((r.equiv W).symm _))) =
      _ • Q'.torsor.sheaf.obj.map _ (s.equiv _ (σ W ((r.equiv W).symm (r.equiv W p))))
    have h₃ : (r.equiv W).symm (abelianSheafToGrpSheafObjEquiv (A'.over y'.base) (op (G.obj W))
        (Multiplicative.ofAdd (c₀ W.left a)) •
          (show P'.torsor.sheaf.obj.obj (op (G.obj W)) from r.equiv W p)) =
          abelianSheafToGrpSheafObjEquiv (A.over y.base) (op W) (Multiplicative.ofAdd a) • p :=
      (congrArg (r.equiv W).symm h₁.symm).trans ((r.equiv W).symm_apply_apply _)
    rw [h₃, Equiv.symm_apply_apply, h₂, s.smul]
    refine (Q'.torsor.map_smul (k W).hom.op _ _).trans (congrArg (· • _) ?_)
    refine (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (A'.over z'.base)
      (k W).hom.op _).trans ?_
    refine congrArg (fun t => abelianSheafToGrpSheafObjEquiv (A'.over z'.base)
      (op ((Over.map g).obj (G.obj W))) (Multiplicative.ofAdd t)) ?_
    exact ConcreteCategory.congr_hom (A'.obj.map_id (op (H.obj W.left))) (c₀ W.left a)
  have htoB₀ (W : Over y.base) (x : P'.torsor.sheaf.obj.obj (op (G.obj W))) :
      Q'.toB ((Over.map g).obj (G.obj W)) (τ₀ W x) = P'.toB (G.obj W) x := by
    obtain ⟨p, rfl⟩ := (r.equiv W).surjective x
    change Q'.toB _ (Q'.torsor.sheaf.obj.map _
      (s.equiv _ (σ W ((r.equiv W).symm (r.equiv W p))))) = _
    rw [Equiv.symm_apply_apply]
    refine (Q'.toB_natural (k W).hom _).symm.trans ?_
    refine (ConcreteCategory.congr_hom (B'.obj.map_id (op (H.obj W.left))) _).trans ?_
    refine (s.toB _ _).trans (Eq.trans (congrArg (c₁ W.left) ?_) (r.toB W p).symm)
    refine Eq.trans ?_ (hσ W p).toB.symm
    exact (ConcreteCategory.congr_hom (B.obj.map_id (op W.left)) _).symm
  obtain ⟨f, hf⟩ := SendsSection.exists_hom (y := y') (y' := z') g τ
    (fun {T T'} e x => by
      refine hdense ?_
      refine (hτ (i T).hom _).symm.trans ?_
      have h₁ : P'.torsor.sheaf.obj.map (i T).hom.op (P'.torsor.sheaf.obj.map e.op x) =
          P'.torsor.sheaf.obj.map ((i T).hom ≫ e).op x :=
        (ConcreteCategory.congr_hom (P'.torsor.sheaf.obj.map_comp _ _) x).symm
      rw [h₁, hτ]
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (Q'.torsor.sheaf.obj.map_comp _ _) _)
      exact congrArg (fun t => Q'.torsor.sheaf.obj.map (Quiver.Hom.op t) (τ T' x))
        ((Over.map g).map_comp _ _))
    (fun T a x => by
      refine hdense ?_
      refine (hτ (i T).hom _).symm.trans ?_
      obtain ⟨a', ha'⟩ := (c₀ (G.objPreimage T).left).surjective
        (A'.obj.map (i T).hom.left.op a)
      have h₁ : P'.torsor.sheaf.obj.map (i T).hom.op
          (abelianSheafToGrpSheafObjEquiv (A'.over y'.base) (op T) (Multiplicative.ofAdd a) • x) =
          abelianSheafToGrpSheafObjEquiv (A'.over y'.base) (op (G.obj (G.objPreimage T)))
            (Multiplicative.ofAdd (c₀ _ a')) • P'.torsor.sheaf.obj.map (i T).hom.op x :=
        (P'.torsor.map_smul _ _ _).trans (congrArg (· • _)
          ((abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (A'.over y'.base)
            (i T).hom.op _).trans (congrArg (fun t => abelianSheafToGrpSheafObjEquiv
              (A'.over y'.base) (op (G.obj (G.objPreimage T))) (Multiplicative.ofAdd t))
                ha'.symm)))
      rw [h₁, hsmul₀, hτ]
      refine Eq.trans ?_ (Q'.torsor.map_smul _ _ _).symm
      refine congrArg (· • _) ?_
      refine Eq.trans ?_ (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv
        (A'.over z'.base) ((Over.map g).map (i T).hom).op _).symm
      exact congrArg (fun t => abelianSheafToGrpSheafObjEquiv (A'.over z'.base)
        (op ((Over.map g).obj (G.obj (G.objPreimage T)))) (Multiplicative.ofAdd t)) ha')
    (fun T x => by
      refine (Q'.toB_natural ((Over.map g).map (i T).inv) _).symm.trans ?_
      rw [htoB₀]
      refine (congrArg (B'.obj.map _) (P'.toB_natural (i T).hom x).symm).trans ?_
      refine (ConcreteCategory.congr_hom (B'.obj.map_comp _ _) _).symm.trans ?_
      have h₁ : (i T).inv.left ≫ (i T).hom.left = 𝟙 T.left :=
        congrArg CommaMorphism.left (i T).inv_hom_id
      refine (congrArg (fun t : T.left ⟶ T.left => B'.obj.map t.op (P'.toB T x)) h₁).trans ?_
      exact ConcreteCategory.congr_hom (B'.obj.map_id (op T.left)) _)
  have hτid (W : Over y.base) (x : P'.torsor.sheaf.obj.obj (op (G.obj W))) :
      τ (G.obj W) x = τ₀ W x := by
    have h := hτ (𝟙 (G.obj W)) x
    rw [CategoryTheory.Functor.map_id, op_id, op_id] at h
    have h₁ : P'.torsor.sheaf.obj.map (𝟙 (op (G.obj W))) x = x :=
      ConcreteCategory.congr_hom (P'.torsor.sheaf.obj.map_id _) x
    have h₂ : Q'.torsor.sheaf.obj.map (𝟙 (op ((Over.map g).obj (G.obj W)))) (τ (G.obj W) x) =
        τ (G.obj W) x := ConcreteCategory.congr_hom (Q'.torsor.sheaf.obj.map_id _) _
    rw [h₁, h₂] at h
    exact h.symm
  have hcomm : r.Commutes s m ⟨g, f⟩ := by
    refine commutes_of_id hg fun {W} p => ⟨σ W p, (k W).hom, hσ W p, rfl, ?_⟩
    have h := hf (G.obj W) (r.equiv W p)
    rw [hτid] at h
    have h₁ : τ₀ W (r.equiv W p) = Q'.torsor.sheaf.obj.map (k W).hom.op (s.equiv _ (σ W p)) := by
      change Q'.torsor.sheaf.obj.map _ (s.equiv _ (σ W ((r.equiv W).symm (r.equiv W p)))) = _
      rw [Equiv.symm_apply_apply]
    rw [h₁] at h
    exact (Category.id_comp (k W).hom) ▸ SendsSection.of_restrict.1 h
  refine ⟨⟨g, f⟩, hcomm, ?_⟩
  rintro ⟨g', f'⟩ hn
  have hb : g' = g := (cancel_epi r.base.hom).1 (hn.base.symm.trans hg)
  subst hb
  refine SendsSection.hom_ext rfl fun {T} x q u hu hq => ?_
  have hu' : u = 𝟙 _ := Over.OverMorphism.ext hu
  subst hu'
  obtain ⟨q', hq'⟩ := SendsSection.exists (⟨g, f⟩ : y' ⟶ z') x
  have hqq : q = q' := by
    refine hdense ?_
    let W := G.objPreimage T
    obtain ⟨p, hp⟩ := (r.equiv W).surjective (P'.torsor.sheaf.obj.map (i T).hom.op x)
    have h₁ := hq.restrict (i T).hom
    have h₂ := hq'.restrict (i T).hom
    rw [← hp] at h₁ h₂
    have h₃ := hn.sends p (𝟙 _) (σ W p) (hσ W p) (k W).hom (H.map_id _).symm
    have h₄ := hcomm.sends p (𝟙 _) (σ W p) (hσ W p) (k W).hom (H.map_id _).symm
    rw [Category.comp_id] at h₁ h₂
    exact (h₁.unique h₃).trans (h₂.unique h₄).symm
  exact hqq ▸ hq'

end HodgeAtoms.Stack
