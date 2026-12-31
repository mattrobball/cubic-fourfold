module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.schemePresheafTwoFibrePresheaf
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits MorphismProperty Bicategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Over an algebraic stack, the fibre-product presheaf of a scheme point and an algebraic-space
point is an algebraic space (Stacks Project, Tags 045G and 0302). -/
@[blueprint "def.stack_layer.smooth_atlas.iso_pair_space.scheme_alg_triple"]
theorem schemeAlgTwoFibreSpace_isAlgebraicSpace {F : StackInGroupoids.{u}}
    (hF : IsAlgebraicStack F) (U : Scheme.{u})
    (q : Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U) ⟶ F.toSchPseudofunctor)
    (W : SchemePresheaf.{u}) (hW : IsAlgebraicSpace W)
    (u : Pseudofunctor.ofPresheaf.{u + 1} W ⟶ F.toSchPseudofunctor) :
    IsAlgebraicSpace (schemePresheafTwoFibrePresheaf (yoneda.obj U) W q u) := by
  classical
  let P : SchemePresheaf.{u} :=
    schemePresheafTwoFibrePresheaf (yoneda.obj U) W q u
  have hsub : ∀ {A : Type u} {x y : ULift.{u + 1} (Discrete A)} (a b : x ⟶ y), a = b :=
    fun a b => @Subsingleton.elim _ (inferInstanceAs (Subsingleton (_ ⟶ _))) a b
  have eq_of_hom : ∀ {b : Scheme.{u}ᵒᵖ} {S : SchPseudofunctor.{u}}
      {F₁ F₂ : SchemePresheaf.{u}}
      {q₁ : (Pseudofunctor.ofPresheaf.{u + 1} F₁).StrongTrans S}
      {q₂ : (Pseudofunctor.ofPresheaf.{u + 1} F₂).StrongTrans S}
      {c d : CategoricalPullback (q₁.app ⟨b⟩).toFunctor (q₂.app ⟨b⟩).toFunctor},
      (c ⟶ d) → c = d := by
    intro b S F₁ F₂ q₁ q₂ c d k
    rcases c with ⟨⟨⟨c₁⟩⟩, ⟨⟨c₂⟩⟩, e⟩
    rcases d with ⟨⟨⟨d₁⟩⟩, ⟨⟨d₂⟩⟩, e'⟩
    rcases k with ⟨k₁, k₂, w⟩
    obtain rfl : c₁ = d₁ := Discrete.eq_of_hom (X := ⟨c₁⟩) (Y := ⟨d₁⟩) k₁
    obtain rfl : c₂ = d₂ := Discrete.eq_of_hom (X := ⟨c₂⟩) (Y := ⟨d₂⟩) k₂
    have e₁ : (q₁.app ⟨b⟩).toFunctor.map
        (show ULift.up (Discrete.mk c₁) ⟶ ULift.up (Discrete.mk c₁) from k₁) = 𝟙 _ :=
      (congrArg _ (hsub _ _)).trans (CategoryTheory.Functor.map_id _ _)
    have e₂ : (q₂.app ⟨b⟩).toFunctor.map
        (show ULift.up (Discrete.mk c₂) ⟶ ULift.up (Discrete.mk c₂) from k₂) = 𝟙 _ :=
      (congrArg _ (hsub _ _)).trans (CategoryTheory.Functor.map_id _ _)
    have w' : e.hom = e'.hom := by
      erw [e₁, e₂, Category.id_comp, Category.comp_id] at w
      exact w.symm
    congr 1
    exact Iso.ext w'
  let πW : P ⟶ W :=
    { app _ := TypeCat.ofHom fun p => p.snd.as
      naturality _ _ _ := rfl }
  have hSpaceRep : ∀ {V : Scheme.{u}}
      {gV : (schemeStack V).toSchPseudofunctor.StrongTrans F.toSchPseudofunctor},
      SpaceRep q gV →
      IsAlgebraicSpace (schemePresheafTwoFibrePresheaf (yoneda.obj U) (yoneda.obj V) q gV) := by
    intro V gV R
    let G := schemePresheafTwoFibrePresheaf (yoneda.obj U) (yoneda.obj V) q gV
    let toG : ∀ b : Scheme.{u}ᵒᵖ, R.space.obj b → G.obj b := fun b x =>
      let c := (R.equiv b).obj (ULift.up (Discrete.mk x))
      ⟨c.fst.down, c.snd.down, c.iso⟩
    have hbij : ∀ b : Scheme.{u}ᵒᵖ, Function.Bijective (toG b) := by
      intro b
      have := R.isEquivalence b
      refine ⟨fun x₁ x₂ h => ?_, fun p => ?_⟩
      · have hobj : (R.equiv b).obj (ULift.up (Discrete.mk x₁)) =
            (R.equiv b).obj (ULift.up (Discrete.mk x₂)) := by
          cases h1 : (R.equiv b).obj (ULift.up (Discrete.mk x₁)) with
          | mk f₁ s₁ e₁ =>
          cases h2 : (R.equiv b).obj (ULift.up (Discrete.mk x₂)) with
          | mk f₂ s₂ e₂ =>
          dsimp only [toG] at h
          rw [h1, h2] at h
          cases f₁; cases f₂; cases s₁; cases s₂
          cases h
          rfl
        have k : (ULift.up (Discrete.mk x₁) : (Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) ⟶
            ULift.up (Discrete.mk x₂) := (R.equiv b).preimage (eqToHom hobj)
        exact Discrete.eq_of_hom k
      · let c : CategoricalPullback (q.app ⟨b⟩).toFunctor (gV.app ⟨b⟩).toFunctor :=
          ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩
        let y := (R.equiv b).objPreimage c
        have heq : (R.equiv b).obj y = c :=
          eq_of_hom ((R.equiv b).objObjPreimageIso c).hom
        refine ⟨y.down.as, ?_⟩
        change (fun d : CategoricalPullback (q.app ⟨b⟩).toFunctor (gV.app ⟨b⟩).toFunctor =>
          (⟨d.fst.down, d.snd.down, d.iso⟩ : G.obj b)) ((R.equiv b).obj (ULift.up (Discrete.mk y.down.as))) = p
        have hy : (ULift.up (Discrete.mk y.down.as) :
            (Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) = y := by
          rcases y with ⟨⟨y⟩⟩; rfl
        rw [hy, heq]
        cases p; rfl
    let e : R.space ≅ G := NatIso.ofComponents
      (fun b => (Equiv.ofBijective (toG b) (hbij b)).toIso)
      (fun {b b'} u' => by
        ext x
        have hnat := (R.naturality u').hom.app (ULift.up (Discrete.mk x))
        have heq := eq_of_hom hnat
        exact congrArg (fun d : CategoricalPullback (q.app ⟨b'⟩).toFunctor (gV.app ⟨b'⟩).toFunctor =>
          (⟨d.fst.down, d.snd.down, d.iso⟩ : G.obj b')) heq)
    exact R.isAlgebraicSpace.of_iso e
  have hexists : ∀ (V : Scheme.{u}) (a : yoneda.obj V ⟶ W),
      ∃ (G : SchemePresheaf.{u}) (_ : IsAlgebraicSpace G)
        (πV : G ⟶ yoneda.obj V) (α : G ⟶ P), IsPullback πV α a πW := by
    intro V a
    let uV : (schemeStack V).toSchPseudofunctor ⟶ F.toSchPseudofunctor :=
      (Pseudofunctor.ofPresheafMap.{u + 1} a :
        (schemeStack V).toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf.{u + 1} W) ≫ u
    let G := schemePresheafTwoFibrePresheaf (yoneda.obj U) (yoneda.obj V) q uV
    obtain ⟨R, -⟩ := (hF.diagonal U q).2.2 V uV
    have hG : IsAlgebraicSpace G := hSpaceRep R
    let πV : G ⟶ yoneda.obj V :=
      { app _ := TypeCat.ofHom fun p => p.snd.as
        naturality _ _ _ := rfl }
    let α : G ⟶ P :=
      { app b := TypeCat.ofHom fun p => ⟨p.fst, Discrete.mk (a.app b p.snd.as), p.iso⟩
        naturality {b b'} w := by
          ext p
          let c₁ : CategoricalPullback (q.app ⟨b'⟩).toFunctor (u.app ⟨b'⟩).toFunctor :=
            ⟨ULift.up (Discrete.mk ((yoneda.obj U).map w p.fst.as)),
             ULift.up (Discrete.mk (a.app b' ((yoneda.obj V).map w p.snd.as))),
             (G.map w p).iso⟩
          let c₂ : CategoricalPullback (q.app ⟨b'⟩).toFunctor (u.app ⟨b'⟩).toFunctor :=
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q u w).obj
              ⟨ULift.up p.fst, ULift.up (Discrete.mk (a.app b p.snd.as)), p.iso⟩
          have hnat : a.app b' ((yoneda.obj V).map w p.snd.as) =
              W.map w (a.app b p.snd.as) :=
            a.naturality_apply w p.snd.as
          let k₂ : c₁.snd ⟶ c₂.snd := Pseudofunctor.ofPresheaf.homMk (X := b') hnat
          have hinv : (uV.naturality w.toLoc).inv.toNatTrans.app (ULift.up p.snd) =
              (u.naturality w.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk (a.app b p.snd.as))) ≫
              (u.app ⟨b'⟩).toFunctor.map
                (((Pseudofunctor.ofPresheafMap.{u + 1} a :
                  (schemeStack V).toSchPseudofunctor ⟶
                    Pseudofunctor.ofPresheaf.{u + 1} W).naturality
                  w.toLoc).inv.toNatTrans.app (ULift.up p.snd)) := by
            let A : (schemeStack V).toSchPseudofunctor ⟶
                Pseudofunctor.ofPresheaf.{u + 1} W :=
              Pseudofunctor.ofPresheafMap.{u + 1} a
            let T : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩ ⟶
                (schemeStack V).toSchPseudofunctor.obj ⟨b'⟩ :=
              (schemeStack V).toSchPseudofunctor.map w.toLoc
            let U' : (Pseudofunctor.ofPresheaf.{u + 1} W).obj ⟨b⟩ ⟶
                (Pseudofunctor.ofPresheaf.{u + 1} W).obj ⟨b'⟩ :=
              (Pseudofunctor.ofPresheaf.{u + 1} W).map w.toLoc
            let V' : F.toSchPseudofunctor.obj ⟨b⟩ ⟶ F.toSchPseudofunctor.obj ⟨b'⟩ :=
              F.toSchPseudofunctor.map w.toLoc
            let ηa : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩ ⟶
                (Pseudofunctor.ofPresheaf.{u + 1} W).obj ⟨b⟩ := A.app ⟨b⟩
            let ηb : (schemeStack V).toSchPseudofunctor.obj ⟨b'⟩ ⟶
                (Pseudofunctor.ofPresheaf.{u + 1} W).obj ⟨b'⟩ := A.app ⟨b'⟩
            let θa : (Pseudofunctor.ofPresheaf.{u + 1} W).obj ⟨b⟩ ⟶
                F.toSchPseudofunctor.obj ⟨b⟩ := u.app ⟨b⟩
            let θb : (Pseudofunctor.ofPresheaf.{u + 1} W).obj ⟨b'⟩ ⟶
                F.toSchPseudofunctor.obj ⟨b'⟩ := u.app ⟨b'⟩
            let m : ηa ≫ U' ⟶ T ≫ ηb := (A.naturality w.toLoc).inv
            let n : θa ≫ V' ⟶ U' ≫ θb := (u.naturality w.toLoc).inv
            have h : ((α_ ηa θa V').hom ≫ ηa ◁ n ≫ (α_ ηa U' θb).inv ≫
                  m ▷ θb ≫ (α_ T ηb θb).hom).toNatTrans.app (ULift.up p.snd) =
                n.toNatTrans.app (ηa.toFunctor.obj (ULift.up p.snd)) ≫
                  θb.toFunctor.map (m.toNatTrans.app (ULift.up p.snd)) := by
              aesop_cat
            exact (congrArg (fun k => k.toNatTrans.app (ULift.up p.snd))
              (Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_inv A u w.toLoc)).trans h
          have hcomm : (q.app ⟨b'⟩).toFunctor.map (𝟙 _) ≫ c₂.iso.hom =
              c₁.iso.hom ≫ (u.app ⟨b'⟩).toFunctor.map k₂ := by
            rw [(q.app ⟨b'⟩).toFunctor.map_id, Category.id_comp]
            change (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} q u w
                ⟨ULift.up p.fst, ULift.up (Discrete.mk (a.app b p.snd.as)), p.iso⟩).hom =
              (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} q uV w
                ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩).hom ≫
                (u.app ⟨b'⟩).toFunctor.map k₂
            rw [TauCeti.Stack.twoFiberProduct.mapIso_hom,
              TauCeti.Stack.twoFiberProduct.mapIso_hom, hinv]
            have hk : k₂ = (((Pseudofunctor.ofPresheafMap.{u + 1} a :
                (schemeStack V).toSchPseudofunctor ⟶
                  Pseudofunctor.ofPresheaf.{u + 1} W).naturality
                w.toLoc).hom.toNatTrans.app (ULift.up p.snd)) := hsub _ _
            rw [hk]
            have hcancel : (((Pseudofunctor.ofPresheafMap.{u + 1} a :
                (schemeStack V).toSchPseudofunctor ⟶
                  Pseudofunctor.ofPresheaf.{u + 1} W).naturality
                w.toLoc).inv.toNatTrans.app (ULift.up p.snd)) ≫
                (((Pseudofunctor.ofPresheafMap.{u + 1} a :
                (schemeStack V).toSchPseudofunctor ⟶
                  Pseudofunctor.ofPresheaf.{u + 1} W).naturality
                w.toLoc).hom.toNatTrans.app (ULift.up p.snd)) = 𝟙 _ :=
              congrArg (fun k => k.toNatTrans.app (ULift.up p.snd))
                (((Pseudofunctor.ofPresheafMap.{u + 1} a :
                  (schemeStack V).toSchPseudofunctor ⟶
                    Pseudofunctor.ofPresheaf.{u + 1} W).naturality w.toLoc).inv_hom_id)
            repeat erw [Category.assoc]
            erw [← CategoryTheory.Functor.map_comp, hcancel,
              CategoryTheory.Functor.map_id, Category.comp_id]
            rfl
          have heq : c₁ = c₂ := eq_of_hom ⟨𝟙 _, k₂, hcomm⟩
          exact congrArg (fun d : CategoricalPullback (q.app ⟨b'⟩).toFunctor
              (u.app ⟨b'⟩).toFunctor =>
            (⟨d.fst.down, d.snd.down, d.iso⟩ : P.obj b')) heq }
    have hw : πV ≫ a = α ≫ πW := by
      ext b p; rfl
    have hjoint : ∀ {b : Scheme.{u}ᵒᵖ} {x y : G.obj b},
        πV.app b x = πV.app b y → α.app b x = α.app b y → x = y := by
      intro b ⟨⟨xf⟩, xs, xe⟩ ⟨⟨yf⟩, ys, ye⟩ h₁ h₂
      obtain rfl : xs = ys := Discrete.ext h₁
      dsimp only [α] at h₂
      cases h₂
      rfl
    let liftObj : ∀ (s : PullbackCone a πW) (b : Scheme.{u}ᵒᵖ), s.pt.obj b → G.obj b :=
      fun s b z =>
        let v := s.fst.app b z
        let p := s.snd.app b z
        have hv : a.app b v = p.snd.as :=
          congrArg (fun φ : s.pt ⟶ W => φ.app b z) s.condition
        ⟨p.fst, Discrete.mk v,
          p.iso ≪≫ (u.app ⟨b⟩).toFunctor.mapIso
            (Pseudofunctor.ofPresheaf.isoMk (P := W) (X := b)
              (M := ULift.up (Discrete.mk (a.app b v))) (N := ULift.up p.snd) hv).symm⟩
    have hπ : ∀ (s : PullbackCone a πW) (b : Scheme.{u}ᵒᵖ) (z : s.pt.obj b),
        πV.app b (liftObj s b z) = s.fst.app b z := fun _ _ _ => rfl
    have hα : ∀ (s : PullbackCone a πW) (b : Scheme.{u}ᵒᵖ) (z : s.pt.obj b),
        α.app b (liftObj s b z) = s.snd.app b z := by
      intro s b z
      let v := s.fst.app b z
      let p := s.snd.app b z
      have hv : a.app b v = p.snd.as :=
        congrArg (fun φ : s.pt ⟶ W => φ.app b z) s.condition
      let kIso := Pseudofunctor.ofPresheaf.isoMk (P := W) (X := b)
        (M := ULift.up (Discrete.mk (a.app b v))) (N := ULift.up p.snd) hv
      let c₁ : CategoricalPullback (q.app ⟨b⟩).toFunctor (u.app ⟨b⟩).toFunctor :=
        ⟨ULift.up p.fst, ULift.up (Discrete.mk (a.app b v)),
          p.iso ≪≫ (u.app ⟨b⟩).toFunctor.mapIso kIso.symm⟩
      let c₂ : CategoricalPullback (q.app ⟨b⟩).toFunctor (u.app ⟨b⟩).toFunctor :=
        ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩
      have heq : c₁ = c₂ := eq_of_hom
        ⟨𝟙 _, kIso.hom, by
          show (q.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ p.iso.hom =
            (p.iso ≪≫ (u.app ⟨b⟩).toFunctor.mapIso kIso.symm).hom ≫
              (u.app ⟨b⟩).toFunctor.map kIso.hom
          calc (q.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ p.iso.hom = p.iso.hom := by
                erw [(q.app ⟨b⟩).toFunctor.map_id, Category.id_comp]
            _ = (p.iso ≪≫ (u.app ⟨b⟩).toFunctor.mapIso kIso.symm).hom ≫
                  (u.app ⟨b⟩).toFunctor.map kIso.hom := by
                erw [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Iso.symm_hom,
                  Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
                  CategoryTheory.Functor.map_id, Category.comp_id]⟩
      exact congrArg (fun d : CategoricalPullback (q.app ⟨b⟩).toFunctor
          (u.app ⟨b⟩).toFunctor =>
        (⟨d.fst.down, d.snd.down, d.iso⟩ : P.obj b)) heq
    refine ⟨G, hG, πV, α, ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw ?_ ?_ ?_ ?_⟩⟩⟩
    · intro s
      exact
        { app b := TypeCat.ofHom (liftObj s b)
          naturality {b b'} w := by
            ext z
            apply hjoint
            · change πV.app b' (liftObj s b' (s.pt.map w z)) =
                πV.app b' (G.map w (liftObj s b z))
              rw [hπ s b' (s.pt.map w z)]
              have h1 := πV.naturality_apply w (liftObj s b z)
              have h2 := s.fst.naturality_apply w z
              rw [hπ s b z] at h1
              exact h2.trans h1.symm
            · change α.app b' (liftObj s b' (s.pt.map w z)) =
                α.app b' (G.map w (liftObj s b z))
              rw [hα s b' (s.pt.map w z)]
              have h1 := α.naturality_apply w (liftObj s b z)
              have h2 := s.snd.naturality_apply w z
              rw [hα s b z] at h1
              exact h2.trans h1.symm }
    · intro s; ext b z; rfl
    · intro s; ext b z; exact hα s b z
    · intro s m hm₁ hm₂
      ext b z
      apply hjoint
      · exact congrArg (fun φ : s.pt ⟶ yoneda.obj V => φ.app b z) hm₁
      · exact (congrArg (fun φ : s.pt ⟶ P => φ.app b z) hm₂).trans (hα s b z).symm
  have hsheaf : Presheaf.IsSheaf Scheme.fppfTopology P := by
    let toP : ∀ {b : Scheme.{u}ᵒᵖ}, P.obj b →
        CategoricalPullback (q.app ⟨b⟩).toFunctor (u.app ⟨b⟩).toFunctor :=
      fun p => ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩
    let ofP : ∀ {b : Scheme.{u}ᵒᵖ},
        CategoricalPullback (q.app ⟨b⟩).toFunctor (u.app ⟨b⟩).toFunctor → P.obj b :=
      fun c => ⟨c.fst.down, c.snd.down, c.iso⟩
    have toP_ofP : ∀ {b : Scheme.{u}ᵒᵖ}
        (c : CategoricalPullback (q.app ⟨b⟩).toFunctor (u.app ⟨b⟩).toFunctor),
        toP (ofP c) = c := fun c => by cases c; rfl
    have hmap : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (p : P.obj b),
        toP (P.map w p) = ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q u).map w.toLoc).toFunctor.obj (toP p) :=
      fun w p => toP_ofP _
    have : (schemeStack U).toSchPseudofunctor.IsStack Scheme.fppfTopology :=
      (schemeStack U).isStack
    have : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).IsStack Scheme.fppfTopology :=
      (Pseudofunctor.isStack_ofPresheaf_iff (yoneda.obj U) Scheme.fppfTopology).2
        ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology (yoneda.obj U)).1
          (Scheme.fppfTopology.yoneda.obj U).property)
    have : F.toSchPseudofunctor.IsStack Scheme.fppfTopology := F.isStack
    have : (Pseudofunctor.ofPresheaf.{u + 1} W).IsStack Scheme.fppfTopology :=
      (Pseudofunctor.isStack_ofPresheaf_iff W Scheme.fppfTopology).2
        ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology W).1 hW.isSheaf)
    have : (TauCeti.Stack.twoFiberProduct.{u + 1, u} q u).IsStack Scheme.fppfTopology :=
      twoFibreProduct_isStack.{u, u + 1} Scheme.fppfTopology q u
    rw [isSheaf_iff_isSheaf_of_type]
    intro T R hR x hx
    have hEq : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q u).toDescentData
        (fun f : R.arrows.category => f.obj.hom)).IsEquivalence :=
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q u).isStackFor' R hR).isEquivalence
    let D : (TauCeti.Stack.twoFiberProduct.{u + 1, u} q u).DescentData
        (fun f : R.arrows.category => f.obj.hom) :=
      { obj i := toP (x i.obj.hom i.property)
        hom Y _ i₁ i₂ f₁ f₂ hf₁ hf₂ := eqToHom (by
          have hc : P.map f₁.op (x i₁.obj.hom i₁.property) =
              P.map f₂.op (x i₂.obj.hom i₂.property) :=
            hx f₁ f₂ i₁.property i₂.property (hf₁.trans hf₂.symm)
          exact (hmap f₁.op _).symm.trans ((congrArg toP hc).trans (hmap f₂.op _)))
        pullHom_hom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
          apply CategoricalPullback.hom_ext <;> exact hsub _ _
        hom_self := fun _ _ _ _ _ => by
          apply CategoricalPullback.hom_ext <;> exact hsub _ _
        hom_comp := fun _ _ _ _ _ _ _ _ _ _ _ => by
          apply CategoricalPullback.hom_ext <;> exact hsub _ _ }
    let c := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q u).toDescentData
      (fun f : R.arrows.category => f.obj.hom)).objPreimage D
    let α := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q u).toDescentData
      (fun f : R.arrows.category => f.obj.hom)).objObjPreimageIso D
    refine ⟨ofP c, ?_, ?_⟩
    · intro V f hf
      have hk := α.hom.hom (R.arrows.categoryMk f hf)
      have heq : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q u).map f.op.toLoc).toFunctor.obj c =
          toP (x f hf) := eq_of_hom hk
      have h1 : toP (P.map f.op (ofP c)) = toP (x f hf) := by
        erw [hmap, toP_ofP]
        exact heq
      exact congrArg ofP h1
    · intro t' ht'
      let φ : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q u).toDescentData
          (fun f : R.arrows.category => f.obj.hom)).obj (toP t') ⟶
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q u).toDescentData
          (fun f : R.arrows.category => f.obj.hom)).obj c :=
        { hom i := eqToHom (by
            have h1 : P.map i.obj.hom.op t' = x i.obj.hom i.property :=
              ht' i.obj.hom i.property
            have h2 : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q u).map i.obj.hom.op.toLoc).toFunctor.obj c =
                toP (x i.obj.hom i.property) := eq_of_hom (α.hom.hom i)
            exact ((hmap i.obj.hom.op t').symm.trans (congrArg toP h1)).trans h2.symm)
          comm := fun _ _ _ _ _ _ _ _ => by
            apply CategoricalPullback.hom_ext <;> exact hsub _ _ }
      have hpre := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} q u).toDescentData
        (fun f : R.arrows.category => f.obj.hom)).preimage φ
      have heq : toP t' = c := eq_of_hom hpre
      exact congrArg ofP heq
  have hdiag : RepresentableDiagonal P := by
    refine representableDiagonal_iff.2 fun T f => ?_
    obtain ⟨G, hG, πV, α, hpb⟩ := hexists T (f ≫ πW)
    let s : yoneda.obj T ⟶ G := hpb.lift (𝟙 (yoneda.obj T)) f (by simp [πW])
    have hf : s ≫ α = f := hpb.lift_snd (𝟙 (yoneda.obj T)) f (by simp [πW])
    have hs : yoneda.relativelyRepresentable s :=
      hG.representableDiagonal.relativelyRepresentable s
    have ha : yoneda.relativelyRepresentable (f ≫ πW) :=
      hW.representableDiagonal.relativelyRepresentable (f ≫ πW)
    have hα : yoneda.relativelyRepresentable α :=
      MorphismProperty.of_isPullback hpb ha
    rw [← hf]
    exact MorphismProperty.comp_mem _ s α hs hα
  have hatlas : ∃ (V : Scheme.{u}) (a : yoneda.obj V ⟶ P), EtaleAtlas a := by
    obtain ⟨V, a, ha⟩ := hW.exists_etaleAtlas
    obtain ⟨G, hG, πV, α, hpb⟩ := hexists V a
    obtain ⟨W', w, hw⟩ := hG.exists_etaleAtlas
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange @Etale.{u}
    have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange @Surjective.{u}
    have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition @Etale.{u}
    have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition @Surjective.{u}
    have hα_et : MorphismProperty.presheaf @Etale.{u} α :=
      MorphismProperty.of_isPullback hpb ha.etale
    have hα_surj : MorphismProperty.presheaf @Surjective.{u} α :=
      MorphismProperty.of_isPullback hpb ha.surjective
    refine ⟨W', w ≫ α, ?_, ?_⟩
    · exact MorphismProperty.comp_mem _ w α hw.etale hα_et
    · exact MorphismProperty.comp_mem _ w α hw.surjective hα_surj
  exact ⟨hsheaf, hdiag, hatlas⟩

end HodgeAtoms.Stack
