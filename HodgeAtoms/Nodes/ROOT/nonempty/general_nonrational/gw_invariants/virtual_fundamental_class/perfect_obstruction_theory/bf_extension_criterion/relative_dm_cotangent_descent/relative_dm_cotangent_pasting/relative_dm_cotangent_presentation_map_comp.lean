module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace RelativeDmCotangentPresentationMap

local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

/-- Compose two compatible presentation maps over composable 2-commutative squares. -/
@[blueprint "relative_dm_cotangent_presentation_map_comp"]
def comp
    {X S X' S' X'' S'' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation f'}
    {C : RelativeDmCotangentPresentation f''}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {g' : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
    {h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
    {e' : StackIso X'' S' (g'.vcomp f') (f''.vcomp h')}
    (P' : RelativeDmCotangentPresentationMap (X := X') (S := S') (X' := X'') (S' := S'')
      B C g' h' e')
    (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A B g h e) :
    let X₀ := X.toSchPseudofunctor
    let X₁ := X'.toSchPseudofunctor
    let X₂ := X''.toSchPseudofunctor
    let S₀ := S.toSchPseudofunctor
    let S₁ := S'.toSchPseudofunctor
    let S₂ := S''.toSchPseudofunctor
    let cell : StackIso X'' S ((g'.vcomp g).vcomp f) (f''.vcomp (h'.vcomp h)) :=
      (Bicategory.associator (a := X₂) (b := X₁) (c := X₀) (d := S₀) g' g f).trans
        ((Bicategory.whiskerLeftIso (a := X₂) (b := X₁) (c := S₀) g' e).trans
          ((Bicategory.associator (a := X₂) (b := X₁) (c := S₁) (d := S₀) g' f' h).symm.trans
            ((Bicategory.whiskerRightIso (a := X₂) (b := S₁) (c := S₀) e' h).trans
              (Bicategory.associator (a := X₂) (b := S₂) (c := S₁) (d := S₀) f'' h' h))))
    RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X'') (S' := S'')
      A C (g'.vcomp g) (h'.vcomp h) cell where
  sourceMap := P'.sourceMap ≫ P.sourceMap
  baseMap := P'.baseMap ≫ P.baseMap
  sourceComm :=
    let k : (schemeStack B.source.U).toSchPseudofunctor ⟶ (schemeStack A.source.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.sourceMap)
    let k' : (schemeStack C.source.U).toSchPseudofunctor ⟶ (schemeStack B.source.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map P'.sourceMap)
    let kComp : (schemeStack C.source.U).toSchPseudofunctor ⟶ (schemeStack A.source.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (P'.sourceMap ≫ P.sourceMap))
    let sc : kComp ≅ k' ≫ k :=
      eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom)
        (yoneda.map_comp P'.sourceMap P.sourceMap)) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map P'.sourceMap) (yoneda.map P.sourceMap)
    let s₁ := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sc A.source.map
    let s₂ := Bicategory.associator (B := SchPseudofunctor.{u}) k' k A.source.map
    let s₃ := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) k' P.sourceComm
    let s₄ := (Bicategory.associator (B := SchPseudofunctor.{u}) k' B.source.map g).symm
    let s₅ := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) P'.sourceComm g
    let s₆ := Bicategory.associator (B := SchPseudofunctor.{u}) C.source.map g' g
    ((((s₁.trans s₂).trans s₃).trans s₄).trans s₅).trans s₆
  baseComm :=
    let l : (schemeStack B.base.U).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.baseMap)
    let l' : (schemeStack C.base.U).toSchPseudofunctor ⟶ (schemeStack B.base.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map P'.baseMap)
    let lComp : (schemeStack C.base.U).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (P'.baseMap ≫ P.baseMap))
    let bc : lComp ≅ l' ≫ l :=
      eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom)
        (yoneda.map_comp P'.baseMap P.baseMap)) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map P'.baseMap) (yoneda.map P.baseMap)
    let b₁ := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) bc A.base.map
    let b₂ := Bicategory.associator (B := SchPseudofunctor.{u}) l' l A.base.map
    let b₃ := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) l' P.baseComm
    let b₄ := (Bicategory.associator (B := SchPseudofunctor.{u}) l' B.base.map h).symm
    let b₅ := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) P'.baseComm h
    let b₆ := Bicategory.associator (B := SchPseudofunctor.{u}) C.base.map h' h
    ((((b₁.trans b₂).trans b₃).trans b₄).trans b₅).trans b₆
  chartsComm := by
    rw [Category.assoc, P.chartsComm, ← Category.assoc, P'.chartsComm, Category.assoc]
  coherent := by
    let k : (schemeStack B.source.U).toSchPseudofunctor ⟶ (schemeStack A.source.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.sourceMap)
    let k' : (schemeStack C.source.U).toSchPseudofunctor ⟶ (schemeStack B.source.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map P'.sourceMap)
    let kComp : (schemeStack C.source.U).toSchPseudofunctor ⟶ (schemeStack A.source.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (P'.sourceMap ≫ P.sourceMap))
    let l : (schemeStack B.base.U).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.baseMap)
    let l' : (schemeStack C.base.U).toSchPseudofunctor ⟶ (schemeStack B.base.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map P'.baseMap)
    let lComp : (schemeStack C.base.U).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (P'.baseMap ≫ P.baseMap))
    let p : (schemeStack A.source.U).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)
    let q : (schemeStack B.source.U).toSchPseudofunctor ⟶ (schemeStack B.base.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map B.chartMap)
    let r : (schemeStack C.source.U).toSchPseudofunctor ⟶ (schemeStack C.base.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map C.chartMap)
    let sc : kComp ≅ k' ≫ k :=
      eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom)
        (yoneda.map_comp P'.sourceMap P.sourceMap)) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map P'.sourceMap) (yoneda.map P.sourceMap)
    let bc : lComp ≅ l' ≫ l :=
      eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom)
        (yoneda.map_comp P'.baseMap P.baseMap)) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map P'.baseMap) (yoneda.map P.baseMap)
    have hd : ∀ (dP : q ≫ l ≅ k ≫ p) (dP' : r ≫ l' ≅ k' ≫ q) (dComp : r ≫ lComp ≅ kComp ≫ p),
        dComp =
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r bc ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) r l' l).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) dP' l ≪≫
            Bicategory.associator (B := SchPseudofunctor.{u}) k' q l ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) k' dP ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) k' k p).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sc.symm p := by
      intro dP dP' dComp
      apply Iso.ext
      ext T x
      let _ := @CategoryTheory.uliftCategory (Discrete ((yoneda.obj A.base.U).obj T.as)) _
      exact Subsingleton.elim
        (α := (_ : ULift.{u + 1} (Discrete ((yoneda.obj A.base.U).obj T.as))) ⟶ _) _ _
    have aux : ∀ {𝓑 : Type (u + 2)} [Bicategory 𝓑]
        {U₀ U₁ U₂ V₀ V₁ V₂ X₀ S₀ X₁ S₁ X₂ S₂ : 𝓑}
        {f : X₀ ⟶ S₀} {f' : X₁ ⟶ S₁} {f'' : X₂ ⟶ S₂}
        {g : X₁ ⟶ X₀} {h : S₁ ⟶ S₀} {g' : X₂ ⟶ X₁} {h' : S₂ ⟶ S₁}
        {k : U₁ ⟶ U₀} {l : V₁ ⟶ V₀} {k' : U₂ ⟶ U₁} {l' : V₂ ⟶ V₁}
        {kComp : U₂ ⟶ U₀} {lComp : V₂ ⟶ V₀}
        {p : U₀ ⟶ V₀} {q : U₁ ⟶ V₁} {r : U₂ ⟶ V₂}
        {src₀ : U₀ ⟶ X₀} {src₁ : U₁ ⟶ X₁} {src₂ : U₂ ⟶ X₂}
        {tgt₀ : V₀ ⟶ S₀} {tgt₁ : V₁ ⟶ S₁} {tgt₂ : V₂ ⟶ S₂}
        {e : g ≫ f ≅ f' ≫ h} {e' : g' ≫ f' ≅ f'' ≫ h'}
        (sc : kComp ≅ k' ≫ k) (bc : lComp ≅ l' ≫ l)
        (sourceComm : k ≫ src₀ ≅ src₁ ≫ g) (baseComm : l ≫ tgt₀ ≅ tgt₁ ≫ h)
        (sourceComm' : k' ≫ src₁ ≅ src₂ ≫ g') (baseComm' : l' ≫ tgt₁ ≅ tgt₂ ≫ h')
        (chartComm₀ : p ≫ tgt₀ ≅ src₀ ≫ f)
        (chartComm₁ : q ≫ tgt₁ ≅ src₁ ≫ f')
        (chartComm₂ : r ≫ tgt₂ ≅ src₂ ≫ f'')
        (dP : q ≫ l ≅ k ≫ p) (dP' : r ≫ l' ≅ k' ≫ q) (dComp : r ≫ lComp ≅ kComp ≫ p),
        dComp =
          Bicategory.whiskerLeftIso r bc ≪≫
            (Bicategory.associator r l' l).symm ≪≫
            Bicategory.whiskerRightIso dP' l ≪≫
            Bicategory.associator k' q l ≪≫
            Bicategory.whiskerLeftIso k' dP ≪≫
            (Bicategory.associator k' k p).symm ≪≫
            Bicategory.whiskerRightIso sc.symm p →
        ((((Bicategory.whiskerRightIso sourceComm f).trans
            (((Bicategory.associator src₁ g f).trans
              (Bicategory.whiskerLeftIso src₁ e)).trans
              (Bicategory.associator src₁ f' h).symm)).trans
          (Bicategory.whiskerRightIso chartComm₁.symm h)).trans
          (((Bicategory.associator q tgt₁ h).trans
            (Bicategory.whiskerLeftIso q baseComm).symm).trans
            (Bicategory.associator q l tgt₀).symm)).trans
          (Bicategory.whiskerRightIso dP tgt₀) =
        ((Bicategory.associator k src₀ f).trans
          (Bicategory.whiskerLeftIso k chartComm₀).symm).trans
          (Bicategory.associator k p tgt₀).symm →
        ((((Bicategory.whiskerRightIso sourceComm' f').trans
            (((Bicategory.associator src₂ g' f').trans
              (Bicategory.whiskerLeftIso src₂ e')).trans
              (Bicategory.associator src₂ f'' h').symm)).trans
          (Bicategory.whiskerRightIso chartComm₂.symm h')).trans
          (((Bicategory.associator r tgt₂ h').trans
            (Bicategory.whiskerLeftIso r baseComm').symm).trans
            (Bicategory.associator r l' tgt₁).symm)).trans
          (Bicategory.whiskerRightIso dP' tgt₁) =
        ((Bicategory.associator k' src₁ f').trans
          (Bicategory.whiskerLeftIso k' chartComm₁).symm).trans
          (Bicategory.associator k' q tgt₁).symm →
        let cell := (Bicategory.associator g' g f).trans
          ((Bicategory.whiskerLeftIso g' e).trans
            ((Bicategory.associator g' f' h).symm.trans
              ((Bicategory.whiskerRightIso e' h).trans
                (Bicategory.associator f'' h' h))))
        let srcComp := (((((Bicategory.whiskerRightIso sc src₀).trans
          (Bicategory.associator k' k src₀)).trans
          (Bicategory.whiskerLeftIso k' sourceComm)).trans
          (Bicategory.associator k' src₁ g).symm).trans
          (Bicategory.whiskerRightIso sourceComm' g)).trans
          (Bicategory.associator src₂ g' g)
        let baseComp := (((((Bicategory.whiskerRightIso bc tgt₀).trans
          (Bicategory.associator l' l tgt₀)).trans
          (Bicategory.whiskerLeftIso l' baseComm)).trans
          (Bicategory.associator l' tgt₁ h).symm).trans
          (Bicategory.whiskerRightIso baseComm' h)).trans
          (Bicategory.associator tgt₂ h' h)
        ((((Bicategory.whiskerRightIso srcComp f).trans
            (((Bicategory.associator src₂ (g' ≫ g) f).trans
              (Bicategory.whiskerLeftIso src₂ cell)).trans
              (Bicategory.associator src₂ f'' (h' ≫ h)).symm)).trans
          (Bicategory.whiskerRightIso chartComm₂.symm (h' ≫ h))).trans
          (((Bicategory.associator r tgt₂ (h' ≫ h)).trans
            (Bicategory.whiskerLeftIso r baseComp).symm).trans
            (Bicategory.associator r lComp tgt₀).symm)).trans
          (Bicategory.whiskerRightIso dComp tgt₀) =
        ((Bicategory.associator kComp src₀ f).trans
          (Bicategory.whiskerLeftIso kComp chartComm₀).symm).trans
          (Bicategory.associator kComp p tgt₀).symm := by
      intro 𝓑 _ U₀ U₁ U₂ V₀ V₁ V₂ X₀ S₀ X₁ S₁ X₂ S₂ f f' f'' g h g' h'
        k l k' l' kComp lComp p q r src₀ src₁ src₂ tgt₀ tgt₁ tgt₂ e e'
        sc bc sourceComm baseComm sourceComm' baseComm' chartComm₀ chartComm₁ chartComm₂
        dP dP' dComp hd' hP hP'
      apply Iso.ext
      have hPhom := congrArg Iso.hom hP
      have hP'hom := congrArg Iso.hom hP'
      rw [hd']
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
        Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
        Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc] at hPhom hP'hom ⊢
      have hRHS : (α_ kComp src₀ f).hom ≫ kComp ◁ chartComm₀.inv ≫ (α_ kComp p tgt₀).inv =
          (sc.hom ▷ src₀) ▷ f ≫ (α_ (k' ≫ k) src₀ f).hom ≫ (k' ≫ k) ◁ chartComm₀.inv ≫
            (α_ (k' ≫ k) p tgt₀).inv ≫ (sc.inv ▷ p) ▷ tgt₀ := by
        rw [Bicategory.associator_naturality_left_assoc,
          ← Bicategory.whisker_exchange_assoc,
          Bicategory.associator_inv_naturality_left_assoc sc.hom p tgt₀,
          ← Bicategory.comp_whiskerRight,
          ← Bicategory.comp_whiskerRight, Iso.hom_inv_id,
          Bicategory.id_whiskerRight, Bicategory.id_whiskerRight, Category.comp_id]
      rw [hRHS]
      congr 1
      have hbc : r ◁ (bc.inv ▷ tgt₀) ≫ (α_ r lComp tgt₀).inv ≫ (r ◁ bc.hom) ▷ tgt₀ =
          (α_ r (l' ≫ l) tgt₀).inv := by
        rw [Bicategory.associator_inv_naturality_middle_assoc,
          ← Bicategory.comp_whiskerRight, ← Bicategory.whiskerLeft_comp,
          Iso.inv_hom_id, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
          Category.comp_id]
      rw [reassoc_of% hbc]
      have hMoveE : (sourceComm'.hom ▷ g) ▷ f ≫ (α_ src₂ g' g).hom ▷ f ≫
          (α_ src₂ (g' ≫ g) f).hom ≫ src₂ ◁ (α_ g' g f).hom ≫
          src₂ ◁ (g' ◁ e.hom) ≫ src₂ ◁ (α_ g' f' h).inv =
          (α_ (k' ≫ src₁) g f).hom ≫ (k' ≫ src₁) ◁ e.hom ≫ (α_ (k' ≫ src₁) f' h).inv ≫
            (sourceComm'.hom ▷ f') ▷ h ≫ (α_ src₂ g' f').hom ▷ h ≫
            (α_ src₂ (g' ≫ f') h).hom := by
        have hp1 : (α_ src₂ g' g).hom ▷ f ≫ (α_ src₂ (g' ≫ g) f).hom ≫
            src₂ ◁ (α_ g' g f).hom =
            (α_ (src₂ ≫ g') g f).hom ≫ (α_ src₂ g' (g ≫ f)).hom := by
          rw [Bicategory.pentagon]
        rw [reassoc_of% hp1,
          Bicategory.associator_naturality_left_assoc sourceComm'.hom g f,
          ← Bicategory.associator_naturality_right_assoc src₂ g' e.hom,
          ← Bicategory.whisker_exchange_assoc sourceComm'.hom e.hom]
        congr 2
        have hp2 : (α_ src₂ g' (f' ≫ h)).hom ≫ src₂ ◁ (α_ g' f' h).inv =
            (α_ (src₂ ≫ g') f' h).inv ≫ (α_ src₂ g' f').hom ▷ h ≫ (α_ src₂ (g' ≫ f') h).hom := by
          rw [Iso.eq_inv_comp, ← Bicategory.pentagon_assoc, ← Bicategory.whiskerLeft_comp,
            Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.comp_id]
        rw [hp2, ← Bicategory.associator_inv_naturality_left_assoc sourceComm'.hom f' h]
      rw [reassoc_of% hMoveE]
      have hMoveBase : r ◁ (l' ◁ baseComm.inv) ≫ r ◁ (α_ l' l tgt₀).inv ≫
          (α_ r (l' ≫ l) tgt₀).inv ≫ (α_ r l' l).inv ▷ tgt₀ ≫ (dP'.hom ▷ l) ▷ tgt₀ =
          (α_ r l' (tgt₁ ≫ h)).inv ≫ (α_ (r ≫ l') tgt₁ h).inv ≫
            (dP'.hom ▷ tgt₁) ▷ h ≫ (α_ (k' ≫ q) tgt₁ h).hom ≫
            (k' ≫ q) ◁ baseComm.inv ≫ (α_ (k' ≫ q) l tgt₀).inv := by
        have hp3 : r ◁ (α_ l' l tgt₀).inv ≫ (α_ r (l' ≫ l) tgt₀).inv ≫
            (α_ r l' l).inv ▷ tgt₀ =
            (α_ r l' (l ≫ tgt₀)).inv ≫ (α_ (r ≫ l') l tgt₀).inv := by
          rw [← Bicategory.pentagon_inv]
        rw [reassoc_of% hp3,
          Bicategory.associator_inv_naturality_right_assoc r l' baseComm.inv]
        have hx : (α_ (r ≫ l') l tgt₀).inv ≫ (dP'.hom ▷ l) ▷ tgt₀ =
            dP'.hom ▷ (l ≫ tgt₀) ≫ (α_ (k' ≫ q) l tgt₀).inv :=
          (Bicategory.associator_inv_naturality_left dP'.hom l tgt₀).symm
        have hy : dP'.hom ▷ (tgt₁ ≫ h) =
            (α_ (r ≫ l') tgt₁ h).inv ≫ (dP'.hom ▷ tgt₁) ▷ h ≫ (α_ (k' ≫ q) tgt₁ h).hom :=
          (Iso.eq_inv_comp _).mpr (Bicategory.associator_naturality_left dP'.hom tgt₁ h).symm
        rw [hx, Bicategory.whisker_exchange_assoc dP'.hom baseComm.inv, reassoc_of% hy]
      rw [reassoc_of% hMoveBase]
      have hMid :
          (sourceComm'.hom ▷ f') ▷ h ≫ (α_ src₂ g' f').hom ▷ h ≫
            (α_ src₂ (g' ≫ f') h).hom ≫ src₂ ◁ (e'.hom ▷ h) ≫
            src₂ ◁ (α_ f'' h' h).hom ≫ (α_ src₂ f'' (h' ≫ h)).inv ≫
            chartComm₂.inv ▷ (h' ≫ h) ≫ (α_ r tgt₂ (h' ≫ h)).hom ≫
            r ◁ (α_ tgt₂ h' h).inv ≫ r ◁ (baseComm'.inv ▷ h) ≫
            r ◁ (α_ l' tgt₁ h).hom ≫ (α_ r l' (tgt₁ ≫ h)).inv ≫
            (α_ (r ≫ l') tgt₁ h).inv ≫ (dP'.hom ▷ tgt₁) ▷ h =
          ((α_ k' src₁ f').hom ≫ k' ◁ chartComm₁.inv ≫ (α_ k' q tgt₁).inv) ▷ h := by
        have hm1 : (α_ src₂ (g' ≫ f') h).hom ≫ src₂ ◁ (e'.hom ▷ h) ≫
            src₂ ◁ (α_ f'' h' h).hom ≫ (α_ src₂ f'' (h' ≫ h)).inv =
            (src₂ ◁ e'.hom) ▷ h ≫ (α_ src₂ f'' h').inv ▷ h ≫ (α_ (src₂ ≫ f'') h' h).hom := by
          rw [← Bicategory.associator_naturality_middle_assoc src₂ e'.hom h]
          congr 1
          rw [← cancel_epi ((α_ src₂ f'' h').hom ▷ h), ← Bicategory.comp_whiskerRight_assoc,
            Iso.hom_inv_id, Bicategory.id_whiskerRight, Category.id_comp,
            Bicategory.pentagon_assoc, Iso.hom_inv_id, Category.comp_id]
        have hm2 : (α_ (src₂ ≫ f'') h' h).hom ≫ chartComm₂.inv ▷ (h' ≫ h) ≫
            (α_ r tgt₂ (h' ≫ h)).hom ≫ r ◁ (α_ tgt₂ h' h).inv ≫
            r ◁ (baseComm'.inv ▷ h) ≫ r ◁ (α_ l' tgt₁ h).hom ≫
            (α_ r l' (tgt₁ ≫ h)).inv ≫ (α_ (r ≫ l') tgt₁ h).inv =
            (chartComm₂.inv ▷ h') ▷ h ≫ (α_ r tgt₂ h').hom ▷ h ≫
              (r ◁ baseComm'.inv) ▷ h ≫ (α_ r l' tgt₁).inv ▷ h := by
          rw [← Bicategory.associator_naturality_left_assoc chartComm₂.inv h' h]
          congr 1
          have hp4 : (α_ (r ≫ tgt₂) h' h).hom ≫ (α_ r tgt₂ (h' ≫ h)).hom ≫
              r ◁ (α_ tgt₂ h' h).inv =
              (α_ r tgt₂ h').hom ▷ h ≫ (α_ r (tgt₂ ≫ h') h).hom := by
            rw [← Bicategory.pentagon_assoc, ← Bicategory.whiskerLeft_comp,
              Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.comp_id]
          rw [reassoc_of% hp4,
            ← Bicategory.associator_naturality_middle_assoc r baseComm'.inv h]
          congr 2
          rw [← cancel_epi ((α_ r l' tgt₁).hom ▷ h), ← Bicategory.comp_whiskerRight,
            Iso.hom_inv_id, Bicategory.id_whiskerRight, Bicategory.pentagon_assoc,
            Iso.hom_inv_id_assoc, Iso.hom_inv_id]
        rw [reassoc_of% hm1, reassoc_of% hm2]
        simpa only [Bicategory.comp_whiskerRight, Category.assoc] using
          congrArg (fun m => m ▷ h) hP'hom
      rw [reassoc_of% hMid]
      simp only [Bicategory.comp_whiskerRight, Category.assoc]
      have hLeft1 : (α_ k' k src₀).hom ▷ f ≫ (k' ◁ sourceComm.hom) ▷ f =
          (α_ (k' ≫ k) src₀ f).hom ≫ (α_ k' k (src₀ ≫ f)).hom ≫
            k' ◁ (α_ k src₀ f).inv ≫ k' ◁ (sourceComm.hom ▷ f) ≫
            (α_ k' (src₁ ≫ g) f).inv := by
        have hp : (α_ k' k src₀).hom ▷ f ≫ (α_ k' (k ≫ src₀) f).hom =
            (α_ (k' ≫ k) src₀ f).hom ≫ (α_ k' k (src₀ ≫ f)).hom ≫ k' ◁ (α_ k src₀ f).inv := by
          rw [← Bicategory.pentagon_assoc, ← Bicategory.whiskerLeft_comp,
            Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.comp_id]
        rw [← cancel_mono (α_ k' (src₁ ≫ g) f).hom, Category.assoc, Category.assoc, Category.assoc,
          Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          Bicategory.associator_naturality_middle k' sourceComm.hom f, reassoc_of% hp]
      have hLeft2 : (α_ k' (src₁ ≫ g) f).inv ≫ (α_ k' src₁ g).inv ▷ f ≫
          (α_ (k' ≫ src₁) g f).hom =
          k' ◁ (α_ src₁ g f).hom ≫ (α_ k' src₁ (g ≫ f)).inv := by
        rw [← cancel_epi ((α_ k' src₁ g).hom ▷ f ≫ (α_ k' (src₁ ≫ g) f).hom), Category.assoc,
          Category.assoc, Iso.hom_inv_id_assoc, ← Bicategory.comp_whiskerRight_assoc,
          Iso.hom_inv_id, Bicategory.id_whiskerRight, Category.id_comp,
          Bicategory.pentagon_assoc, Iso.hom_inv_id, Category.comp_id]
      have hLeft3 : (α_ k' src₁ (g ≫ f)).inv ≫ (k' ≫ src₁) ◁ e.hom =
          k' ◁ (src₁ ◁ e.hom) ≫ (α_ k' src₁ (f' ≫ h)).inv :=
        (Bicategory.associator_inv_naturality_right k' src₁ e.hom).symm
      have hLeft4 : (α_ k' src₁ (f' ≫ h)).inv ≫ (α_ (k' ≫ src₁) f' h).inv ≫
          (α_ k' src₁ f').hom ▷ h =
          k' ◁ (α_ src₁ f' h).inv ≫ (α_ k' (src₁ ≫ f') h).inv := by
        rw [← Bicategory.pentagon_inv_assoc, ← Bicategory.comp_whiskerRight,
          Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.comp_id]
      have hLeft5 : (α_ k' (src₁ ≫ f') h).inv ≫ (k' ◁ chartComm₁.inv) ▷ h =
          k' ◁ (chartComm₁.inv ▷ h) ≫ (α_ k' (q ≫ tgt₁) h).inv :=
        (Bicategory.associator_inv_naturality_middle k' chartComm₁.inv h).symm
      have hLeft6 : (α_ k' (q ≫ tgt₁) h).inv ≫ (α_ k' q tgt₁).inv ▷ h ≫
          (α_ (k' ≫ q) tgt₁ h).hom =
          k' ◁ (α_ q tgt₁ h).hom ≫ (α_ k' q (tgt₁ ≫ h)).inv := by
        rw [← cancel_epi ((α_ k' q tgt₁).hom ▷ h ≫ (α_ k' (q ≫ tgt₁) h).hom), Category.assoc,
          Category.assoc, Iso.hom_inv_id_assoc, ← Bicategory.comp_whiskerRight_assoc,
          Iso.hom_inv_id, Bicategory.id_whiskerRight, Category.id_comp,
          Bicategory.pentagon_assoc, Iso.hom_inv_id, Category.comp_id]
      have hLeft7 : (α_ k' q (tgt₁ ≫ h)).inv ≫ (k' ≫ q) ◁ baseComm.inv =
          k' ◁ (q ◁ baseComm.inv) ≫ (α_ k' q (l ≫ tgt₀)).inv :=
        (Bicategory.associator_inv_naturality_right k' q baseComm.inv).symm
      have hLeft8 : (α_ k' q (l ≫ tgt₀)).inv ≫ (α_ (k' ≫ q) l tgt₀).inv ≫
          (α_ k' q l).hom ▷ tgt₀ =
          k' ◁ (α_ q l tgt₀).inv ≫ (α_ k' (q ≫ l) tgt₀).inv := by
        rw [← Bicategory.pentagon_inv_assoc, ← Bicategory.comp_whiskerRight,
          Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.comp_id]
      have hLeft9 : (α_ k' (q ≫ l) tgt₀).inv ≫ (k' ◁ dP.hom) ▷ tgt₀ =
          k' ◁ (dP.hom ▷ tgt₀) ≫ (α_ k' (k ≫ p) tgt₀).inv :=
        (Bicategory.associator_inv_naturality_middle k' dP.hom tgt₀).symm
      rw [reassoc_of% hLeft1, reassoc_of% hLeft2, reassoc_of% hLeft3,
        reassoc_of% hLeft4, reassoc_of% hLeft5, reassoc_of% hLeft6,
        reassoc_of% hLeft7, reassoc_of% hLeft8, reassoc_of% hLeft9]
      have hInner :
          k' ◁ (sourceComm.hom ▷ f) ≫ k' ◁ (α_ src₁ g f).hom ≫
            k' ◁ (src₁ ◁ e.hom) ≫ k' ◁ (α_ src₁ f' h).inv ≫
            k' ◁ (chartComm₁.inv ▷ h) ≫ k' ◁ (α_ q tgt₁ h).hom ≫
            k' ◁ (q ◁ baseComm.inv) ≫ k' ◁ (α_ q l tgt₀).inv ≫
            k' ◁ (dP.hom ▷ tgt₀) =
          k' ◁ ((α_ k src₀ f).hom ≫ k ◁ chartComm₀.inv ≫ (α_ k p tgt₀).inv) := by
        simpa only [Bicategory.whiskerLeft_comp, Category.assoc] using
          congrArg (fun m => k' ◁ m) hPhom
      rw [reassoc_of% hInner]
      simp only [Bicategory.whiskerLeft_comp, Category.assoc]
      rw [← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
        Category.id_comp, ← Bicategory.associator_naturality_right_assoc k' k chartComm₀.inv]
      congr 2
      have hFinal : (α_ k' k (p ≫ tgt₀)).hom ≫ k' ◁ (α_ k p tgt₀).inv ≫
          (α_ k' (k ≫ p) tgt₀).inv ≫ (α_ k' k p).inv ▷ tgt₀ =
          (α_ (k' ≫ k) p tgt₀).inv := by
        rw [Bicategory.pentagon_inv, Iso.hom_inv_id_assoc]
      rw [reassoc_of% hFinal]
    exact aux (𝓑 := SchPseudofunctor.{u}) sc bc P.sourceComm P.baseComm P'.sourceComm P'.baseComm
      A.chartComm B.chartComm C.chartComm _ _ _ (hd _ _ _) P.coherent P'.coherent

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
