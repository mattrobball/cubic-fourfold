module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public section
namespace HodgeAtoms.Stack.CotangentLocal
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
attribute [local instance] CategoryTheory.uliftCategory
/-- Coherence of a lift over an arbitrary base morphism can be checked on all test schemes. -/
theorem coneSpecialization_chartCoherenceAt
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (e : g ≫ f ≅ f' ≫ h)
    (sourceMap : A'.source.U ⟶ A.source.U) (baseMap : A'.base.U ⟶ A.base.U)
    (sourceComm : SchemeMap sourceMap ≫ A.source.map ≅ A'.source.map ≫ g)
    (baseComm : SchemeMap baseMap ≫ A.base.map ≅ A'.base.map ≫ h)
    (chartsComm : sourceMap ≫ A.chartMap = A'.chartMap ≫ baseMap) :
    let k := SchemeMap sourceMap
    let l := SchemeMap baseMap
    let p := SchemeMap A.chartMap
    let q := SchemeMap A'.chartMap
    let chartCell : yoneda.map A'.chartMap ≫ yoneda.map baseMap =
        yoneda.map sourceMap ≫ yoneda.map A.chartMap := by
      simp only [← Functor.map_comp, chartsComm]
    let d : q ≫ l ≅ k ≫ p :=
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (yoneda.map A'.chartMap) (yoneda.map baseMap)).symm ≪≫
        eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
          chartCell) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map sourceMap) (yoneda.map A.chartMap)
    let src := A.source.map
    let src' := A'.source.map
    let tgt := A.base.map
    let tgt' := A'.base.map
    let acrossSource : (k ≫ src) ≫ f ≅ (src' ≫ g) ≫ f :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sourceComm f
    let a₁ : (src' ≫ g) ≫ f ≅ src' ≫ (g ≫ f) := Bicategory.associator (B := SchPseudofunctor.{u}) src' g f
    let a₂ : src' ≫ (g ≫ f) ≅ src' ≫ (f' ≫ h) := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) src' e
    let a₃ : (src' ≫ f') ≫ h ≅ src' ≫ (f' ≫ h) := Bicategory.associator (B := SchPseudofunctor.{u}) src' f' h
    let acrossStack := (a₁.trans a₂).trans a₃.symm
    let acrossPrime : (src' ≫ f') ≫ h ≅ (q ≫ tgt') ≫ h :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) A'.chartComm.symm h
    let b₁ : (q ≫ tgt') ≫ h ≅ q ≫ (tgt' ≫ h) := Bicategory.associator (B := SchPseudofunctor.{u}) q tgt' h
    let b₂ : q ≫ (l ≫ tgt) ≅ q ≫ (tgt' ≫ h) := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q baseComm
    let b₃ : (q ≫ l) ≫ tgt ≅ q ≫ (l ≫ tgt) := Bicategory.associator (B := SchPseudofunctor.{u}) q l tgt
    let acrossBase := (b₁.trans b₂.symm).trans b₃.symm
    let acrossChart : (q ≫ l) ≫ tgt ≅ (k ≫ p) ≫ tgt :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d tgt
    let c₁ : (k ≫ src) ≫ f ≅ k ≫ (src ≫ f) := Bicategory.associator (B := SchPseudofunctor.{u}) k src f
    let c₂ : k ≫ (p ≫ tgt) ≅ k ≫ (src ≫ f) := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) k A.chartComm
    let c₃ : (k ≫ p) ≫ tgt ≅ k ≫ (p ≫ tgt) := Bicategory.associator (B := SchPseudofunctor.{u}) k p tgt
    let direct := (c₁.trans c₂.symm).trans c₃.symm
    (((acrossSource.trans acrossStack).trans acrossPrime).trans acrossBase).trans acrossChart =
      direct ↔
    ∀ (W : Scheme.{u}ᵒᵖ) (x : (schemeStack A'.source.U).toSchPseudofunctor.obj ⟨W⟩)
      (δ : (l.app ⟨W⟩).toFunctor.obj ((q.app ⟨W⟩).toFunctor.obj x) ⟶
        (p.app ⟨W⟩).toFunctor.obj ((k.app ⟨W⟩).toFunctor.obj x)),
      (f.app ⟨W⟩).toFunctor.map ((sourceComm.hom.as.app ⟨W⟩).toNatTrans.app x) ≫
        (e.hom.as.app ⟨W⟩).toNatTrans.app ((src'.app ⟨W⟩).toFunctor.obj x) ≫
        (h.app ⟨W⟩).toFunctor.map ((A'.chartComm.inv.as.app ⟨W⟩).toNatTrans.app x) ≫
        (baseComm.inv.as.app ⟨W⟩).toNatTrans.app ((q.app ⟨W⟩).toFunctor.obj x) ≫
        (tgt.app ⟨W⟩).toFunctor.map δ =
        (A.chartComm.inv.as.app ⟨W⟩).toNatTrans.app ((k.app ⟨W⟩).toFunctor.obj x) := by
  intro k l p q chartCell d src src' tgt tgt' acrossSource a₁ a₂ a₃ acrossStack acrossPrime
    b₁ b₂ b₃ acrossBase acrossChart c₁ c₂ c₃ direct
  constructor
  · intro hc W x δ
    have hd : δ = (d.hom.as.app ⟨W⟩).toNatTrans.app x := Subsingleton.elim _ _
    subst δ
    have hh := congrArg (fun (μ : _ ≅ _) => (μ.hom.as.app ⟨W⟩).toNatTrans.app x) hc
    change (((((f.app ⟨W⟩).toFunctor.map ((sourceComm.hom.as.app ⟨W⟩).toNatTrans.app x) ≫
          ((𝟙 _ ≫ (e.hom.as.app ⟨W⟩).toNatTrans.app _) ≫ 𝟙 _)) ≫
          (h.app ⟨W⟩).toFunctor.map ((A'.chartComm.inv.as.app ⟨W⟩).toNatTrans.app x)) ≫
          ((𝟙 _ ≫ (baseComm.inv.as.app ⟨W⟩).toNatTrans.app _) ≫ 𝟙 _)) ≫
          (A.base.map.app ⟨W⟩).toFunctor.map ((d.hom.as.app ⟨W⟩).toNatTrans.app x)) =
        ((𝟙 _ ≫ (A.chartComm.inv.as.app ⟨W⟩).toNatTrans.app _) ≫ 𝟙 _) at hh
    erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id, Category.comp_id, Category.assoc, Category.assoc, Category.assoc] at hh
    exact hh
  · intro hc
    apply Iso.ext
    ext T x
    let W := T.as
    change (((((f.app ⟨W⟩).toFunctor.map ((sourceComm.hom.as.app ⟨W⟩).toNatTrans.app x) ≫
          ((𝟙 _ ≫ (e.hom.as.app ⟨W⟩).toNatTrans.app _) ≫ 𝟙 _)) ≫
          (h.app ⟨W⟩).toFunctor.map ((A'.chartComm.inv.as.app ⟨W⟩).toNatTrans.app x)) ≫
          ((𝟙 _ ≫ (baseComm.inv.as.app ⟨W⟩).toNatTrans.app _) ≫ 𝟙 _)) ≫
          (A.base.map.app ⟨W⟩).toFunctor.map ((d.hom.as.app ⟨W⟩).toNatTrans.app x)) =
        ((𝟙 _ ≫ (A.chartComm.inv.as.app ⟨W⟩).toNatTrans.app _) ≫ 𝟙 _)
    erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id, Category.comp_id, Category.assoc, Category.assoc, Category.assoc]
    exact
      hc W x ((d.hom.as.app ⟨W⟩).toNatTrans.app x)

/-- Cancellation of the atlas coherence equations on a square of points.
The source comparison is specified, and the base atlas has thin fibres. -/
theorem coneSpecialization_chartCancelAt
    {X U Y V A B C D S : Type*}
    [Category* X] [Category* U] [Category* Y] [Category* V]
    [Category* A] [Category* B] [Category* C] [Category* D] [Category* S]
    [Quiver.IsThin A]
    (f : X ⥤ S) (u : U ⥤ S) (y : Y ⥤ S) (v : V ⥤ S)
    (a : A ⥤ S) (b : B ⥤ S) (c : C ⥤ S) (d : D ⥤ S)
    (i : U ⥤ X) (j : V ⥤ Y) (g : Y ⥤ X) (h : V ⥤ U)
    (I : B ⥤ A) (J : D ⥤ C) (G : C ⥤ A) (H : D ⥤ B)
    (ei : i ⋙ f ≅ u) (ej : j ⋙ y ≅ v) (eg : g ⋙ f ≅ y) (eh : h ⋙ u ≅ v)
    (eI : b ≅ I ⋙ a) (eJ : d ≅ J ⋙ c) (eG : c ≅ G ⋙ a) (eH : d ≅ H ⋙ b)
    {x₀ x₁ : X} {w₀ w₁ : A} {r : U} {s : Y} {t : V} {l : B} {m : C} {n : D}
    (sx : x₀ ⟶ x₁) (sw : w₀ ⟶ w₁)
    (si : x₀ ⟶ i.obj r) (sj : s ⟶ j.obj t) (sg : x₁ ⟶ g.obj s) (sh : r ⟶ h.obj t)
    (di : I.obj l ⟶ w₀) (dj : J.obj n ⟶ m) (dg : G.obj m ⟶ w₁) (dh : H.obj n ⟶ l)
    (rx : i.obj (h.obj t) ⟶ g.obj (j.obj t)) (rw : I.obj (H.obj n) ⟶ G.obj (J.obj n))
    (ax : f.obj x₀ ⟶ a.obj w₀) (ax' : f.obj x₁ ⟶ a.obj w₁)
    (ar : u.obj r ⟶ b.obj l) (as' : y.obj s ⟶ c.obj m) (at' : v.obj t ⟶ d.obj n)
    [IsIso si] [IsIso di] [IsIso sw]
    (hs : si ≫ i.map sh ≫ rx = sx ≫ sg ≫ g.map sj)
    (hx : ax ≫ a.map sw = f.map sx ≫ ax')
    (he : ei.hom.app (h.obj t) ≫ eh.hom.app t =
      f.map rx ≫ eg.hom.app (j.obj t) ≫ ej.hom.app t)
    (hb : eH.hom.app n ≫ eI.hom.app (H.obj n) ≫ a.map rw =
      eJ.hom.app n ≫ eG.hom.app (J.obj n))
    (hi : f.map si ≫ ei.hom.app r ≫ ar ≫ eI.hom.app l ≫ a.map di = ax)
    (hj : y.map sj ≫ ej.hom.app t ≫ at' ≫ eJ.hom.app n ≫ c.map dj = as')
    (hg : f.map sg ≫ eg.hom.app s ≫ as' ≫ eG.hom.app m ≫ a.map dg = ax') :
    u.map sh ≫ eh.hom.app t ≫ at' ≫ eH.hom.app n ≫ b.map dh = ar := by
  have he₁ := ei.hom.naturality sh
  have he₂ := eg.hom.naturality sj
  have hb₁ := eI.hom.naturality dh
  have hb₂ := eG.hom.naturality dj
  simp only [Functor.comp_map] at he₁ he₂ hb₁ hb₂
  apply (cancel_epi (f.map si ≫ ei.hom.app r)).mp
  apply (cancel_mono (eI.hom.app l ≫ a.map di ≫ a.map sw)).mp
  simp only [Category.assoc]
  rw [reassoc_of% hi, hx, ← hg, ← hj]
  simp only [Category.assoc]
  rw [← reassoc_of% he₁, reassoc_of% he, reassoc_of% hb₁, ← reassoc_of% he₂,
    reassoc_of% hb₂]
  have hw : I.map dh ≫ di ≫ sw = rw ≫ G.map dj ≫ dg := Subsingleton.elim _ _
  simp only [← Functor.map_comp, ← Functor.map_comp_assoc, hs, hw]
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hb]

end HodgeAtoms.Stack.CotangentLocal
