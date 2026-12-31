module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public section
namespace HodgeAtoms.Stack.CotangentLocal
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false in
/-- Coherence of a lift over the identity base can be checked on all test schemes. -/
theorem presentationCoherenceAt
    {X S X' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (e : g ≫ f ≅ f' ≫ 𝟙 S.toSchPseudofunctor)
    (sourceMap : A'.source.U ⟶ A.source.U) (baseMap : A'.base.U ⟶ A.base.U)
    (sourceComm : SchemeMap sourceMap ≫ A.source.map ≅ A'.source.map ≫ g)
    (baseComm : SchemeMap baseMap ≫ A.base.map ≅ A'.base.map ≫ 𝟙 S.toSchPseudofunctor)
    (chartsComm : sourceMap ≫ A.chartMap = A'.chartMap ≫ baseMap) :
    let h := 𝟙 S.toSchPseudofunctor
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
        (A'.chartComm.inv.as.app ⟨W⟩).toNatTrans.app x ≫
        (baseComm.inv.as.app ⟨W⟩).toNatTrans.app ((q.app ⟨W⟩).toFunctor.obj x) ≫
        (tgt.app ⟨W⟩).toFunctor.map δ =
        (A.chartComm.inv.as.app ⟨W⟩).toNatTrans.app ((k.app ⟨W⟩).toFunctor.obj x) := by
  intro h k l p q chartCell d src src' tgt tgt' acrossSource a₁ a₂ a₃ acrossStack acrossPrime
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
    simpa only [Category.assoc, Category.id_comp, Category.comp_id] using! hh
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
    simpa only [Category.assoc, Category.id_comp, Category.comp_id] using!
      hc W x ((d.hom.as.app ⟨W⟩).toNatTrans.app x)

end HodgeAtoms.Stack.CotangentLocal
