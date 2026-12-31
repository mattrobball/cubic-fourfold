module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

set_option maxHeartbeats 1000000 in
/-- A lift of a stack square to a pair of compatible scheme atlas presentations. -/
@[blueprint "relative_dm_cotangent_presentation_map"]
structure RelativeDmCotangentPresentationMap
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (e : g ≫ f ≅ f' ≫ h) where
  /-- The map of the source atlas schemes. -/
  sourceMap : A'.source.U ⟶ A.source.U
  /-- The map of the target atlas schemes. -/
  baseMap : A'.base.U ⟶ A.base.U
  /-- The lift of the source map. -/
  sourceComm : SchemeMap sourceMap ≫ A.source.map ≅ A'.source.map ≫ g
  /-- The lift of the target map. -/
  baseComm : SchemeMap baseMap ≫ A.base.map ≅ A'.base.map ≫ h
  /-- The square of scheme maps commutes. -/
  chartsComm : sourceMap ≫ A.chartMap = A'.chartMap ≫ baseMap
  /-- Pasting the atlas cells agrees with the given stack square. -/
  coherent :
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
      direct

end HodgeAtoms.Stack
