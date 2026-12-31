module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_comp

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace RelativeDmCotangentPresentationMap

local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

/-- The source and base comparisons in the composite are the pastings of
the atlas comparisons, after comparison with the composites of scheme maps. -/
theorem comp_atlasCells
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
    (let k : (schemeStack B.source.U).toSchPseudofunctor ⟶ (schemeStack A.source.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.sourceMap)
    let k' : (schemeStack C.source.U).toSchPseudofunctor ⟶ (schemeStack B.source.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map P'.sourceMap)
    let kComp := HodgeAtoms.Stack.ofPresheafHom (yoneda.map (P'.comp P).sourceMap)
    ∃ sc : kComp ≅ k' ≫ k,
      (P'.comp P).sourceComm =
        let s₁ := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sc A.source.map
        let s₂ := Bicategory.associator (B := SchPseudofunctor.{u}) k' k A.source.map
        let s₃ := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) k' P.sourceComm
        let s₄ := (Bicategory.associator (B := SchPseudofunctor.{u}) k' B.source.map g).symm
        let s₅ := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) P'.sourceComm g
        let s₆ := Bicategory.associator (B := SchPseudofunctor.{u}) C.source.map g' g
        ((((s₁.trans s₂).trans s₃).trans s₄).trans s₅).trans s₆) ∧
    (let l : (schemeStack B.base.U).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.baseMap)
    let l' : (schemeStack C.base.U).toSchPseudofunctor ⟶ (schemeStack B.base.U).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map P'.baseMap)
    let lComp := HodgeAtoms.Stack.ofPresheafHom (yoneda.map (P'.comp P).baseMap)
    ∃ bc : lComp ≅ l' ≫ l,
      (P'.comp P).baseComm =
        let b₁ := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) bc A.base.map
        let b₂ := Bicategory.associator (B := SchPseudofunctor.{u}) l' l A.base.map
        let b₃ := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) l' P.baseComm
        let b₄ := (Bicategory.associator (B := SchPseudofunctor.{u}) l' B.base.map h).symm
        let b₅ := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) P'.baseComm h
        let b₆ := Bicategory.associator (B := SchPseudofunctor.{u}) C.base.map h' h
        ((((b₁.trans b₂).trans b₃).trans b₄).trans b₅).trans b₆) := by
  constructor
  · refine ⟨eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map_comp P'.sourceMap P.sourceMap)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (yoneda.map P'.sourceMap) (yoneda.map P.sourceMap), ?_⟩
    rfl
  · refine ⟨eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map_comp P'.baseMap P.baseMap)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (yoneda.map P'.baseMap) (yoneda.map P.baseMap), ?_⟩
    rfl

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
