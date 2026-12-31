module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.action_cell

/-!
# The action map of a restricted action, for the projections of the action products
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "J" T:max => (yonedaGrp.obj T).singleObjSection.toFunctor
local notation "Trv[" T "," K "]" =>
  ((Grothendieck.forget (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
    MonCat.toCat)).toPseudofunctor.comp K)
local notation "Lab[" ρ "]" =>
  (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
    (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {S : Scheme.{u}}

/-- The comparison of the action maps along a homomorphism `ρ : G ⟶ T`, for the projections, the maps
`ρ × 1` and the maps `1 × f` of the action products themselves. -/
theorem exists_restrictGroup_actionCell_of_projections {G T : Grp (Over S)}
    (ρ : G ⟶ T)
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {BY : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGY : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp BY).obj ⟨U⟩))
    (hSY : ((J T).toPseudofunctor.comp BY).IsStack (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    (hB : BY = Trv[T,K])
    (α : BY ⟶ B)
    (f : StackOver.Hom (StackOver.ofSlice _ hGY hSY) (StackOver.ofSlice _ hGX hSX))
    (e : CoGrothendieck.map f.left ⋙ sliceExtensionTotalComparison _ ≅
      sliceExtensionTotalComparison _ ⋙ CoGrothendieck.map ((J T).toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget ((J T).toPseudofunctor.comp B)).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BY)).obj z).base)
        (e.hom.app z))
    (AY : CoherentGroupPresheafAction (yonedaGrp.obj G) ((J T).toPseudofunctor.comp BY))
    (hAY : AY.action = (Lab[ρ]).comp BY)
    (AX : CoherentGroupPresheafAction (yonedaGrp.obj G) ((J T).toPseudofunctor.comp B))
    (hAX : AX.action = (Lab[ρ]).comp B)
    {b₁ : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp BY)}
    (hb₁ : b₁ = coherentActionSliceMorphism hGY hSY AY)
    {a₁ : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp B)}
    (ha₁ : a₁ = coherentActionSliceMorphism hGX hSX AX)
    {b₂ : (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp BY)}
    (hb₂ : b₂ = coherentActionSliceMorphism hGY hSY ⟨_, rfl⟩)
    {a₂ : (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      sliceExtension ((J T).toPseudofunctor.comp B)}
    (ha₂ : a₂ = coherentActionSliceMorphism hGX hSX ⟨B, rfl⟩)
    (H₁ : (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY)) ≫ f.left =
      (groupSchemeActionProductMap G.X f).left ≫ (groupSchemeActionProjectionPseudofunctor G.X
        (StackOver.ofSlice _ hGX hSX)))
    (H₂ : (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGY hSY)) ≫ f.left =
      (groupSchemeActionProductMap T.X f).left ≫ (groupSchemeActionProjectionPseudofunctor T.X
        (StackOver.ofSlice _ hGX hSX)))
    (hp : (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY)) =
      (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hGY hSY)) ≫
        (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGY hSY)))
    (hq : (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX)) =
      (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hGX hSX)) ≫
        (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGX hSX)))
    (c₁ : (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY)) ≅ b₁)
    (hc₁ : IsUnitCell c₁)
    (c₂ : (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGY hSY)) ≅ b₂)
    (hc₂ : IsUnitCell c₂)
    (cell₁ : b₁ ≫ f.left ≅ (groupSchemeActionProductMap G.X f).left ≫ a₁)
    (h₁ : ∀ V z, CellComponentsAt α e b₁ (groupSchemeActionProjectionPseudofunctor G.X
      (StackOver.ofSlice _ hGY hSY)) cell₁ V z ((yonedaGrp.map ρ).app (op z.snd.1.base)
        (sliceExtensionActionGroupPoint hGY hSY V z)))
    (cell₂ : b₂ ≫ f.left ≅ (groupSchemeActionProductMap T.X f).left ≫ a₂)
    (h₂ : ∀ V z, CellComponentsAt α e b₂ (groupSchemeActionProjectionPseudofunctor T.X
      (StackOver.ofSlice _ hGY hSY)) cell₂ V z (sliceExtensionActionGroupPoint hGY hSY V z))
    (c : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X,
      (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X;
      (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hGY hSY)).vcomp
        (groupSchemeActionProductMap T.X f).left,
      (groupSchemeActionProductMap G.X f).left.vcomp
        (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hGX hSX))))
    (hc : ProjectionCellsAgree H₁ H₂ hp hq c) :
    ∃ w : a₁ ≅ (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hGX hSX)) ≫
      a₂, FixingCellsAgree hp c₁ c₂ cell₁ cell₂ c w :=
  exists_restrictGroup_actionCell ρ hGY hSY hGX hSX hB α f e vertical AY hAY AX hAX hb₁ ha₁ hb₂ ha₂ rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => HEq.rfl) (fun _ _ => HEq.rfl) (fun _ _ => HEq.rfl) (fun _ _ => HEq.rfl) H₁ H₂ hp hq c₁ hc₁ c₂ hc₂ cell₁ h₁ cell₂ h₂ c hc
    (g₁ := (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY)))
    (f₁ := (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX)))
    (g₂ := (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGY hSY)))
    (f₂ := (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGX hSX)))
    (p := (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hGY hSY)))
    (q := (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hGX hSX)))
    (j₁ := (groupSchemeActionProductMap G.X f).left)
    (j₂ := (groupSchemeActionProductMap T.X f).left)
    (k₁ := fun V z => ((yonedaGrp.map ρ).app (op z.snd.1.base)
      (sliceExtensionActionGroupPoint hGY hSY V z)))
    (k₂ := fun V z => (sliceExtensionActionGroupPoint hGY hSY V z))
    (l₁ := fun V z => ((yonedaGrp.map ρ).app (op z.snd.1.base)
      (sliceExtensionActionGroupPoint hGX hSX V z)))
    (l₂ := fun V z => (sliceExtensionActionGroupPoint hGX hSX V z))

end HodgeAtoms
