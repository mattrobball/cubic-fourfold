module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fixing_pastes
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_group_points
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.group_points

/-!
# The unit and multiplication squares of the trivial actions, for unspecified maps

The structure maps of the trivial actions on `F` and `X` enter the construction of the action cells
only through a few cells and through the group components of their values. The two statements below
list these for arbitrary stacks `F` and `X`, so that the construction does not unfold the maps.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- For a square of stacks from `J : TA ⟶ TB` to `j : PA ⟶ PB` with sides `m`, `n`, and for 2-cells
`c`, `c'` over `i : A ⟶ B` and `j`: the pastings of `c` and of `c'` with the square agree, up to the
2-cells `r` and `r'`. -/
abbrev SideCellEquation {A B PA PB TA TB : StackInGroupoids.{u}} (i : StackInGroupoids.Hom A B)
    (p : StackInGroupoids.Hom PA A) (j : StackInGroupoids.Hom PA PB)
    (J : StackInGroupoids.Hom TA TB) (m : StackInGroupoids.Hom TA PA)
    (n : StackInGroupoids.Hom TB PB) (a a' : StackInGroupoids.Hom PB B)
    (e : StackInGroupoids.Hom TB B) (d : Cell(TA, PB; m.vcomp j, J.vcomp n))
    (c : Cell(PA, B; p.vcomp i, j.vcomp a)) (c' : Cell(PA, B; p.vcomp i, j.vcomp a'))
    (r : Cell(TB, B; n.vcomp a, e)) (r' : Cell(TB, B; n.vcomp a', e)) : Prop :=
  pasteSquareCells c d ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) J r =
    pasteSquareCells c' d ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) J r'

/-- For two squares of stacks from `J : TA ⟶ TB` to `j : PA ⟶ PB`, and 2-cells `c`, `c'` over `i` and
`j`: the pasting of `c` with the first square and the pasting of `c'` with the second square agree, up
to the 2-cell `r`. -/
abbrev FaceCellEquation {A B PA PB TA TB : StackInGroupoids.{u}} (i : StackInGroupoids.Hom A B)
    (p : StackInGroupoids.Hom PA A) (j : StackInGroupoids.Hom PA PB)
    (J : StackInGroupoids.Hom TA TB) (m m' : StackInGroupoids.Hom TA PA)
    (n n' : StackInGroupoids.Hom TB PB) (a a' : StackInGroupoids.Hom PB B)
    (h : m'.vcomp p = m.vcomp p) (d : Cell(TA, PB; m.vcomp j, J.vcomp n))
    (d' : Cell(TA, PB; m'.vcomp j, J.vcomp n')) (c : Cell(PA, B; p.vcomp i, j.vcomp a))
    (c' : Cell(PA, B; p.vcomp i, j.vcomp a')) (r : Cell(TB, B; n.vcomp a, n'.vcomp a')) : Prop :=
  eqToIso (congrArg (fun k => k.vcomp i) h) ≪≫ pasteSquareCells c d ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) J r = pasteSquareCells c' d'

variable {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
  (i : StackOver.Hom (OnBase F) (OnBase X))

/-- The square of the unit sections of the trivial actions. Its data suffice for the compatibility
of a fixing cell with the unit. -/
theorem exists_unit_square :
    ∃ (uF : StackInGroupoids.Hom (OnBase F).X (groupSchemeActionProduct G.X (OnBase F)).X)
      (uX : StackInGroupoids.Hom (OnBase X).X (groupSchemeActionProduct G.X (OnBase X)).X)
      (cu : Cell((OnBase F).X, (groupSchemeActionProduct G.X (OnBase X)).X; uF.vcomp (groupSchemeActionProductMap G.X i).left, i.left.vcomp uX))
      (ηp : Cell((OnBase X).X, (OnBase X).X; uX.vcomp (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)),
        Pseudofunctor.StrongTrans.id (OnBase X).X.toSchPseudofunctor)),
      (∀ (V : Scheme.{u}) (x : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩) (b : Over S)
        (β : b ⟶ ((uF.app ⟨op V⟩).toFunctor.obj x).snd.1.base),
        (Over.forget S).IsHomLift (𝟙 V) β → (yonedaGrp.obj G).map β.op
          (sliceExtensionActionGroupPoint F.property.1 F.property.2 V ((uF.app ⟨op V⟩).toFunctor.obj x)) = 1) ∧
      (∀ (V : Scheme.{u}) (x : (OnBase X).X.toSchPseudofunctor.obj ⟨op V⟩) (b : Over S)
        (β : b ⟶ ((uX.app ⟨op V⟩).toFunctor.obj x).snd.1.base),
        (Over.forget S).IsHomLift (𝟙 V) β → (yonedaGrp.obj G).map β.op
          (sliceExtensionActionGroupPoint X.property.1 X.property.2 V ((uX.app ⟨op V⟩).toFunctor.obj x)) = 1) ∧
      ∀ (aX : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
        (fix : Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).vcomp i.left, (groupSchemeActionProductMap G.X i).left.vcomp aX)),
        (∃ ηa : Cell((OnBase X).X, (OnBase X).X; uX.vcomp aX,
            Pseudofunctor.StrongTrans.id (OnBase X).X.toSchPseudofunctor),
          SideCellEquation (A := (OnBase F).X) (B := (OnBase X).X)
              (PA := (groupSchemeActionProduct G.X (OnBase F)).X) (PB := (groupSchemeActionProduct G.X (OnBase X)).X)
              (TA := (OnBase F).X) (TB := (OnBase X).X) i.left (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
              (groupSchemeActionProductMap G.X i).left i.left uF uX (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) aX
              (Pseudofunctor.StrongTrans.id (OnBase X).X.toSchPseudofunctor) cu (actionProductProjectionCell G i) fix ηp ηa) →
        ∃ ηa, IsFixingUnitCompatible G i aX fix ηa :=
  ⟨(trivialDmStackGroupAction G F).unitMap,
    (trivialDmStackGroupAction G X).unitMap,
    unitProductSquareCell G i,
    eqToIso (trivialDmStackGroupAction G X).unitMap_snd,
    fun _ x _ β hβ => actionGroupPoint_unit F x β hβ,
    fun _ x _ β hβ => actionGroupPoint_unit X x β hβ,
    fun _ _ h => h⟩

variable (aX : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
  (hOver : Pseudofunctor.StrongTrans.vcomp aX (OnBase X).toBase =
    (groupSchemeActionProduct G.X (OnBase X)).toBase)
  (fix : Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X; (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).vcomp i.left, (groupSchemeActionProductMap G.X i).left.vcomp aX))


/-- The squares of the multiplication maps, of the actions on the last factor and of the
projections to the last two factors, for the trivial action on `F` and the action map `aX` on `X`.
Their data suffice for the multiplicativity of a fixing cell. -/
theorem exists_mul_square :
    ∃ (mF bF rF : StackInGroupoids.Hom (tripDom (S := S) (G := G.X) (OnBase F).toBase) (groupSchemeActionProduct G.X (OnBase F)).X)
      (mX bX rX : StackInGroupoids.Hom (tripDom (S := S) (G := G.X) (OnBase X).toBase) (groupSchemeActionProduct G.X (OnBase X)).X)
      (J : StackInGroupoids.Hom (tripDom (S := S) (G := G.X) (OnBase F).toBase) (tripDom (S := S) (G := G.X) (OnBase X).toBase))
      (cm : Cell((tripDom (S := S) (G := G.X) (OnBase F).toBase), (groupSchemeActionProduct G.X (OnBase X)).X; mF.vcomp (groupSchemeActionProductMap G.X i).left, J.vcomp mX))
      (cb : Cell((tripDom (S := S) (G := G.X) (OnBase F).toBase), (groupSchemeActionProduct G.X (OnBase X)).X; bF.vcomp (groupSchemeActionProductMap G.X i).left, J.vcomp bX))
      (cr : Cell((tripDom (S := S) (G := G.X) (OnBase F).toBase), (groupSchemeActionProduct G.X (OnBase X)).X; rF.vcomp (groupSchemeActionProductMap G.X i).left, J.vcomp rX))
      (h₁ : rF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)) = mF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))) (h₂ : rF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)) = bF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)))
      (h₃ : bF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)) = mF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)))
      (ηmp : Cell((tripDom (S := S) (G := G.X) (OnBase X).toBase), (OnBase X).X; mX.vcomp (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)), rX.vcomp (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))))
      (ηbp : Cell((tripDom (S := S) (G := G.X) (OnBase X).toBase), (OnBase X).X; bX.vcomp (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)), rX.vcomp aX)),
      FaceCellEquation (A := (OnBase F).X) (B := (OnBase X).X)
          (PA := (groupSchemeActionProduct G.X (OnBase F)).X) (PB := (groupSchemeActionProduct G.X (OnBase X)).X)
          (TA := tripDom (S := S) (G := G.X) (OnBase F).toBase) (TB := tripDom (S := S) (G := G.X) (OnBase X).toBase)
          i.left (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (groupSchemeActionProductMap G.X i).left J mF rF mX rX
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) h₁ cm cr
          (actionProductProjectionCell G i) (actionProductProjectionCell G i) ηmp ∧
      FaceCellEquation (A := (OnBase F).X) (B := (OnBase X).X)
          (PA := (groupSchemeActionProduct G.X (OnBase F)).X) (PB := (groupSchemeActionProduct G.X (OnBase X)).X)
          (TA := tripDom (S := S) (G := G.X) (OnBase F).toBase) (TB := tripDom (S := S) (G := G.X) (OnBase X).toBase)
          i.left (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (groupSchemeActionProductMap G.X i).left J bF rF bX rX
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) aX h₂ cb cr
          (actionProductProjectionCell G i) fix ηbp ∧
      (∀ (V : Scheme.{u}) (x : (tripDom (S := S) (G := G.X) (OnBase X).toBase).toSchPseudofunctor.obj ⟨op V⟩) (b : Over S)
        (β₁ : b ⟶ ((bX.app ⟨op V⟩).toFunctor.obj x).snd.1.base)
        (β₂ : b ⟶ ((rX.app ⟨op V⟩).toFunctor.obj x).snd.1.base)
        (β₃ : b ⟶ ((mX.app ⟨op V⟩).toFunctor.obj x).snd.1.base),
        (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
        (Over.forget S).IsHomLift (𝟙 V) β₃ →
        (yonedaGrp.obj G).map β₃.op
            (sliceExtensionActionGroupPoint X.property.1 X.property.2 V ((mX.app ⟨op V⟩).toFunctor.obj x)) =
          (yonedaGrp.obj G).map β₁.op
              (sliceExtensionActionGroupPoint X.property.1 X.property.2 V ((bX.app ⟨op V⟩).toFunctor.obj x)) *
            (yonedaGrp.obj G).map β₂.op
              (sliceExtensionActionGroupPoint X.property.1 X.property.2 V ((rX.app ⟨op V⟩).toFunctor.obj x))) ∧
      (∀ (V : Scheme.{u}) (x : (tripDom (S := S) (G := G.X) (OnBase F).toBase).toSchPseudofunctor.obj ⟨op V⟩) (b : Over S)
        (β₁ : b ⟶ ((bF.app ⟨op V⟩).toFunctor.obj x).snd.1.base)
        (β₂ : b ⟶ ((rF.app ⟨op V⟩).toFunctor.obj x).snd.1.base)
        (β₃ : b ⟶ ((mF.app ⟨op V⟩).toFunctor.obj x).snd.1.base),
        (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
        (Over.forget S).IsHomLift (𝟙 V) β₃ →
        (yonedaGrp.obj G).map β₃.op
            (sliceExtensionActionGroupPoint F.property.1 F.property.2 V ((mF.app ⟨op V⟩).toFunctor.obj x)) =
          (yonedaGrp.obj G).map β₁.op
              (sliceExtensionActionGroupPoint F.property.1 F.property.2 V ((bF.app ⟨op V⟩).toFunctor.obj x)) *
            (yonedaGrp.obj G).map β₂.op
              (sliceExtensionActionGroupPoint F.property.1 F.property.2 V ((rF.app ⟨op V⟩).toFunctor.obj x))) ∧
      ((∃ ηm : Cell((tripDom (S := S) (G := G.X) (OnBase X).toBase), (OnBase X).X; mX.vcomp aX, bX.vcomp aX),
          FaceCellEquation (A := (OnBase F).X) (B := (OnBase X).X)
              (PA := (groupSchemeActionProduct G.X (OnBase F)).X) (PB := (groupSchemeActionProduct G.X (OnBase X)).X)
              (TA := tripDom (S := S) (G := G.X) (OnBase F).toBase) (TB := tripDom (S := S) (G := G.X) (OnBase X).toBase)
              i.left (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
              (groupSchemeActionProductMap G.X i).left J mF bF mX bX
              aX aX h₃ cm cb
              fix fix ηm) →
        ∃ ηm, IsFixingMulCompatible G i aX hOver fix
          ηm) := by
  have h₁ := (trivialDmStackGroupAction G F).mulWhisker_snd.trans
    (trivialDmStackGroupAction G F).faceDrop_snd.symm
  refine ⟨(trivialDmStackGroupAction G F).mulWhisker,
    (trivialDmStackGroupAction G F).assoc.vcomp
      (trivialDmStackGroupAction G F).actWhisker,
    (trivialDmStackGroupAction G F).faceDrop,
    (trivialDmStackGroupAction G X).mulWhisker,
    coherentActionWhiskerMap G aX hOver,
    (trivialDmStackGroupAction G X).faceDrop,
    tripActionProductMap G i,
    mulProductSquareCell G i,
    actionWhiskerProductSquareCell G i aX hOver fix,
    faceDropProductSquareCell G i,
    h₁.symm, (trivialAction_actWhisker_snd G F).symm,
    (trivialAction_actWhisker_snd G F).trans h₁.symm,
    eqToIso ((trivialDmStackGroupAction G X).mulWhisker_snd.trans
      (trivialDmStackGroupAction G X).faceDrop_snd.symm),
    coherentActionWhiskerMap_sndIso G aX hOver,
    coherentAction_hmr_cell_eq G i,
    coherentAction_hbr_cell_eq G i aX hOver fix,
    fun _ x _ β₁ β₂ β₃ hβ₁ hβ₂ hβ₃ => ?_, fun _ x _ β₁ β₂ β₃ hβ₁ hβ₂ hβ₃ => ?_,
    fun h => h⟩
  · exact actionGroupPoint_mul X _
      (coherentActionWhiskerMap_fstIso G aX hOver) x β₁ β₂ β₃ hβ₁ hβ₂ hβ₃
  · exact actionGroupPoint_mul F _
      (eqToIso (trivialAction_actWhisker_fst G F)) x β₁ β₂ β₃ hβ₁ hβ₂ hβ₃

end HodgeAtoms
