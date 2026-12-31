module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fixing_cell_laws
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.equivariance_cell
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.cells

/-!
# Unit and multiplication cells relative to a fixing cell, for a general trivial action

The statements for any maps `actY`, `prY`, `actX`, `prX` and any translations between them.
-/

public section

open CategoryTheory Opposite HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}
  {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
  {B' : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
    Cat.{w, w'}}

/-- A unit cell of the target for which the fixing cell is compatible with the units: it exists if
the translations have trivial labels on unit points. -/
theorem exists_unit_cell_of_fixingCell
    (α : ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K) ⟶ B')
    {i : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K)) ⟶
      sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
    (e : Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
      sliceExtensionTotalComparison _ ⋙ Pseudofunctor.CoGrothendieck.map
        (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    {W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    {actY prY : W ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp
      ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K))}
    {actX prX : W' ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
    {j : W ⟶ W'} (H : prY ≫ i ≅ j ≫ prX)
    (tY : totalAfter (labelledTotalInclusion _ P.singleObjSection.toFunctor) actY ≅
      totalAfter (labelledTotalInclusion _ P.singleObjSection.toFunctor) prY)
    (tX : totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) actX ≅
      totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) prX)
    (c : prY ≅ actY)
    (hc : ∀ (V : C) (z : W.obj ⟨op V⟩), (labelledTotalForget (Grothendieck.forget
      (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map (fixingArrow tY c V z) = 𝟙 _)
    (cell : actY ≫ i ≅ j ≫ actX)
    (hcell : ∀ (V : C) (z : W.obj ⟨op V⟩), EquivarianceCellIdentityAt α e H tY tX cell V z)
    {uF : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K)) ⟶ W}
    {uX : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B') ⟶ W'}
    (cu : uF ≫ j ≅ i ≫ uX)
    {s : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B') ⟶
      sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')} (ηp : uX ≫ prX ≅ s)
    (hX : ∀ (V : C) (x : (sliceExtension
        (P.singleObjSection.toFunctor.toPseudofunctor.comp B')).obj ⟨op V⟩), ∃ b₀ : Over S,
      HasVerticalLabel (x := pointTotal actX V ((uX.app ⟨op V⟩).toFunctor.obj x))
        (y := pointTotal prX V ((uX.app ⟨op V⟩).toFunctor.obj x)) V (1 : P.obj (op b₀))
        (tX.hom.app ⟨V, (uX.app ⟨op V⟩).toFunctor.obj x⟩))
    (hY : ∀ (V : C) (x : (sliceExtension
        (P.singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K))).obj ⟨op V⟩), ∃ b₀ : Over S,
      HasVerticalLabel (x := pointTotal actY V ((uF.app ⟨op V⟩).toFunctor.obj x))
        (y := pointTotal prY V ((uF.app ⟨op V⟩).toFunctor.obj x)) V (1 : P.obj (op b₀))
        (tY.hom.app ⟨V, (uF.app ⟨op V⟩).toFunctor.obj x⟩)) :
    ∃ ηa : uX ≫ actX ≅ s,
      bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) H cu ≪≫ Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) i ηp =
        bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (fixingCell c cell) cu ≪≫ Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) i ηa := by
  obtain ⟨ηa, hηa⟩ := exists_unit_cell tX ηp hX
  refine ⟨ηa, paste_unit_eq (labelledTotalInclusion B' P.singleObjSection.toFunctor) tX.hom H
    (fixingCell c cell) cu ηp ηa hηa fun V x => ?_⟩
  obtain ⟨b₀, h⟩ := hY V x
  exact fixingCell_comp_of_eq_id α e H tY tX c cell hcell (fixingArrow_eq_id tY c hc h)

private theorem whiskerRight_eqToIso' {B : Type*} [Bicategory B] {a b c : B} {f g : a ⟶ b}
    (h : f = g) (k : b ⟶ c) (h' : f ≫ k = g ≫ k) :
    eqToIso h' = Bicategory.whiskerRightIso (eqToIso h) k := by
  subst h
  ext
  simp

/-- A multiplication cell of the target for which the fixing cell is multiplicative: it exists if
the labels of the translations are multiplicative. -/
private theorem exists_mul_cell_of_fixingCell_aux
    (α : ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K) ⟶ B')
    {i : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K)) ⟶
      sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
    (e : Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
      sliceExtensionTotalComparison _ ⋙ Pseudofunctor.CoGrothendieck.map
        (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    {W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    {actY prY : W ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp
      ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K))}
    {actX prX : W' ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
    {j : W ⟶ W'} (H : prY ≫ i ≅ j ≫ prX)
    (tY : totalAfter (labelledTotalInclusion _ P.singleObjSection.toFunctor) actY ≅
      totalAfter (labelledTotalInclusion _ P.singleObjSection.toFunctor) prY)
    (tX : totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) actX ≅
      totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) prX)
    (c : prY ≅ actY)
    (hc : ∀ (V : C) (z : W.obj ⟨op V⟩), (labelledTotalForget (Grothendieck.forget
      (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map (fixingArrow tY c V z) = 𝟙 _)
    (cell : actY ≫ i ≅ j ≫ actX)
    (hcell : ∀ (V : C) (z : W.obj ⟨op V⟩), EquivarianceCellIdentityAt α e H tY tX cell V z)
    (ptX : ∀ (V : C) (z : W'.obj ⟨op V⟩), P.obj (op (pointTotal prX V z).base))
    (htX : ∀ (V : C) (z : W'.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal actX V z)
      (y := pointTotal prX V z) V (ptX V z) (tX.hom.app ⟨V, z⟩))
    (ptY : ∀ (V : C) (z : W.obj ⟨op V⟩), P.obj (op (pointTotal prY V z).base))
    (htY : ∀ (V : C) (z : W.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal actY V z)
      (y := pointTotal prY V z) V (ptY V z) (tY.hom.app ⟨V, z⟩))
    {Q Q' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    {mF bF rF : Q ⟶ W} {mX bX rX : Q' ⟶ W'} {J : Q ⟶ Q'}
    (cm : mF ≫ j ≅ J ≫ mX) (cb : bF ≫ j ≅ J ≫ bX) (cr : rF ≫ j ≅ J ≫ rX)
    (d₁ : rF ≫ prY ≅ mF ≫ prY) (d₂ : rF ≫ prY ≅ bF ≫ prY) (d₃ : bF ≫ prY ≅ mF ≫ prY)
    (hd : d₃ ≪≫ d₁.symm = d₂.symm)
    (ηmp : mX ≫ prX ≅ rX ≫ prX) (ηbp : bX ≫ prX ≅ rX ≫ actX)
    (hmr : Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₁ i ≪≫ bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) H cm ≪≫
      Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηmp = bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) H cr)
    (hbr : Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₂ i ≪≫ bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) H cb ≪≫
      Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηbp = bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (fixingCell c cell) cr)
    (hmulX : ∀ (V : C) (x : Q'.obj ⟨op V⟩) (b : Over S)
      (β₁ : b ⟶ (pointTotal prX V ((bX.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₂ : b ⟶ (pointTotal prX V ((rX.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₃ : b ⟶ (pointTotal prX V ((mX.app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      P.map β₃.op (ptX V ((mX.app ⟨op V⟩).toFunctor.obj x)) =
        P.map β₁.op (ptX V ((bX.app ⟨op V⟩).toFunctor.obj x)) *
          P.map β₂.op (ptX V ((rX.app ⟨op V⟩).toFunctor.obj x)))
    (hmulY : ∀ (V : C) (x : Q.obj ⟨op V⟩) (b : Over S)
      (β₁ : b ⟶ (pointTotal prY V ((bF.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₂ : b ⟶ (pointTotal prY V ((rF.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₃ : b ⟶ (pointTotal prY V ((mF.app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      P.map β₃.op (ptY V ((mF.app ⟨op V⟩).toFunctor.obj x)) =
        P.map β₁.op (ptY V ((bF.app ⟨op V⟩).toFunctor.obj x)) *
          P.map β₂.op (ptY V ((rF.app ⟨op V⟩).toFunctor.obj x))) :
    ∃ ηm : mX ≫ actX ≅ bX ≫ actX,
      Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₃ i ≪≫ bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (fixingCell c cell) cm ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηm = bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (fixingCell c cell) cb := by
  obtain ⟨ηm, hηm⟩ := exists_mul_cell tX ptX htX ηmp ηbp hmulX
  exact ⟨ηm, paste_mul_eq (labelledTotalInclusion B' P.singleObjSection.toFunctor) tX H
    (fixingCell c cell) cm cb cr (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₁ i)
    (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₂ i) (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₃ i)
    ηmp ηbp ηm hmr hbr hηm fun V x =>
      cellDefect_fixingCell_mul α e H tY tX c cell hcell d₁ d₂ d₃
        (fixingArrow_mul tY c hc ptY htY d₁ d₂ d₃ hd hmulY V x)⟩

private theorem eqToIso_relation {T : Type*} [Category* T] {a b c : T} (h₁ : a = c) (h₂ : a = b)
    (h₃ : b = c) : eqToIso h₃ ≪≫ (eqToIso h₁).symm = (eqToIso h₂).symm := by
  subst h₂ h₃
  ext
  simp

/-- A multiplication cell of the target for which the fixing cell is multiplicative: it exists if
the labels of the translations are multiplicative. -/
theorem exists_mul_cell_of_fixingCell
    (α : ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K) ⟶ B')
    {i : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K)) ⟶
      sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
    (e : Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
      sliceExtensionTotalComparison _ ⋙ Pseudofunctor.CoGrothendieck.map
        (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    {W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    {actY prY : W ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp
      ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K))}
    {actX prX : W' ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
    {j : W ⟶ W'} (H : prY ≫ i ≅ j ≫ prX)
    (tY : totalAfter (labelledTotalInclusion _ P.singleObjSection.toFunctor) actY ≅
      totalAfter (labelledTotalInclusion _ P.singleObjSection.toFunctor) prY)
    (tX : totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) actX ≅
      totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) prX)
    (c : prY ≅ actY)
    (hc : ∀ (V : C) (z : W.obj ⟨op V⟩), (labelledTotalForget (Grothendieck.forget
      (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map (fixingArrow tY c V z) = 𝟙 _)
    (cell : actY ≫ i ≅ j ≫ actX)
    (hcell : ∀ (V : C) (z : W.obj ⟨op V⟩), EquivarianceCellIdentityAt α e H tY tX cell V z)
    (ptX : ∀ (V : C) (z : W'.obj ⟨op V⟩), P.obj (op (pointTotal prX V z).base))
    (htX : ∀ (V : C) (z : W'.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal actX V z)
      (y := pointTotal prX V z) V (ptX V z) (tX.hom.app ⟨V, z⟩))
    (ptY : ∀ (V : C) (z : W.obj ⟨op V⟩), P.obj (op (pointTotal prY V z).base))
    (htY : ∀ (V : C) (z : W.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal actY V z)
      (y := pointTotal prY V z) V (ptY V z) (tY.hom.app ⟨V, z⟩))
    {Q Q' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    {mF bF rF : Q ⟶ W} {mX bX rX : Q' ⟶ W'} {J : Q ⟶ Q'}
    (cm : mF ≫ j ≅ J ≫ mX) (cb : bF ≫ j ≅ J ≫ bX) (cr : rF ≫ j ≅ J ≫ rX)
    (h₁ : rF ≫ prY = mF ≫ prY) (h₂ : rF ≫ prY = bF ≫ prY) (h₃ : bF ≫ prY = mF ≫ prY)
    (ηmp : mX ≫ prX ≅ rX ≫ prX) (ηbp : bX ≫ prX ≅ rX ≫ actX)
    (hmr : eqToIso (congrArg (fun k => k ≫ i) h₁) ≪≫ bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) H cm ≪≫
      Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηmp = bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) H cr)
    (hbr : eqToIso (congrArg (fun k => k ≫ i) h₂) ≪≫ bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) H cb ≪≫
      Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηbp = bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (fixingCell c cell) cr)
    (hmulX : ∀ (V : C) (x : Q'.obj ⟨op V⟩) (b : Over S)
      (β₁ : b ⟶ (pointTotal prX V ((bX.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₂ : b ⟶ (pointTotal prX V ((rX.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₃ : b ⟶ (pointTotal prX V ((mX.app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      P.map β₃.op (ptX V ((mX.app ⟨op V⟩).toFunctor.obj x)) =
        P.map β₁.op (ptX V ((bX.app ⟨op V⟩).toFunctor.obj x)) *
          P.map β₂.op (ptX V ((rX.app ⟨op V⟩).toFunctor.obj x)))
    (hmulY : ∀ (V : C) (x : Q.obj ⟨op V⟩) (b : Over S)
      (β₁ : b ⟶ (pointTotal prY V ((bF.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₂ : b ⟶ (pointTotal prY V ((rF.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₃ : b ⟶ (pointTotal prY V ((mF.app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      P.map β₃.op (ptY V ((mF.app ⟨op V⟩).toFunctor.obj x)) =
        P.map β₁.op (ptY V ((bF.app ⟨op V⟩).toFunctor.obj x)) *
          P.map β₂.op (ptY V ((rF.app ⟨op V⟩).toFunctor.obj x))) :
    ∃ ηm : mX ≫ actX ≅ bX ≫ actX,
      eqToIso (congrArg (fun k => k ≫ i) h₃) ≪≫ bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (fixingCell c cell) cm ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηm = bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (fixingCell c cell) cb := by
  have e₁ := whiskerRight_eqToIso' (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) h₁ i (congrArg (fun k => k ≫ i) h₁)
  have e₂ := whiskerRight_eqToIso' (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) h₂ i (congrArg (fun k => k ≫ i) h₂)
  have e₃ := whiskerRight_eqToIso' (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) h₃ i (congrArg (fun k => k ≫ i) h₃)
  obtain ⟨ηm, h⟩ := exists_mul_cell_of_fixingCell_aux α e H tY tX c hc cell hcell ptX htX ptY htY
    cm cb cr (eqToIso h₁) (eqToIso h₂) (eqToIso h₃) (eqToIso_relation h₁ h₂ h₃) ηmp ηbp
    ((congrArg (fun k => k ≪≫ _) e₁).symm.trans hmr)
    ((congrArg (fun k => k ≪≫ _) e₂).symm.trans hbr) hmulX hmulY
  exact ⟨ηm, (congrArg (fun k => k ≪≫ _) e₃).trans h⟩

end HodgeAtoms
