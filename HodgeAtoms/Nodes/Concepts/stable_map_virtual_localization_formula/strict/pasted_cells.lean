module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fixing_cell_laws

/-!
# The unit and multiplication laws of a fixing cell, read along a map of groups

A fixing cell for a coherent action gives a fixing cell for a second action map that is isomorphic to
the first one. If the translation of the second action is trivial on unit points and
multiplicative, for given unit and multiplication cells, then the second fixing cell is
compatible with them. The points of the group may be restricted along a map `p`.
-/

public section

open CategoryTheory Opposite HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

private theorem whiskerRight_eqToIso_congr {𝔇 : Type*} [Bicategory 𝔇] {a b c : 𝔇} {f g : a ⟶ b}
    (h : f = g) (k : b ⟶ c) (h' : f ≫ k = g ≫ k) :
    eqToIso h' = Bicategory.whiskerRightIso (eqToIso h) k := by
  subst h
  ext
  simp

private theorem eqToIso_triangle {T : Type*} [Category* T] {a b c : T} (h₁ : a = c) (h₂ : a = b)
    (h₃ : b = c) : eqToIso h₃ ≪≫ (eqToIso h₁).symm = (eqToIso h₂).symm := by
  subst h₂ h₃
  ext
  simp

section Restrict

section Bicategory

variable {𝔇 : Type*} [Bicategory 𝔇] {F X W₀ W W' : 𝔇} {i : F ⟶ X} {g : W ⟶ F}
  (p : W₀ ⟶ W) (j : W ⟶ W')

/-- A square cell restricted along `p`. -/
noncomputable abbrev restrictCell {f : W' ⟶ X} (H : g ≫ i ≅ j ≫ f) :
    (p ≫ g) ≫ i ≅ (p ≫ j) ≫ f :=
  Bicategory.associator p g i ≪≫ Bicategory.whiskerLeftIso p H ≪≫
    (Bicategory.associator p j f).symm

/-- A square cell restricted along `p` and followed by a comparison of the action maps. -/
noncomputable abbrev restrictCellThen {f f' : W' ⟶ X} (H : g ≫ i ≅ j ≫ f) (θ : f ≅ f') :
    (p ≫ g) ≫ i ≅ (p ≫ j) ≫ f' :=
  restrictCell p j H ≪≫ Bicategory.whiskerLeftIso (p ≫ j) θ

end Bicategory

variable {C : Type u₁} [Category.{v₁} C]
  {F X W₀ W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
  {i : F ⟶ X} {g : W ⟶ F} (p : W₀ ⟶ W) (j : W ⟶ W')

/-- The restriction of an equality cell is an equality cell. -/
theorem restrictCell_eqToIso {pr : W₀ ⟶ F} {f : W' ⟶ X} (hpr : pr = p ≫ g) (H : g ≫ i = j ≫ f)
    (h : pr ≫ i = (p ≫ j) ≫ f) :
    eqToIso (congrArg (fun k => k ≫ i) hpr) ≪≫ restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j (eqToIso H) = eqToIso h := by
  have comp : ∀ {Y Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {a b : Y ⟶ Z}
      (e : a = b) (V : LocallyDiscrete Cᵒᵖ) (x : Y.obj V),
      ((eqToIso e).hom.as.app V).toNatTrans.app x =
        eqToHom (congrArg (fun k : Y ⟶ Z => (k.app V).toFunctor.obj x) e) := by
    intro Y Z a b e V x
    subst e
    rfl
  subst hpr
  rw [eqToIso_refl, Iso.refl_trans]
  apply Iso.ext
  ext V x
  refine Eq.trans ?_ (comp h V x).symm
  change 𝟙 _ ≫ ((eqToIso H).hom.as.app V).toNatTrans.app ((p.app V).toFunctor.obj x) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  exact comp H V _

end Restrict

section Components

variable {C : Type u₁} [Category.{v₁} C] {S : C}
  {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
  {E : Type*} [Category* E] (I : Pseudofunctor.CoGrothendieck Z ⥤ E)


/-- The component of the cell given by an equality of maps is the image of the arrow given by the
equality of the two objects. -/
theorem cellTotal_eqToIso_apply {Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    {a b : Y ⟶ sliceExtension Z} (h : a = b) (V : C) (x : Y.obj ⟨op V⟩) :
    cellTotal I (eqToIso h) V x = I.map (eqToHom (congrArg (fun k : Y ⟶ sliceExtension Z =>
      (sliceExtensionTotalComparison Z).obj ⟨V, (k.app ⟨op V⟩).toFunctor.obj x⟩) h)) := by
  subst h
  rfl

variable {F W₀ W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
  {i : F ⟶ sliceExtension Z} {g : W ⟶ F} (p : W₀ ⟶ W) (j : W ⟶ W')

theorem cellTotal_restrictCell {f : W' ⟶ sliceExtension Z} (H : g ≫ i ≅ j ≫ f) (V : C)
    (z : W₀.obj ⟨op V⟩) :
    cellTotal I (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H) V z = cellTotal I H V ((p.app ⟨op V⟩).toFunctor.obj z) := by
  refine (cellTotal_trans I _ _ V z).trans ?_
  refine (congrArg₂ (fun k l => k ≫ l) (I.map_id _) ((cellTotal_trans I _ _ V z).trans
    (congrArg₂ (fun k l => k ≫ l) (cellTotal_whiskerLeft I p H V z) (I.map_id _)))).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

theorem cellTotal_restrictCellThen {f f' q : W' ⟶ sliceExtension Z} (H : g ≫ i ≅ j ≫ f)
    (θ : f ≅ f') (t : totalAfter I f ⟶ totalAfter I q) (t' : totalAfter I f' ⟶ totalAfter I q)
    (h : ∀ (V : C) (z : W'.obj ⟨op V⟩), cellTotal I θ V z ≫ t'.app ⟨V, z⟩ = t.app ⟨V, z⟩)
    (V : C) (z : W₀.obj ⟨op V⟩) :
    cellTotal I (restrictCellThen (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H θ) V z ≫
        t'.app ⟨V, ((p ≫ j).app ⟨op V⟩).toFunctor.obj z⟩ =
      cellTotal I H V ((p.app ⟨op V⟩).toFunctor.obj z) ≫
        t.app ⟨V, (j.app ⟨op V⟩).toFunctor.obj ((p.app ⟨op V⟩).toFunctor.obj z)⟩ := by
  refine (congrArg (fun k => k ≫ _) ((cellTotal_trans I _ _ V z).trans
    (congrArg₂ (fun k l => k ≫ l) (cellTotal_restrictCell I p j H V z)
      (cellTotal_whiskerLeft I (p ≫ j) θ V z)))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (fun k => _ ≫ k) ?_)
  exact h V (((p ≫ j).app ⟨op V⟩).toFunctor.obj z)

/-- The defect of a restricted cell is the defect of the cell at the image point. -/
theorem cellDefect_restrictCellThen {f f' q : W' ⟶ sliceExtension Z} (H : g ≫ i ≅ j ≫ f)
    (H₀ : g ≫ i ≅ j ≫ q)
    (θ : f ≅ f') (t : totalAfter I f ≅ totalAfter I q) (t' : totalAfter I f' ≅ totalAfter I q)
    (h : ∀ (V : C) (z : W'.obj ⟨op V⟩), cellTotal I θ V z ≫ t'.hom.app ⟨V, z⟩ = t.hom.app ⟨V, z⟩)
    (V : C) (z : W₀.obj ⟨op V⟩) :
    cellDefect I t' (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H₀) (restrictCellThen (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H θ) V z =
      cellDefect I t H₀ H V ((p.app ⟨op V⟩).toFunctor.obj z) := by
  have hs : cellTotal I (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H₀).symm V z =
      cellTotal I H₀.symm V ((p.app ⟨op V⟩).toFunctor.obj z) := by
    have h₁ := cellTotal_symm_comp I (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H₀) V z
    have h₂ := cellTotal_comp_symm I H₀ V ((p.app ⟨op V⟩).toFunctor.obj z)
    have h₀ := cellTotal_restrictCell I p j H₀ V z
    refine (Category.comp_id _).symm.trans ((congrArg (fun k => _ ≫ k) h₂.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ _) ?_).trans
      (Category.id_comp _))
    exact (congrArg (fun k => _ ≫ k) h₀.symm).trans h₁
  exact congrArg₂ (fun k l => k ≫ l) (cellTotal_restrictCellThen I p j H θ t.hom t'.hom h V z) hs

/-- The multiplication law of a restricted cell, reduced to an equality of defects at the image
points. -/
theorem paste_mul_restrictCell [I.Faithful] {act act' pr : W' ⟶ sliceExtension Z}
    (H₀ : g ≫ i ≅ j ≫ pr) (H : g ≫ i ≅ j ≫ act) (θ : act ≅ act')
    (t : totalAfter I act ≅ totalAfter I pr) (t' : totalAfter I act' ≅ totalAfter I pr)
    (h : ∀ (V : C) (z : W'.obj ⟨op V⟩), cellTotal I θ V z ≫ t'.hom.app ⟨V, z⟩ = t.hom.app ⟨V, z⟩)
    {Q Q' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    {mF bF rF : Q ⟶ W₀} {mX bX rX : Q' ⟶ W'} {J : Q ⟶ Q'}
    (cm : mF ≫ (p ≫ j) ≅ J ≫ mX) (cb : bF ≫ (p ≫ j) ≅ J ≫ bX) (cr : rF ≫ (p ≫ j) ≅ J ≫ rX)
    (ε₁ : (rF ≫ (p ≫ g)) ≫ i ≅ (mF ≫ (p ≫ g)) ≫ i)
    (ε₂ : (rF ≫ (p ≫ g)) ≫ i ≅ (bF ≫ (p ≫ g)) ≫ i)
    (ε₃ : (bF ≫ (p ≫ g)) ≫ i ≅ (mF ≫ (p ≫ g)) ≫ i)
    (ηmp : mX ≫ pr ≅ rX ≫ pr) (ηbp : bX ≫ pr ≅ rX ≫ act') (ηma : mX ≫ act' ≅ bX ≫ act')
    (hmr : ε₁ ≪≫ bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'})
          (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H₀) cm ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηmp =
      bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H₀) cr)
    (hbr : ε₂ ≪≫ bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'})
          (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H₀) cb ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηbp =
      bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCellThen (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H θ) cr)
    (hη : ∀ (V : C) (x : Q'.obj ⟨op V⟩),
      cellTotal I ηma V x ≫ t'.hom.app ⟨V, (bX.app ⟨op V⟩).toFunctor.obj x⟩ ≫
          cellTotal I ηbp V x ≫ t'.hom.app ⟨V, (rX.app ⟨op V⟩).toFunctor.obj x⟩ =
        t'.hom.app ⟨V, (mX.app ⟨op V⟩).toFunctor.obj x⟩ ≫ cellTotal I ηmp V x)
    (hρ : ∀ (V : C) (x : Q.obj ⟨op V⟩),
      cellTotal I ε₃ V x ≫
          cellDefect I t H₀ H V ((p.app ⟨op V⟩).toFunctor.obj ((mF.app ⟨op V⟩).toFunctor.obj x)) ≫
          cellTotal I ε₁.symm V x =
        cellDefect I t H₀ H V ((p.app ⟨op V⟩).toFunctor.obj ((bF.app ⟨op V⟩).toFunctor.obj x)) ≫
          cellTotal I ε₂.symm V x ≫
          cellDefect I t H₀ H V
            ((p.app ⟨op V⟩).toFunctor.obj ((rF.app ⟨op V⟩).toFunctor.obj x))) :
    ε₃ ≪≫ bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'})
          (restrictCellThen (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H θ) cm ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηma =
      bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCellThen (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H θ) cb := by
  refine paste_mul_eq I t' (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H₀)
    (restrictCellThen (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H θ) cm cb cr ε₁ ε₂ ε₃ ηmp ηbp ηma hmr hbr hη
    fun V x => ?_
  have hD := cellDefect_restrictCellThen I p j H H₀ θ t t' h V
  refine (congrArg (fun k => _ ≫ k ≫ _) (hD _)).trans ((hρ V x).trans ?_)
  exact (congrArg₂ (fun k l => k ≫ _ ≫ l) (hD _) (hD _)).symm

end Components

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}
  {B B' : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
    Cat.{w, w'}} (α : B ⟶ B')
  {i : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B) ⟶
    sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
  (e : Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
    sliceExtensionTotalComparison _ ⋙ Pseudofunctor.CoGrothendieck.map
      (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
  {W₀ W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
  {actY prY : W ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B)}
  {actX actS prX : W' ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
  (p : W₀ ⟶ W) {j : W ⟶ W'} (H : prY ≫ i ≅ j ≫ prX)
  (tY : totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) actY ≅
    totalAfter (labelledTotalInclusion B P.singleObjSection.toFunctor) prY)
  (tX : totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) actX ≅
    totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) prX)
  (c : prY ≅ actY) (cell : actY ≫ i ≅ j ≫ actX)
  (hcell : ∀ (V : C) (z : W.obj ⟨op V⟩),
      cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) cell V z ≫
          tX.hom.app ⟨V, (j.app ⟨op V⟩).toFunctor.obj z⟩ =
        equivarianceComposite α e H tY V z)
  (θ : actX ≅ actS)
  (tS : totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) actS ≅
    totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) prX)
  (hθ : ∀ (V : C) (z : W'.obj ⟨op V⟩),
      cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) θ V z ≫
        tS.hom.app ⟨V, z⟩ = tX.hom.app ⟨V, z⟩)


include hcell hθ

/-- The restricted fixing cell for the second action map is compatible with the units if the
automorphisms of the source are trivial at unit points and the unit cell of the target is the
translation there. -/
theorem restrictedFixing_unit
    {uF : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B) ⟶ W₀}
    {uX : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B') ⟶ W'}
    (cu : uF ≫ (p ≫ j) ≅ i ≫ uX)
    {s : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B') ⟶
      sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
    (ηp : uX ≫ prX ≅ s) (ηa : uX ≫ actS ≅ s)
    (hη : ∀ (V : C) x, cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) ηa V x =
      tS.hom.app ⟨V, (uX.app ⟨op V⟩).toFunctor.obj x⟩ ≫
        cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) ηp V x)
    (hF : ∀ (V : C) x, fixingArrow tY c V
      ((p.app ⟨op V⟩).toFunctor.obj ((uF.app ⟨op V⟩).toFunctor.obj x)) = 𝟙 _) :
    bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H) cu ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) i ηp =
      bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCellThen (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j (fixingCell c cell) θ) cu ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) i ηa := by
  refine paste_unit_eq (labelledTotalInclusion B' P.singleObjSection.toFunctor) tS.hom
    (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H) (restrictCellThen (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j (fixingCell c cell) θ) cu ηp ηa hη fun V x => ?_
  refine (cellTotal_restrictCellThen (labelledTotalInclusion B' P.singleObjSection.toFunctor) p j
    (fixingCell c cell) θ tX.hom tS.hom hθ V _).trans ?_
  refine (fixingCell_comp_of_eq_id α e H tY tX c cell hcell (hF V x)).trans ?_
  exact (cellTotal_restrictCell (labelledTotalInclusion B' P.singleObjSection.toFunctor) p j H
    V _).symm

omit hθ in
/-- The defects of the fixing cell multiply if the automorphisms of the source do. -/
private theorem fixingDefect_mul {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    {mF bF rF : Q ⟶ W₀}
    (d₁ : rF ≫ (p ≫ prY) ≅ mF ≫ (p ≫ prY)) (d₂ : rF ≫ (p ≫ prY) ≅ bF ≫ (p ≫ prY))
    (d₃ : bF ≫ (p ≫ prY) ≅ mF ≫ (p ≫ prY)) (V : C) (x : Q.obj ⟨op V⟩)
    (hF' : cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) d₃ V x ≫
          fixingArrow tY c V ((p.app ⟨op V⟩).toFunctor.obj ((mF.app ⟨op V⟩).toFunctor.obj x)) ≫
          cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) d₁.symm V x =
        fixingArrow tY c V ((p.app ⟨op V⟩).toFunctor.obj ((bF.app ⟨op V⟩).toFunctor.obj x)) ≫
          cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) d₂.symm V x ≫
          fixingArrow tY c V
            ((p.app ⟨op V⟩).toFunctor.obj ((rF.app ⟨op V⟩).toFunctor.obj x))) :
    cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor)
          (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₃ i) V x ≫
        cellDefect (labelledTotalInclusion B' P.singleObjSection.toFunctor) tX H (fixingCell c cell)
          V ((p.app ⟨op V⟩).toFunctor.obj ((mF.app ⟨op V⟩).toFunctor.obj x)) ≫
        cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor)
          (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₁ i).symm V x =
      cellDefect (labelledTotalInclusion B' P.singleObjSection.toFunctor) tX H (fixingCell c cell)
          V ((p.app ⟨op V⟩).toFunctor.obj ((bF.app ⟨op V⟩).toFunctor.obj x)) ≫
        cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor)
          (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₂ i).symm V x ≫
        cellDefect (labelledTotalInclusion B' P.singleObjSection.toFunctor) tX H (fixingCell c cell)
          V ((p.app ⟨op V⟩).toFunctor.obj ((rF.app ⟨op V⟩).toFunctor.obj x)) := by
  have hC := cellDefect_fixingCell α e H tY tX c cell hcell V
  refine (congrArg₂ (fun k l => k ≫ l) (cellTotal_whiskerRight_eq_conjugateArrow α e d₃ V x)
    (congrArg₂ (fun k l => k ≫ l) (hC _)
      (cellTotal_whiskerRight_eq_conjugateArrow α e d₁.symm V x))).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun k l => k ≫ l) (hC _)
    (congrArg₂ (fun k l => k ≫ l) (cellTotal_whiskerRight_eq_conjugateArrow α e d₂.symm V x)
      (hC _))).symm
  exact conjugateArrow_square α e hF'

/-- The restricted fixing cell for the second action map is multiplicative if the automorphisms of
the source are, and if the multiplication cell of the target is compatible with the
translations. -/
theorem restrictedFixing_mul {Q Q' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    {mF bF rF : Q ⟶ W₀} {mX bX rX : Q' ⟶ W'} {J : Q ⟶ Q'}
    (cm : mF ≫ (p ≫ j) ≅ J ≫ mX) (cb : bF ≫ (p ≫ j) ≅ J ≫ bX) (cr : rF ≫ (p ≫ j) ≅ J ≫ rX)
    (d₁ : rF ≫ (p ≫ prY) ≅ mF ≫ (p ≫ prY)) (d₂ : rF ≫ (p ≫ prY) ≅ bF ≫ (p ≫ prY))
    (d₃ : bF ≫ (p ≫ prY) ≅ mF ≫ (p ≫ prY))
    (ηmp : mX ≫ prX ≅ rX ≫ prX) (ηbp : bX ≫ prX ≅ rX ≫ actS) (ηma : mX ≫ actS ≅ bX ≫ actS)
    (hmr : Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₁ i ≪≫
        bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H) cm ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηmp =
      bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H) cr)
    (hbr : Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₂ i ≪≫
        bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H) cb ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηbp =
      bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCellThen (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j (fixingCell c cell) θ) cr)
    (hη : ∀ (V : C) (x : Q'.obj ⟨op V⟩),
      cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) ηma V x ≫
          tS.hom.app ⟨V, (bX.app ⟨op V⟩).toFunctor.obj x⟩ ≫
          cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) ηbp V x ≫
          tS.hom.app ⟨V, (rX.app ⟨op V⟩).toFunctor.obj x⟩ =
        tS.hom.app ⟨V, (mX.app ⟨op V⟩).toFunctor.obj x⟩ ≫
          cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) ηmp V x)
    (hF : ∀ (V : C) (x : Q.obj ⟨op V⟩),
      cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) d₃ V x ≫
          fixingArrow tY c V ((p.app ⟨op V⟩).toFunctor.obj ((mF.app ⟨op V⟩).toFunctor.obj x)) ≫
          cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) d₁.symm V x =
        fixingArrow tY c V ((p.app ⟨op V⟩).toFunctor.obj ((bF.app ⟨op V⟩).toFunctor.obj x)) ≫
          cellTotal (labelledTotalInclusion B P.singleObjSection.toFunctor) d₂.symm V x ≫
          fixingArrow tY c V
            ((p.app ⟨op V⟩).toFunctor.obj ((rF.app ⟨op V⟩).toFunctor.obj x))) :
    Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₃ i ≪≫
        bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCellThen (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j (fixingCell c cell) θ) cm ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηma =
      bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCellThen (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j (fixingCell c cell) θ) cb := by
  exact paste_mul_restrictCell (labelledTotalInclusion B' P.singleObjSection.toFunctor) p j H
    (fixingCell c cell) θ tX tS hθ cm cb cr
    (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₁ i)
    (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₂ i)
    (Bicategory.whiskerRightIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) d₃ i)
    ηmp ηbp ηma hmr hbr hη
    fun V x => fixingDefect_mul α e p H tY tX c cell hcell d₁ d₂ d₃ V x (hF V x)

end HodgeAtoms

namespace HodgeAtoms

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section Trivial

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}
  {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}


variable {W₀ W Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
  {actY prY : W ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K))}
  (p : W₀ ⟶ W)
  (tY : totalAfter (labelledTotalInclusion _ P.singleObjSection.toFunctor) actY ≅
    totalAfter (labelledTotalInclusion _ P.singleObjSection.toFunctor) prY)
  (c : prY ≅ actY)
  (hc : ∀ (V : C) (z : W.obj ⟨op V⟩), (labelledTotalForget (Grothendieck.forget
    (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map (fixingArrow tY c V z) = 𝟙 _)

/-- An isomorphism between composites with `p ≫ prY`, read between composites with `prY`. -/
private noncomputable abbrev rebracket {a b : Q ⟶ W₀} (d : a ≫ (p ≫ prY) ≅ b ≫ (p ≫ prY)) :
    (a ≫ p) ≫ prY ≅ (b ≫ p) ≫ prY :=
  Bicategory.associator (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) a p prY ≪≫ d ≪≫ (Bicategory.associator (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) b p prY).symm

private theorem cellTotal_rebracket {a b : Q ⟶ W₀} (d : a ≫ (p ≫ prY) ≅ b ≫ (p ≫ prY)) (V : C)
    (x : Q.obj ⟨op V⟩) :
    cellTotal (labelledTotalInclusion _ P.singleObjSection.toFunctor) (rebracket p d) V x =
      cellTotal (labelledTotalInclusion _ P.singleObjSection.toFunctor) d V x := by
  let I := labelledTotalInclusion ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K) P.singleObjSection.toFunctor
  refine (cellTotal_trans I _ _ V x).trans ((congrArg₂ (fun k l => k ≫ l) (I.map_id _)
    ((cellTotal_trans I _ _ V x).trans (congrArg (fun k => _ ≫ k) (I.map_id _)))).trans ?_)
  exact (Category.id_comp _).trans (Category.comp_id _)

include hc in
/-- The automorphisms of a trivial action are multiplicative at the images of points under `p`. -/
theorem fixingArrow_mul_restrict
    (pt : ∀ (V : C) (z : W.obj ⟨op V⟩), P.obj (op (pointTotal prY V z).base))
    (ht : ∀ (V : C) (z : W.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal actY V z)
      (y := pointTotal prY V z) V (pt V z) (tY.hom.app ⟨V, z⟩))
    {mF bF rF : Q ⟶ W₀} (d₁ : rF ≫ (p ≫ prY) ≅ mF ≫ (p ≫ prY))
    (d₂ : rF ≫ (p ≫ prY) ≅ bF ≫ (p ≫ prY)) (d₃ : bF ≫ (p ≫ prY) ≅ mF ≫ (p ≫ prY))
    (hd : d₃ ≪≫ d₁.symm = d₂.symm)
    (hmul : ∀ (V : C) (x : Q.obj ⟨op V⟩) (b : Over S)
      (β₁ : b ⟶ (pointTotal prY V (((bF ≫ p).app ⟨op V⟩).toFunctor.obj x)).base)
      (β₂ : b ⟶ (pointTotal prY V (((rF ≫ p).app ⟨op V⟩).toFunctor.obj x)).base)
      (β₃ : b ⟶ (pointTotal prY V (((mF ≫ p).app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      P.map β₃.op (pt V (((mF ≫ p).app ⟨op V⟩).toFunctor.obj x)) =
        P.map β₁.op (pt V (((bF ≫ p).app ⟨op V⟩).toFunctor.obj x)) *
          P.map β₂.op (pt V (((rF ≫ p).app ⟨op V⟩).toFunctor.obj x)))
    (V : C) (x : Q.obj ⟨op V⟩) :
    cellTotal (labelledTotalInclusion _ P.singleObjSection.toFunctor) d₃ V x ≫
        fixingArrow tY c V ((p.app ⟨op V⟩).toFunctor.obj ((mF.app ⟨op V⟩).toFunctor.obj x)) ≫
        cellTotal (labelledTotalInclusion _ P.singleObjSection.toFunctor) d₁.symm V x =
      fixingArrow tY c V ((p.app ⟨op V⟩).toFunctor.obj ((bF.app ⟨op V⟩).toFunctor.obj x)) ≫
        cellTotal (labelledTotalInclusion _ P.singleObjSection.toFunctor) d₂.symm V x ≫
        fixingArrow tY c V
          ((p.app ⟨op V⟩).toFunctor.obj ((rF.app ⟨op V⟩).toFunctor.obj x)) := by
  have hs : ∀ {a b : Q ⟶ W₀} (d : a ≫ (p ≫ prY) ≅ b ≫ (p ≫ prY)),
      (rebracket p d).symm = rebracket p d.symm := by
    intro a b d
    ext1
    exact Category.assoc _ _ _
  have hd' : rebracket p d₃ ≪≫ (rebracket p d₁).symm = (rebracket p d₂).symm := by
    rw [hs, hs, ← hd]
    ext1
    simp only [rebracket, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  have h := fixingArrow_mul tY c hc pt ht (mF := mF ≫ p) (bF := bF ≫ p) (rF := rF ≫ p)
    (rebracket p d₁) (rebracket p d₂) (rebracket p d₃) hd' hmul V x
  rw [hs, hs] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg₂ (fun k l => k ≫ _ ≫ l) (cellTotal_rebracket p d₃ V x).symm
      (cellTotal_rebracket p d₁.symm V x).symm
  · exact congrArg (fun k => _ ≫ k ≫ _) (cellTotal_rebracket p d₂.symm V x)

end Trivial

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}
  {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
  {B' : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
    Cat.{w, w'}}


variable (α : ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K) ⟶ B')
  {i : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K)) ⟶
    sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
  (e : Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
    sliceExtensionTotalComparison _ ⋙ Pseudofunctor.CoGrothendieck.map
      (P.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
  {W₀ W W' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
  {actY prY : W ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K))}
  {actX actS prX : W' ⟶ sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
  (p : W₀ ⟶ W) {j : W ⟶ W'} (H : prY ≫ i ≅ j ≫ prX)
  (tY : totalAfter (labelledTotalInclusion _ P.singleObjSection.toFunctor) actY ≅
    totalAfter (labelledTotalInclusion _ P.singleObjSection.toFunctor) prY)
  (tX : totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) actX ≅
    totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) prX)
  (c : prY ≅ actY)
  (hc : ∀ (V : C) (z : W.obj ⟨op V⟩), (labelledTotalForget (Grothendieck.forget
    (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map (fixingArrow tY c V z) = 𝟙 _)
  (cell : actY ≫ i ≅ j ≫ actX)
  (hcell : ∀ (V : C) (z : W.obj ⟨op V⟩), EquivarianceCellIdentityAt α e H tY tX cell V z)
  (θ : actX ≅ actS)
  (tS : totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) actS ≅
    totalAfter (labelledTotalInclusion B' P.singleObjSection.toFunctor) prX)
  (hθ : ∀ (V : C) (z : W'.obj ⟨op V⟩),
      cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) θ V z ≫
        tS.hom.app ⟨V, z⟩ = tX.hom.app ⟨V, z⟩)

include hc hcell hθ

/-- The unit law of the restricted fixing cell for a trivial action on the source, if the labels are
trivial at unit points. -/
theorem restrictedFixing_unit_of_label
    {uF : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K)) ⟶ W₀}
    {uX : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B') ⟶ W'}
    (cu : uF ≫ (p ≫ j) ≅ i ≫ uX)
    {s : sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B') ⟶
      sliceExtension (P.singleObjSection.toFunctor.toPseudofunctor.comp B')}
    (ηp : uX ≫ prX ≅ s) (ηa : uX ≫ actS ≅ s)
    (hη : ∀ (V : C) x, cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) ηa V x =
      tS.hom.app ⟨V, (uX.app ⟨op V⟩).toFunctor.obj x⟩ ≫
        cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) ηp V x)
    (hY : ∀ (V : C) x, ∃ b₀ : Over S,
      HasVerticalLabel (x := pointTotal actY V (((uF ≫ p).app ⟨op V⟩).toFunctor.obj x))
        (y := pointTotal prY V (((uF ≫ p).app ⟨op V⟩).toFunctor.obj x)) V (1 : P.obj (op b₀))
        (tY.hom.app ⟨V, ((uF ≫ p).app ⟨op V⟩).toFunctor.obj x⟩)) :
    bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H) cu ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) i ηp =
      bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCellThen (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j (fixingCell c cell) θ) cu ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) i ηa :=
  restrictedFixing_unit α e p H tY tX c cell hcell θ tS hθ cu ηp ηa hη fun V x => by
    obtain ⟨b₀, h⟩ := hY V x
    exact fixingArrow_eq_id tY c hc h

/-- The multiplication law of the restricted fixing cell for a trivial action on the source, if the
labels are multiplicative. -/
theorem restrictedFixing_mul_of_label
    (ptY : ∀ (V : C) (z : W.obj ⟨op V⟩), P.obj (op (pointTotal prY V z).base))
    (htY : ∀ (V : C) (z : W.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal actY V z)
      (y := pointTotal prY V z) V (ptY V z) (tY.hom.app ⟨V, z⟩))
    {Q Q' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}}
    {mF bF rF : Q ⟶ W₀} {mX bX rX : Q' ⟶ W'} {J : Q ⟶ Q'}
    (cm : mF ≫ (p ≫ j) ≅ J ≫ mX) (cb : bF ≫ (p ≫ j) ≅ J ≫ bX) (cr : rF ≫ (p ≫ j) ≅ J ≫ rX)
    (h₁ : rF ≫ (p ≫ prY) = mF ≫ (p ≫ prY)) (h₂ : rF ≫ (p ≫ prY) = bF ≫ (p ≫ prY))
    (h₃ : bF ≫ (p ≫ prY) = mF ≫ (p ≫ prY))
    (ηmp : mX ≫ prX ≅ rX ≫ prX) (ηbp : bX ≫ prX ≅ rX ≫ actS) (ηma : mX ≫ actS ≅ bX ≫ actS)
    (hmr : eqToIso (congrArg (fun k => k ≫ i) h₁) ≪≫
        bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H) cm ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηmp =
      bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H) cr)
    (hbr : eqToIso (congrArg (fun k => k ≫ i) h₂) ≪≫
        bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCell (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j H) cb ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηbp =
      bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCellThen (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j (fixingCell c cell) θ) cr)
    (hη : ∀ (V : C) (x : Q'.obj ⟨op V⟩),
      cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) ηma V x ≫
          tS.hom.app ⟨V, (bX.app ⟨op V⟩).toFunctor.obj x⟩ ≫
          cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) ηbp V x ≫
          tS.hom.app ⟨V, (rX.app ⟨op V⟩).toFunctor.obj x⟩ =
        tS.hom.app ⟨V, (mX.app ⟨op V⟩).toFunctor.obj x⟩ ≫
          cellTotal (labelledTotalInclusion B' P.singleObjSection.toFunctor) ηmp V x)
    (hmul : ∀ (V : C) (x : Q.obj ⟨op V⟩) (b : Over S)
      (β₁ : b ⟶ (pointTotal prY V (((bF ≫ p).app ⟨op V⟩).toFunctor.obj x)).base)
      (β₂ : b ⟶ (pointTotal prY V (((rF ≫ p).app ⟨op V⟩).toFunctor.obj x)).base)
      (β₃ : b ⟶ (pointTotal prY V (((mF ≫ p).app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      P.map β₃.op (ptY V (((mF ≫ p).app ⟨op V⟩).toFunctor.obj x)) =
        P.map β₁.op (ptY V (((bF ≫ p).app ⟨op V⟩).toFunctor.obj x)) *
          P.map β₂.op (ptY V (((rF ≫ p).app ⟨op V⟩).toFunctor.obj x))) :
    eqToIso (congrArg (fun k => k ≫ i) h₃) ≪≫
        bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCellThen (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j (fixingCell c cell) θ) cm ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) J ηma =
      bicategoryPaste (B := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) (restrictCellThen (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) p j (fixingCell c cell) θ) cb := by
  have e₁ := whiskerRight_eqToIso_congr (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) h₁ i (congrArg (fun k => k ≫ i) h₁)
  have e₂ := whiskerRight_eqToIso_congr (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) h₂ i (congrArg (fun k => k ≫ i) h₂)
  have e₃ := whiskerRight_eqToIso_congr (𝔇 := LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}) h₃ i (congrArg (fun k => k ≫ i) h₃)
  refine (congrArg (fun k => k ≪≫ _) e₃).trans ?_
  exact restrictedFixing_mul α e p H tY tX c cell hcell θ tS hθ cm cb cr (eqToIso h₁) (eqToIso h₂)
    (eqToIso h₃) ηmp ηbp ηma ((congrArg (fun k => k ≪≫ _) e₁).symm.trans hmr)
    ((congrArg (fun k => k ≪≫ _) e₂).symm.trans hbr) hη
    (fixingArrow_mul_restrict p tY c hc ptY htY (eqToIso h₁) (eqToIso h₂) (eqToIso h₃)
      (eqToIso_triangle h₁ h₂ h₃) hmul)

end HodgeAtoms
