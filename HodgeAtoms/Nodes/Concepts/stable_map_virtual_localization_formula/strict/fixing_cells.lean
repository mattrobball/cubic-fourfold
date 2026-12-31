module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.comparison_data
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.pasted_cells
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.coherent_cells
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_laws
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.cells

/-!
# Coherent cells from the restricted fixing cell

The stacks and the maps of action groupoids are arbitrary here. The source and the target are only
equal to extensions of stacks on the slice, and each map to or from them is given twice, as a map of
stacks and as a map of extensions. So the two forms are compared once, in the proof.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
attribute [local instance] Pseudofunctor.StrongTrans.homCategory

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

local notation "J" T:max => (yonedaGrp.obj T).singleObjSection.toFunctor
local notation "Trv[" T "," K "]" =>
  ((Grothendieck.forget (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
    MonCat.toCat)).toPseudofunctor.comp K)

variable {S : Scheme.{u}} {T : Grp (Over S)}

/-- Coherent cells from the unit law and the law of the third face, when the cell of the projections
and the cell of the actions are restricted along a map `p` over which the source is strict. -/
theorem exists_restricted_coherentActionCells {F X GF TF TX TTF TTX : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {p : StackInGroupoids.Hom GF TF} {j : StackInGroupoids.Hom TF TX}
    {prY : StackInGroupoids.Hom TF F} {prX aX act : StackInGroupoids.Hom TX X}
    {pr smul : StackInGroupoids.Hom GF F} (H : prY.vcomp i = j.vcomp prX)
    (fix : Cell(TF, X; prY.vcomp i, j.vcomp aX)) (θ : Cell(TX, X; aX, act))
    (hpr : pr = p.vcomp prY) (hsm : smul = p.vcomp prY)
    (hs : pr.vcomp i = (p.vcomp j).vcomp prX)
    {hh : StackInGroupoids.Hom TTF TTX} {uF : StackInGroupoids.Hom F GF}
    {uX : StackInGroupoids.Hom X TX}
    {d₀ d₁ d₂ : StackInGroupoids.Hom TTX TX} {e₀ e₁ e₂ : StackInGroupoids.Hom TTF GF}
    (yu : uF.vcomp (p.vcomp j) = i.vcomp uX) (y₀ : e₀.vcomp (p.vcomp j) = hh.vcomp d₀)
    (y₁ : e₁.vcomp (p.vcomp j) = hh.vcomp d₁)
    (Hp : uX.vcomp prX = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (Ha : uX.vcomp act = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (Ep : uF.vcomp pr = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (Ea : uF.vcomp smul = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (H₀₁ : d₁.vcomp prX = d₀.vcomp prX) (H₀₂ : d₀.vcomp act = d₂.vcomp prX)
    (H₂₁ : d₂.vcomp act = d₁.vcomp act)
    (E₀₁ : e₁.vcomp pr = e₀.vcomp pr) (E₀₂ : e₀.vcomp smul = e₂.vcomp pr)
    (E₂₁ : e₂.vcomp smul = e₁.vcomp smul)
    (lift : ∀ k : Cell(TTF, X; (e₂.vcomp pr).vcomp i, hh.vcomp (d₂.vcomp prX)),
      ∃ d : Cell(TTF, TX; e₂.vcomp (p.vcomp j), hh.vcomp d₂), pasteSquareCells (eqc hs) d = k)
    (U : pasteSquareCells (eqc (congrArg (fun k => k.vcomp i) hpr) ≪≫
        restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j (eqc H)) (eqc yu) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (eqc Hp) =
      eqc (congrArg (fun k => k.vcomp i) (Ep.trans Ea.symm)) ≪≫
        pasteSquareCells (eqc (congrArg (fun k => k.vcomp i) hsm) ≪≫
        restrictCellThen (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j fix θ) (eqc yu) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (eqc Ha))
    (M : ∀ c₂ : Cell(TTF, TX; e₂.vcomp (p.vcomp j), hh.vcomp d₂),
      pasteSquareCells (eqc (congrArg (fun k => k.vcomp i) hpr) ≪≫
        restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j (eqc H)) (eqc y₁) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh (eqc H₀₁) =
        eqc (congrArg (fun k => k.vcomp i) E₀₁) ≪≫
          pasteSquareCells (eqc (congrArg (fun k => k.vcomp i) hpr) ≪≫
        restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j (eqc H)) (eqc y₀) →
      pasteSquareCells (eqc (congrArg (fun k => k.vcomp i) hsm) ≪≫
        restrictCellThen (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j fix θ) (eqc y₀) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh (eqc H₀₂) =
        eqc (congrArg (fun k => k.vcomp i) E₀₂) ≪≫
          pasteSquareCells (eqc (congrArg (fun k => k.vcomp i) hpr) ≪≫
        restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j (eqc H)) c₂ →
      pasteSquareCells (eqc (congrArg (fun k => k.vcomp i) hsm) ≪≫
        restrictCellThen (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j fix θ) c₂ ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) hh (eqc H₂₁) =
        eqc (congrArg (fun k => k.vcomp i) E₂₁) ≪≫
          pasteSquareCells (eqc (congrArg (fun k => k.vcomp i) hsm) ≪≫
        restrictCellThen (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j fix θ) (eqc y₁)) :
    ∃ hh cu c₀ c₁ c₂ Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁,
      CoherentActionCells (i := i) (h := p.vcomp j) (hh := hh) (p := prX) (a := act) (p' := pr)
        (a' := smul) (uF := uF) (uX := uX) (d₀ := d₀) (d₁ := d₁) (d₂ := d₂) (e₀ := e₀) (e₁ := e₁)
        (e₂ := e₂) (eqc (congrArg (fun k => k.vcomp i) hpr) ≪≫
        restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j (eqc H))
        (eqc (congrArg (fun k => k.vcomp i) hsm) ≪≫
        restrictCellThen (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j fix θ)
        cu c₀ c₁ c₂ Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁ := by
  have hb : (eqc (congrArg (fun k => k.vcomp i) hpr) ≪≫
        restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j (eqc H)) = eqc hs :=
    restrictCell_eqToIso.{0, 0} p j hpr H hs
  rw [hb] at U ⊢
  obtain ⟨c₂, h⟩ := exists_coherentActionCells hs _ yu y₀ y₁ Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁
    lift U fun c₂ h₁ h₂ => by
      rw [← hb] at h₁ h₂
      exact M c₂ h₁ h₂
  exact ⟨hh, _, _, _, c₂, _, _, _, _, _, _, _, _, _, _, h⟩

/-- Let the action map `aX` on the target be compared with a strict action, and let the projection
and the action on the source be compared by identities. If the maps of action groupoids commute with
the projections, the units and the first two faces, and the group points satisfy the unit and
multiplication laws, then the restricted fixing cell is part of coherent cells. A name with index
zero is the same map read between extensions from the slice. -/
theorem exists_fixing_coherentActionCells
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hA : A = Trv[T,K]) (Φ : LabelledTotal A ⥤ LabelledTotal K)
    (hΦ : HEq Φ (labelledTotalForget (Grothendieck.forget (yonedaGrp.obj T ⋙
      forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K)) (α : A ⟶ B)
    {F X GF TF TX TTF TTX : StackInGroupoids.{u}}
    (hF : F.toSchPseudofunctor = sliceExtension ((J T).toPseudofunctor.comp A))
    (hX : X.toSchPseudofunctor = sliceExtension ((J T).toPseudofunctor.comp B))
    {p : StackInGroupoids.Hom GF TF} {j : StackInGroupoids.Hom TF TX}
    {i₀ : sliceExtension ((J T).toPseudofunctor.comp A) ⟶
      sliceExtension ((J T).toPseudofunctor.comp B)}
    {prY₀ aF₀ : TF.toSchPseudofunctor ⟶ sliceExtension ((J T).toPseudofunctor.comp A)}
    {prX₀ aX₀ aS₀ : TX.toSchPseudofunctor ⟶ sliceExtension ((J T).toPseudofunctor.comp B)}
    {uF₀ : sliceExtension ((J T).toPseudofunctor.comp A) ⟶ GF.toSchPseudofunctor}
    {uX₀ : sliceExtension ((J T).toPseudofunctor.comp B) ⟶ TX.toSchPseudofunctor}
    {i : StackInGroupoids.Hom F X} (hi : HEq i i₀)
    {prY : StackInGroupoids.Hom TF F} (hprY : HEq prY prY₀)
    {prX aX act : StackInGroupoids.Hom TX X} (hprX : HEq prX prX₀) (haX : HEq aX aX₀)
    (hS : HEq act aS₀)
    {uF : StackInGroupoids.Hom F GF} (huF : HEq uF uF₀)
    {uX : StackInGroupoids.Hom X TX} (huX : HEq uX uX₀)
    (H₀ : prY₀ ≫ i₀ = j ≫ prX₀)
    (tY : totalAfter (labelledTotalInclusion A (J T)) aF₀ ≅
      totalAfter (labelledTotalInclusion A (J T)) prY₀)
    (tX : totalAfter (labelledTotalInclusion B (J T)) aX₀ ≅
      totalAfter (labelledTotalInclusion B (J T)) prX₀)
    (c : prY₀ ≅ aF₀) (cell : aF₀ ≫ i₀ ≅ j ≫ aX₀)
    (e : CoGrothendieck.map i₀ ⋙ sliceExtensionTotalComparison _ ≅
      sliceExtensionTotalComparison _ ⋙ CoGrothendieck.map ((J T).toPseudofunctor.whiskerLeft α))
    (hc : ∀ (V : Scheme.{u}) (z : TF.toSchPseudofunctor.obj ⟨op V⟩),
      Φ.map (fixingArrow tY c V z) = 𝟙 _)
    (hcell : ∀ (V : Scheme.{u}) (z : TF.toSchPseudofunctor.obj ⟨op V⟩),
      EquivarianceCellIdentityAt α e (eqToIso H₀) tY tX cell V z)
    (gY : ∀ (V : Scheme.{u}) (z : TF.toSchPseudofunctor.obj ⟨op V⟩),
      (yonedaGrp.obj T).obj (op (pointTotal prY₀ V z).base))
    (hY : ∀ (V : Scheme.{u}) (z : TF.toSchPseudofunctor.obj ⟨op V⟩),
      HasVerticalLabel (x := pointTotal aF₀ V z) (y := pointTotal prY₀ V z) V (gY V z)
        (tY.hom.app ⟨V, z⟩))
    {s : StrictSliceGroupAction T ((J T).toPseudofunctor.comp B)}
    (gX : ∀ (V : Scheme.{u}) (z : TX.toSchPseudofunctor.obj ⟨op V⟩),
      (yonedaGrp.obj T).obj (op (pointTotal prX₀ V z).base))
    (N : StrictTranslationComparison s aX₀ aS₀ prX₀ gX tX)
    (hact : ∀ (V : Scheme.{u}) (z : TX.toSchPseudofunctor.obj ⟨op V⟩),
      pointTotal aS₀ V z = s.totalObj (pointTotal prX₀ V z) (gX V z))
    (H : prY.vcomp i = j.vcomp prX)
    (fix : Cell(TF, X; prY.vcomp i, j.vcomp aX)) (hfix : HEq fix (fixingCell c cell))
    (θ : Cell(TX, X; aX, act)) (hθ : HEq θ N.cell)
    {pr smul : StackInGroupoids.Hom GF F}
    (hpr : pr = p.vcomp prY) (hsm : smul = p.vcomp prY)
    (hs : pr.vcomp i = (p.vcomp j).vcomp prX)
    {hh : StackInGroupoids.Hom TTF TTX}
    {d₀ d₁ d₂ : StackInGroupoids.Hom TTX TX} {e₀ e₁ e₂ : StackInGroupoids.Hom TTF GF}
    (yu : uF.vcomp (p.vcomp j) = i.vcomp uX) (y₀ : e₀.vcomp (p.vcomp j) = hh.vcomp d₀)
    (y₁ : e₁.vcomp (p.vcomp j) = hh.vcomp d₁)
    (Hp : uX.vcomp prX = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (Ha : uX.vcomp act = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (Ep : uF.vcomp pr = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (Ea : uF.vcomp smul = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (H₀₁ : d₁.vcomp prX = d₀.vcomp prX) (H₀₂ : d₀.vcomp act = d₂.vcomp prX)
    (H₂₁ : d₂.vcomp act = d₁.vcomp act)
    (E₀₁ : e₁.vcomp pr = e₀.vcomp pr) (E₀₂ : e₀.vcomp smul = e₂.vcomp pr)
    (E₂₁ : e₂.vcomp smul = e₁.vcomp smul)
    (hgXunit : ∀ (V : Scheme.{u}) (x : (sliceExtension ((J T).toPseudofunctor.comp B)).obj ⟨op V⟩)
      (b : Over S) (β : b ⟶ (pointTotal prX₀ V ((uX₀.app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β →
      (yonedaGrp.obj T).map β.op (gX V ((uX₀.app ⟨op V⟩).toFunctor.obj x)) = 1)
    (hgYunit : ∀ (V : Scheme.{u}) (x : (sliceExtension ((J T).toPseudofunctor.comp A)).obj ⟨op V⟩)
      (b : Over S) (β : b ⟶ (pointTotal prY₀ V (((uF₀ ≫ p).app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β →
      (yonedaGrp.obj T).map β.op (gY V (((uF₀ ≫ p).app ⟨op V⟩).toFunctor.obj x)) = 1)
    (hgXmul : ∀ (V : Scheme.{u}) (x : TTX.toSchPseudofunctor.obj ⟨op V⟩) (b : Over S)
      (β₁ : b ⟶ (pointTotal prX₀ V ((d₂.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₂ : b ⟶ (pointTotal prX₀ V ((d₀.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₃ : b ⟶ (pointTotal prX₀ V ((d₁.app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      (yonedaGrp.obj T).map β₃.op (gX V ((d₁.app ⟨op V⟩).toFunctor.obj x)) =
        (yonedaGrp.obj T).map β₁.op (gX V ((d₂.app ⟨op V⟩).toFunctor.obj x)) *
          (yonedaGrp.obj T).map β₂.op (gX V ((d₀.app ⟨op V⟩).toFunctor.obj x)))
    (hgYmul : ∀ (V : Scheme.{u}) (x : TTF.toSchPseudofunctor.obj ⟨op V⟩) (b : Over S)
      (β₁ : b ⟶ (pointTotal prY₀ V (((e₂.vcomp p).app ⟨op V⟩).toFunctor.obj x)).base)
      (β₂ : b ⟶ (pointTotal prY₀ V (((e₀.vcomp p).app ⟨op V⟩).toFunctor.obj x)).base)
      (β₃ : b ⟶ (pointTotal prY₀ V (((e₁.vcomp p).app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      (yonedaGrp.obj T).map β₃.op (gY V (((e₁.vcomp p).app ⟨op V⟩).toFunctor.obj x)) =
        (yonedaGrp.obj T).map β₁.op (gY V (((e₂.vcomp p).app ⟨op V⟩).toFunctor.obj x)) *
          (yonedaGrp.obj T).map β₂.op (gY V (((e₀.vcomp p).app ⟨op V⟩).toFunctor.obj x)))
    (lift : ∀ k : Cell(TTF, X; (e₂.vcomp pr).vcomp i, hh.vcomp (d₂.vcomp prX)),
      ∃ d : Cell(TTF, TX; e₂.vcomp (p.vcomp j), hh.vcomp d₂), pasteSquareCells (eqc hs) d = k) :
    ∃ hh cu c₀ c₁ c₂ Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁,
      CoherentActionCells (i := i) (h := p.vcomp j) (hh := hh) (p := prX) (a := act) (p' := pr)
        (a' := smul) (uF := uF) (uX := uX) (d₀ := d₀) (d₁ := d₁) (d₂ := d₂) (e₀ := e₀) (e₁ := e₁)
        (e₂ := e₂)
        (eqc (congrArg (fun k => k.vcomp i) hpr) ≪≫
          restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j (eqc H))
        (eqc (congrArg (fun k => k.vcomp i) hsm) ≪≫
          restrictCellThen (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j fix θ)
        cu c₀ c₁ c₂ Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁ := by
  refine exists_restricted_coherentActionCells H fix θ hpr hsm hs yu y₀ y₁ Hp Ha Ep Ea H₀₁ H₀₂ H₂₁
    E₀₁ E₀₂ E₂₁ lift ?_ ?_
  all_goals
    clear lift
    subst hA
    obtain rfl := eq_of_heq hΦ
    obtain ⟨F, gF, sF⟩ := F
    obtain ⟨X, gB, sB⟩ := X
    dsimp only [StackInGroupoids.Hom] at *
    subst hF
    subst hX
    obtain rfl := (eq_of_heq hi).symm
    obtain rfl := (eq_of_heq hprY).symm
    obtain rfl := (eq_of_heq hprX).symm
    obtain rfl := (eq_of_heq haX).symm
    obtain rfl := (eq_of_heq hS).symm
    obtain rfl := (eq_of_heq huF).symm
    obtain rfl := (eq_of_heq huX).symm
    obtain rfl := eq_of_heq hfix
    obtain rfl := eq_of_heq hθ
    dsimp only [StackInGroupoids.Hom, pasteSquareCells] at pr smul hpr hsm yu Hp Ha Ep Ea
    dsimp only [StackInGroupoids.Hom, pasteSquareCells] at H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁ ⊢
  · have U := strictFixing_unit α e p (eqToIso H₀) tY tX c hc cell hcell N.cell N.total
      N.cell_spec s N.τ gX hact N.total_spec gY hY hpr hsm N.unit (eqToIso yu) Hp Ha hgXunit
      hgYunit (congrArg (fun k => k ≫ i₀) (Ep.trans Ea.symm))
    exact U
  · intro c₂ h₁ h₂
    exact strictFixing_mul α e p (eqToIso H₀) tY tX c hc cell hcell N.cell N.total
      N.cell_spec s N.τ gX hact N.total_spec gY hY hpr hsm N.mul (eqToIso y₁) c₂ (eqToIso y₀)
      H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁ hgXmul hgYmul h₁ h₂

end HodgeAtoms
