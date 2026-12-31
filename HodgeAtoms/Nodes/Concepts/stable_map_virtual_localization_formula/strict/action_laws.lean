module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.pasted_cells
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.translate_laws
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.bicategory_square_cells
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.point_laws
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.cell_shapes

/-!
# The unit and multiplication laws of the restricted fixing cell for a strict action

The source has the trivial action, and the target has a strict action that is compared with a
coherent one. The laws hold as soon as the group points of the maps satisfy them.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option quotPrecheck false

local notation "J" G:max => (yonedaGrp.obj G).singleObjSection.toFunctor
local notation "Trv[" G "," K "]" =>
  ((Grothendieck.forget (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙
    MonCat.toCat)).toPseudofunctor.comp K)

variable {S : Scheme.{u}} {G : Grp (Over S)}

variable {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙
    MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
  (α : Trv[G,K] ⟶ B)
  {i : sliceExtension ((J G).toPseudofunctor.comp (Trv[G,K])) ⟶
    sliceExtension ((J G).toPseudofunctor.comp B)}
  (e : CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
    sliceExtensionTotalComparison _ ⋙ CoGrothendieck.map ((J G).toPseudofunctor.whiskerLeft α))
  {W₀ W W' : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {actY prY : W ⟶ sliceExtension ((J G).toPseudofunctor.comp (Trv[G,K]))}
  {actX actS prX : W' ⟶ sliceExtension ((J G).toPseudofunctor.comp B)}
  (p : W₀ ⟶ W) {j : W ⟶ W'} (H : prY ≫ i ≅ j ≫ prX)
  (tY : totalAfter (labelledTotalInclusion (Trv[G,K]) (J G)) actY ≅
    totalAfter (labelledTotalInclusion (Trv[G,K]) (J G)) prY)
  (tX : totalAfter (labelledTotalInclusion B (J G)) actX ≅ totalAfter (labelledTotalInclusion B (J G)) prX)
  (c : prY ≅ actY)
  (hc : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩), (labelledTotalForget (Grothendieck.forget
    (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map (fixingArrow tY c V z) = 𝟙 _)
  (cell : actY ≫ i ≅ j ≫ actX)
  (hcell : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩),
    EquivarianceCellIdentityAt α e H tY tX cell V z)
  (θ : actX ≅ actS)
  (tS : totalAfter (labelledTotalInclusion B (J G)) actS ≅ totalAfter (labelledTotalInclusion B (J G)) prX)
  (hθ : ∀ (V : Scheme.{u}) (z : W'.obj ⟨op V⟩),
    cellTotal (labelledTotalInclusion B (J G)) θ V z ≫ tS.hom.app ⟨V, z⟩ = tX.hom.app ⟨V, z⟩)
  (s : StrictSliceGroupAction G ((J G).toPseudofunctor.comp B))
  (τ : ∀ (x : ((J G).toPseudofunctor.comp B).CoGrothendieck) (g : (yonedaGrp.obj G).obj (op x.base)),
    (labelledTotalInclusion B (J G)).obj (s.totalObj x g) ⟶ (labelledTotalInclusion B (J G)).obj x)
  (gX : ∀ (V : Scheme.{u}) (z : W'.obj ⟨op V⟩), (yonedaGrp.obj G).obj (op (pointTotal prX V z).base))
  (hact : ∀ (V : Scheme.{u}) (z : W'.obj ⟨op V⟩),
    pointTotal actS V z = s.totalObj (pointTotal prX V z) (gX V z))
  (hS : ∀ (V : Scheme.{u}) (z : W'.obj ⟨op V⟩),
    IsStrictTranslate s τ (pointTotal prX V z) (gX V z) (a := pointTotal actS V z)
      (tS.hom.app ⟨V, z⟩))
  (gY : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩), (yonedaGrp.obj G).obj (op (pointTotal prY V z).base))
  (hY : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal actY V z)
    (y := pointTotal prY V z) V (gY V z) (tY.hom.app ⟨V, z⟩))
  {pr smul : W₀ ⟶ sliceExtension ((J G).toPseudofunctor.comp (Trv[G,K]))}
  (hpr : pr = p ≫ prY) (hsm : smul = p ≫ prY)

include hc hcell hθ hact hS hY

/-- The unit law of the restricted fixing cell for a strict action on the target. -/
theorem strictFixing_unit
    (h1 : ∀ (x : ((J G).toPseudofunctor.comp B).CoGrothendieck) (h : s.totalObj x 1 = x),
      τ x 1 = (labelledTotalInclusion B (J G)).map (eqToHom h))
    {uF : sliceExtension ((J G).toPseudofunctor.comp (Trv[G,K])) ⟶ W₀}
    {uX : sliceExtension ((J G).toPseudofunctor.comp B) ⟶ W'} (cu : uF ≫ (p ≫ j) ≅ i ≫ uX)
    {q : sliceExtension ((J G).toPseudofunctor.comp B) ⟶ sliceExtension ((J G).toPseudofunctor.comp B)}
    (Hp : uX ≫ prX = q) (Ha : uX ≫ actS = q)
    (hgX : ∀ (V : Scheme.{u}) x (b : Over S)
      (β : b ⟶ (pointTotal prX V ((uX.app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β →
      (yonedaGrp.obj G).map β.op (gX V ((uX.app ⟨op V⟩).toFunctor.obj x)) = 1)
    (hgY : ∀ (V : Scheme.{u}) x (b : Over S)
      (β : b ⟶ (pointTotal prY V (((uF ≫ p).app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β →
      (yonedaGrp.obj G).map β.op (gY V (((uF ≫ p).app ⟨op V⟩).toFunctor.obj x)) = 1)
    (he : (uF ≫ pr) ≫ i = (uF ≫ smul) ≫ i) :
    bicategoryPaste (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) (eqToIso (congrArg (fun k => k ≫ i) hpr) ≪≫ restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j H) cu ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) i (eqToIso Hp) =
      eqToIso he ≪≫ bicategoryPaste (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) (eqToIso (congrArg (fun k => k ≫ i) hsm) ≪≫
          restrictCellThen (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j (fixingCell c cell) θ) cu ≪≫
        Bicategory.whiskerLeftIso (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) i (eqToIso Ha) := by
  refine pasted_unit_shape (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) hpr hsm (restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j H)
    (restrictCellThen (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j (fixingCell c cell) θ) cu (eqToIso Hp) (eqToIso Ha) ?_ he
  refine restrictedFixing_unit_of_label α e p H tY tX c hc cell hcell θ tS hθ cu (eqToIso Hp)
    (eqToIso Ha) (strictTranslate_unitCell s τ tS gX hact hS h1 Hp Ha hgX) fun V x => ?_
  have hb := over_vertical_id (pointTotal_base_left prY V (((uF ≫ p).app ⟨op V⟩).toFunctor.obj x))
  have h := (hY V (((uF ≫ p).app ⟨op V⟩).toFunctor.obj x)).pull (𝟙 _) hb
  rw [hgY V x _ (𝟙 _) hb] at h
  exact ⟨_, h⟩

/-- The law of the third face for the restricted fixing cell of a strict action on the target. -/
theorem strictFixing_mul
    (hm : ∀ (x : ((J G).toPseudofunctor.comp B).CoGrothendieck) (g k : (yonedaGrp.obj G).obj (op x.base))
      (h : s.totalObj (s.totalObj x k) g = s.totalObj x (g * k)),
      τ (s.totalObj x k) g ≫ τ x k = (labelledTotalInclusion B (J G)).map (eqToHom h) ≫ τ x (g * k))
    {Q Q' : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {mF bF rF : Q ⟶ W₀} {mX bX rX : Q' ⟶ W'} {hh : Q ⟶ Q'}
    (cm : mF ≫ (p ≫ j) ≅ hh ≫ mX) (cb : bF ≫ (p ≫ j) ≅ hh ≫ bX) (cr : rF ≫ (p ≫ j) ≅ hh ≫ rX)
    (H₀₁ : mX ≫ prX = rX ≫ prX) (H₀₂ : rX ≫ actS = bX ≫ prX) (H₂₁ : bX ≫ actS = mX ≫ actS)
    (E₀₁ : mF ≫ pr = rF ≫ pr) (E₀₂ : rF ≫ smul = bF ≫ pr) (E₂₁ : bF ≫ smul = mF ≫ smul)
    (hgX : ∀ (V : Scheme.{u}) (x : Q'.obj ⟨op V⟩) (b : Over S)
      (β₁ : b ⟶ (pointTotal prX V ((bX.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₂ : b ⟶ (pointTotal prX V ((rX.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₃ : b ⟶ (pointTotal prX V ((mX.app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      (yonedaGrp.obj G).map β₃.op (gX V ((mX.app ⟨op V⟩).toFunctor.obj x)) =
        (yonedaGrp.obj G).map β₁.op (gX V ((bX.app ⟨op V⟩).toFunctor.obj x)) *
          (yonedaGrp.obj G).map β₂.op (gX V ((rX.app ⟨op V⟩).toFunctor.obj x)))
    (hgY : ∀ (V : Scheme.{u}) (x : Q.obj ⟨op V⟩) (b : Over S)
      (β₁ : b ⟶ (pointTotal prY V (((bF ≫ p).app ⟨op V⟩).toFunctor.obj x)).base)
      (β₂ : b ⟶ (pointTotal prY V (((rF ≫ p).app ⟨op V⟩).toFunctor.obj x)).base)
      (β₃ : b ⟶ (pointTotal prY V (((mF ≫ p).app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      (yonedaGrp.obj G).map β₃.op (gY V (((mF ≫ p).app ⟨op V⟩).toFunctor.obj x)) =
        (yonedaGrp.obj G).map β₁.op (gY V (((bF ≫ p).app ⟨op V⟩).toFunctor.obj x)) *
          (yonedaGrp.obj G).map β₂.op (gY V (((rF ≫ p).app ⟨op V⟩).toFunctor.obj x)))
    (first : bicategoryPaste (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) (eqToIso (congrArg (fun k => k ≫ i) hpr) ≪≫
          restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j H) cm ≪≫ Bicategory.whiskerLeftIso (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) hh (eqToIso H₀₁) =
      eqToIso (congrArg (fun k => k ≫ i) E₀₁) ≪≫ bicategoryPaste (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
        (eqToIso (congrArg (fun k => k ≫ i) hpr) ≪≫ restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j H) cr)
    (second : bicategoryPaste (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) (eqToIso (congrArg (fun k => k ≫ i) hsm) ≪≫
          restrictCellThen (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j (fixingCell c cell) θ) cr ≪≫
          Bicategory.whiskerLeftIso (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) hh (eqToIso H₀₂) =
      eqToIso (congrArg (fun k => k ≫ i) E₀₂) ≪≫ bicategoryPaste (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
        (eqToIso (congrArg (fun k => k ≫ i) hpr) ≪≫ restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j H) cb) :
    bicategoryPaste (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) (eqToIso (congrArg (fun k => k ≫ i) hsm) ≪≫
          restrictCellThen (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j (fixingCell c cell) θ) cb ≪≫
          Bicategory.whiskerLeftIso (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) hh (eqToIso H₂₁) =
      eqToIso (congrArg (fun k => k ≫ i) E₂₁) ≪≫ bicategoryPaste (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
        (eqToIso (congrArg (fun k => k ≫ i) hsm) ≪≫ restrictCellThen (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j (fixingCell c cell) θ)
          cm := by
  have k₁ : rF ≫ (p ≫ prY) = mF ≫ (p ≫ prY) := by rw [← hpr]; exact E₀₁.symm
  have k₂ : rF ≫ (p ≫ prY) = bF ≫ (p ≫ prY) :=
    (congrArg (fun k => rF ≫ k) hsm).symm.trans (E₀₂.trans (congrArg (fun k => bF ≫ k) hpr))
  have hη := strictTranslate_mulCell s τ tS gX hact hS hm H₂₁.symm H₀₂.symm H₀₁ hgX
  refine pasted_mul_shape (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) hpr hsm (restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j H)
    (restrictCellThen (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) p j (fixingCell c cell) θ) cm cb cr (eqToIso H₀₁) (eqToIso H₀₂)
    (eqToIso H₂₁) (fun _ _ _ hmr hbr => ?_) _ _ _ first second
  exact restrictedFixing_mul_of_label α e p H tY tX c hc cell hcell θ tS hθ gY hY cm cb cr k₁ k₂
    (k₂.symm.trans k₁) (eqToIso H₀₁) (eqToIso H₀₂).symm (eqToIso H₂₁).symm hmr hbr hη hgY

end HodgeAtoms
