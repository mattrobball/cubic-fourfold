module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.stack_layer.of_alg_space.algebraic_space_stack_map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.square_category
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
public import Mathlib.CategoryTheory.Category.ReflQuiv
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.Sigma
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

set_option quotPrecheck false

public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory
  (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)

/-- The inverse image on chart-site abelian sheaves associated with a morphism of algebraic
spaces, together with the Kan-extension unit and the sheafification units on the two chart sites. -/
structure EtaleChartAbelianPullbackData (X₁ X₂ : AlgSpace.{u}) (c : X₁ ⟶ X₂) where
  inverseImage : Sheaf (Et X₂) AddCommGrpCat.{u + 1} ⥤ Sheaf (Et X₁) AddCommGrpCat.{u + 1}
  chartUnit :
    let B := inverseImageSquareCategory X₁ X₂ c
    let p₁ := B.2.1
    let p₂ := B.2.2
    ∀ F : Sheaf (Et X₂) AddCommGrpCat.{u + 1},
      p₂.op ⋙ F.obj ⟶ p₁.op ⋙ (inverseImage.obj F).obj
  chartUnit_natural :
    let B := inverseImageSquareCategory X₁ X₂ c
    let p₁ := B.2.1
    let p₂ := B.2.2
    ∀ (F G : Sheaf (Et X₂) AddCommGrpCat.{u + 1}) (φ : F ⟶ G),
      (sheafToPresheaf (Et X₂) AddCommGrpCat.{u + 1} ⋙
        (Functor.whiskeringLeft B.1ᵒᵖ (Charts X₂)ᵒᵖ AddCommGrpCat.{u + 1}).obj p₂.op).map φ ≫
        chartUnit G =
      chartUnit F ≫ (inverseImage ⋙ sheafToPresheaf (Et X₁) AddCommGrpCat.{u + 1} ⋙
        (Functor.whiskeringLeft B.1ᵒᵖ (Charts X₁)ᵒᵖ AddCommGrpCat.{u + 1}).obj p₁.op).map φ

/-- The canonical chart-site inverse image and its chartwise unit for a map of algebraic spaces. -/
@[blueprint "HodgeAtoms.Stack.etaleChartAbelianPullbackData"]
def etaleChartAbelianPullbackData
    (X₁ X₂ : AlgSpace.{u}) (c : X₁ ⟶ X₂) : EtaleChartAbelianPullbackData X₁ X₂ c := by
  let B := inverseImageSquareCategory X₁ X₂ c
  let p₁ := B.2.1
  let p₂ := B.2.2
  let Charts₂ := Charts X₂
  let Charts₁ := Charts X₁
  let P₂ := (Functor.whiskeringLeft B.1ᵒᵖ Charts₂ᵒᵖ AddCommGrpCat.{u + 1}).obj p₂.op
  let P₁ := (Functor.whiskeringLeft B.1ᵒᵖ Charts₁ᵒᵖ AddCommGrpCat.{u + 1}).obj p₁.op
  let S₂ := sheafToPresheaf (Et X₂) AddCommGrpCat.{u + 1} ⋙ P₂
  let cInv := S₂ ⋙ p₁.op.lan ⋙ presheafToSheaf (Et X₁) AddCommGrpCat.{u + 1}
  let α := Functor.whiskerLeft S₂ p₁.op.lanUnit ≫
    Functor.whiskerRight
      (Functor.whiskerLeft (S₂ ⋙ p₁.op.lan)
        (toSheafification (Et X₁) AddCommGrpCat.{u + 1})) P₁
  exact
    { inverseImage := cInv
      chartUnit := fun F => α.app F
      chartUnit_natural := fun F G φ => α.naturality φ }

/-- The chartwise sheafification unit for the constant integer sheaf on the source charts. -/
@[blueprint "HodgeAtoms.Stack.etaleChartIntegerUnitSource"]
def etaleChartIntegerUnitSource (X₁ X₂ : AlgSpace.{u}) (c : X₁ ⟶ X₂) := by
  let B := inverseImageSquareCategory X₁ X₂ c
  let p₁ := B.2.1
  let Charts₁ := Charts X₁
  exact Functor.whiskerLeft p₁.op
    (toSheafify (Et X₁)
      ((Functor.const Charts₁ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))))

/-- The chartwise sheafification unit for the constant integer sheaf on the target charts. -/
@[blueprint "HodgeAtoms.Stack.etaleChartIntegerUnitTarget"]
def etaleChartIntegerUnitTarget (X₁ X₂ : AlgSpace.{u}) (c : X₁ ⟶ X₂) := by
  let B := inverseImageSquareCategory X₁ X₂ c
  let p₂ := B.2.2
  let Charts₂ := Charts X₂
  exact Functor.whiskerLeft p₂.op
    (toSheafify (Et X₂)
      ((Functor.const Charts₂ᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))))

/-- The chartwise coefficient evaluation square for a change of fixed-source lifting data over
an arbitrary scheme base. -/
@[blueprint "HodgeAtoms.Stack.etaleChartCoefficientEvaluationCompatibility"]
def etaleChartCoefficientEvaluationCompatibility
    {S Y T₁ T₂ : Scheme.{u}} (q : Y ⟶ S) [Smooth q]
    (a : T₁ ⟶ T₂) (fT₁ : T₁ ⟶ S) (fT₂ : T₂ ⟶ S)
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁) (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map fT₁)
    (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂) (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map fT₂)
    (J₁ : Scheme.Modules T₁) (hJ₁ : J₁.IsQuasicoherent)
    (J₂ : Scheme.Modules T₂) (hJ₂ : J₂.IsQuasicoherent)
    (m : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁)
    (φ : (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage.obj
        ((SheafOfModules.toSheaf (O X₂)).obj
          (coefficientSheaf q fT₂ J₂ hJ₂ X₂
            (π₂ ≫ AlgSpace.ofScheme.map fT₂) π₂ rfl f₂ hf₂)) ⟶
      (SheafOfModules.toSheaf (O X₁)).obj
        (coefficientSheaf q fT₁ J₁ hJ₁ X₁
          (π₁ ≫ AlgSpace.ofScheme.map fT₁) π₁ rfl f₁ hf₁)) : Prop := by
  let D := etaleChartAbelianPullbackData X₁ X₂ c
  let cInv := D.inverseImage
  let B := inverseImageSquareCategory X₁ X₂ c
  let p₁ := B.2.1
  let p₂ := B.2.2
  let Ω := (HodgeAtoms.schemeDifferentialPair q).1
  let hΩ := HodgeAtoms.schemeDifferentialPair_isQuasicoherent q
  let OS₁ : Sheaf (Et X₁) CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X₁).toSchPseudofunctor,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X₁)⟩
  let OS₂ : Sheaf (Et X₂) CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X₂).toSchPseudofunctor,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X₂)⟩
  let Ω₁ : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS₁) :=
    quasiCoherentPullback X₁ Y f₁ Ω hΩ
  let Ω₂ : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS₂) :=
    quasiCoherentPullback X₂ Y f₂ Ω hΩ
  let M₁ : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS₁) :=
    quasiCoherentPullback X₁ T₁ π₁ J₁ hJ₁
  let M₂ : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS₂) :=
    quasiCoherentPullback X₂ T₂ π₂ J₂ hJ₂
  let F₁ := (SheafOfModules.toSheaf (O X₁)).obj
    (coefficientSheaf q fT₁ J₁ hJ₁ X₁ (π₁ ≫ AlgSpace.ofScheme.map fT₁) π₁ rfl f₁ hf₁)
  let F₂ := (SheafOfModules.toSheaf (O X₂)).obj
    (coefficientSheaf q fT₂ J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map fT₂) π₂ rfl f₂ hf₂)
  exact ∀ W : B.1,
    let U₁ := p₁.obj W
    let U₂ := p₂.obj W
    let s : U₁.U ⟶ U₂.U := AlgSpace.ofScheme.preimage
      (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom)
    let y₁ := schemeChartToBase U₁ (algebraicSpaceStackMap f₁)
    let y₂ := schemeChartToBase U₂ (algebraicSpaceStackMap f₂)
    let t₁ := schemeChartToBase U₁ (algebraicSpaceStackMap π₁)
    let t₂ := schemeChartToBase U₂ (algebraicSpaceStackMap π₂)
    ∃ (ey : s ≫ y₂ = y₁) (et : s ≫ t₂ = t₁ ≫ a),
      let pullΩ := (Scheme.Modules.pullbackComp s y₂).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr ey).hom.app Ω
      let pullJ := (Scheme.Modules.pullbackComp s t₂).hom.app J₂ ≫
        (Scheme.Modules.pullbackCongr et).hom.app J₂ ≫
        (Scheme.Modules.pullbackComp t₁ a).inv.app J₂ ≫
        (Scheme.Modules.pullback t₁).map m
      ∀ (D₂ : F₂.obj.obj (op U₂)) (x : Ω₂.val.obj (op U₂)),
        let D₁ : F₁.obj.obj (op U₁) := φ.hom.app (op U₁) ((D.chartUnit F₂).app (op W) D₂)
        let eval₁ := (SheafOfModules.ihomObjEquiv (R := OS₁) Ω₁ M₁ U₁ D₁).val.app
          (op (Over.mk (𝟙 U₁)))
        let eval₂ := (SheafOfModules.ihomObjEquiv (R := OS₂) Ω₂ M₂ U₂ D₂).val.app
          (op (Over.mk (𝟙 U₂)))
        eval₁ (ULift.up (pullΩ.app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app
            ((Scheme.Modules.pullback y₂).obj Ω)).app ⊤ x.down))) =
        ULift.up (pullJ.app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app
            ((Scheme.Modules.pullback t₂).obj J₂)).app ⊤ (eval₂ x).down))

end HodgeAtoms.Stack
