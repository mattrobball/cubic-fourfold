module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.unit_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.tensor_unit_action
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.square_section_pairs
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.section_pair_evaluation

/-!
# Semi-invariant functions have semi-invariant differentials

Let `f₁` and `f₂` be two maps `X' ⟶ X`, each closing a square over a map `g : F' ⟶ F`, and let `l`
be the endomorphism of `g^* i^* Ω` that compares the two squares. If a function `b` on a chart of
`X` satisfies `f₁^# b = z * f₂^# b` with `d z = 0`, then `l` multiplies the pullback of `d b` by the
restriction of `z`.
-/

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u w

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The pullback of a section to a point is its image under the unit, evaluated at the point. -/
theorem moduleUnitEvaluation_eq_evaluate {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {B : Sheaf J CommRingCat.{w}} {B' : Sheaf K CommRingCat.{w}}
    (g : Sheaf.RingedToposMorphism B B') {M : SheafOfModules.{w} (ringCatSheaf B)}
    (P : SheafOfModules.{w} (ringCatSheaf B) ⥤ SheafOfModules.{w} (ringCatSheaf B'))
    (adj : P ⊣ Sheaf.moduleDirectImage g) {V : C} {U : D}
    (p : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (y : M.val.obj (op V)) :
    moduleUnitEvaluation g P adj p y =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj (P.obj M)) g.geometric p
        ((adj.unit.app M).val.app (op V) y) := by
  have h := moduleUnitEvaluation_hom g P adj (𝟙 (P.obj M)) p y
  rw [Adjunction.homEquiv_id] at h
  exact h

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

variable {F X S F' X' S' : StackInGroupoids.{u}}

/-- The map around a square, on a section pulled back along two successive section pairs. -/
theorem squarePullbackMap_moduleUnitEvaluation
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f)) {M : Mod(X)} {N : Mod(X')}
    (φ : (dmModulePullback f hX hX').obj M ⟶ N)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor)
    (σ : (sectionPairPresheaf i V hX hF).obj (op U))
    (τ : (sectionPairPresheaf g U hF hF').obj (op W))
    (σ' : (sectionPairPresheaf f V hX hX').obj (op V'))
    (τ' : (sectionPairPresheaf i' V' hX' hF').obj (op W))
    (H : (⟨(etaleCompositeSectionPair i g hX hF hF' V U W σ τ).1,
        (etaleCompositeSectionPair i g hX hF hF' V U W σ τ).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v c⟩ :
          (sectionPairPresheaf (i'.vcomp f) V hX hF').obj (op W)) =
      etaleCompositeSectionPair f i' hX hX' hF' V V' W σ' τ')
    (y : M.val.obj (op V)) :
    (squarePullbackMap hF hX hF' hX' i f g i' c φ).val.app (op W)
        (moduleUnitEvaluation (inducedEtaleRingedToposMorphism g hF hF') _
          (dmModulePullbackAdj g hF hF')
          ((sectionPairsToEtaleInverseImage hF hF' g U).hom.app (op W) τ)
          (moduleUnitEvaluation (inducedEtaleRingedToposMorphism i hX hF) _
            (dmModulePullbackAdj i hX hF)
            ((sectionPairsToEtaleInverseImage hX hF i V).hom.app (op U) σ) y)) =
      moduleUnitEvaluation (inducedEtaleRingedToposMorphism i' hX' hF') _
        (dmModulePullbackAdj i' hX' hF')
        ((sectionPairsToEtaleInverseImage hX' hF' i' V').hom.app (op W) τ')
        (evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing
            (StackInGroupoids.toSchPseudofunctor X'))) ⋙
          sheafCompose (etaleTopology (StackInGroupoids.toSchPseudofunctor X'))
            (forget AddCommGrpCat.{u + 1})).obj
          (N))
          (inducedEtaleRingedToposMorphism f hX hX').geometric
          ((sectionPairsToEtaleInverseImage hX hX' f V).hom.app (op V') σ')
          (((dmModulePullbackAdj f hX hX').homEquiv _ _ φ).val.app (op V) y)) := by
  rw [moduleUnitEvaluation_eq_evaluate (inducedEtaleRingedToposMorphism i hX hF),
    moduleUnitEvaluation_eq_evaluate (inducedEtaleRingedToposMorphism i' hX' hF')]
  exact (moduleUnitEvaluation_hom (inducedEtaleRingedToposMorphism g hF hF') _
    (dmModulePullbackAdj g hF hF') _ _ _).trans
    (squarePullbackMap_sectionPairs hF hX hF' hX' i f g i' c φ V U V' W σ τ σ' τ' H y)

set_option quotPrecheck false in
local notation "Diff(" q "; " hS ", " hX ")" =>
  sheafDifferentialPair (Sheaf.RingedToposMorphism.structureMap
    (inducedEtaleRingedToposMorphism q hS hX))

set_option quotPrecheck false in
/-- The endomorphism of a module given by an endomorphism of the structure sheaf. -/
local notation "act[" m ", " L "]" =>
  CategoryTheory.CategoryStruct.comp (MonoidalCategoryStruct.leftUnitor L).inv
    (CategoryTheory.CategoryStruct.comp (MonoidalCategoryStruct.whiskerRight m L)
      (MonoidalCategoryStruct.leftUnitor L).hom)

/-- Let `l` compare the two squares over `f₁` and `f₂`, let `b` be a function on a chart `V` of `X`
such that the restrictions to `F'` of `d (f₁^# b)` and `d (f₂^# b)` differ by the factor `w`, and let
`m` be the endomorphism of the structure sheaf of `F'` given by `w`. On the pullback of `d b` to `F`,
the transpose of `l` is the transpose of multiplication by `m`. -/
theorem transpose_app_of_evaluation_eq
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X') (hS' : IsDeligneMumford S')
    (i : StackInGroupoids.Hom F X) (f₁ f₂ : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (q : StackInGroupoids.Hom X S) (q' : StackInGroupoids.Hom X' S')
    (c₁ : Cell(F', X; g.vcomp i, i'.vcomp f₁)) (c₂ : Cell(F', X; g.vcomp i, i'.vcomp f₂))
    (φ₁ : (dmModulePullback f₁ hX hX').obj (Diff(q; hS, hX)).1 ⟶ (Diff(q'; hS', hX')).1)
    (φ₂ : (dmModulePullback f₂ hX hX').obj (Diff(q; hS, hX)).1 ⟶ (Diff(q'; hS', hX')).1) [IsIso φ₂]
    (hφ₁ : DmRelativeDifferentialOnSections hS hX hS' hX' q q' f₁ φ₁)
    (hφ₂ : DmRelativeDifferentialOnSections hS hX hS' hX' q q' f₂ φ₂)
    (l : (dmModulePullback g hF hF').obj ((dmModulePullback i hX hF).obj (Diff(q; hS, hX)).1) ⟶
      (dmModulePullback g hF hF').obj ((dmModulePullback i hX hF).obj (Diff(q; hS, hX)).1))
    (hl : l ≫ squarePullbackMap hF hX hF' hX' i f₂ g i' c₂ φ₂ =
      squarePullbackMap hF hX hF' hX' i f₁ g i' c₁ φ₁)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor)
    (σ : (sectionPairPresheaf i V hX hF).obj (op U))
    (τ : (sectionPairPresheaf g U hF hF').obj (op W))
    (hτ : ∀ W' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor,
      Function.Bijective (fun a : W' ⟶ W => (sectionPairPresheaf g U hF hF').map a.op τ))
    (σ₁ : (sectionPairPresheaf f₁ V hX hX').obj (op V'))
    (σ₂ : (sectionPairPresheaf f₂ V hX hX').obj (op V'))
    (τ' : (sectionPairPresheaf i' V' hX' hF').obj (op W))
    (H₁ : (⟨(etaleCompositeSectionPair i g hX hF hF' V U W σ τ).1,
        (etaleCompositeSectionPair i g hX hF hF' V U W σ τ).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v c₁⟩ :
          (sectionPairPresheaf (i'.vcomp f₁) V hX hF').obj (op W)) =
      etaleCompositeSectionPair f₁ i' hX hX' hF' V V' W σ₁ τ')
    (H₂ : (⟨(etaleCompositeSectionPair i g hX hF hF' V U W σ τ).1,
        (etaleCompositeSectionPair i g hX hF hF' V U W σ τ).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v c₂⟩ :
          (sectionPairPresheaf (i'.vcomp f₂) V hX hF').obj (op W)) =
      etaleCompositeSectionPair f₂ i' hX hX' hF' V V' W σ₂ τ')
    (b : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V))
    (w : (structureSheafCommRing F'.toSchPseudofunctor).obj.obj (op W))
    (hw : moduleUnitEvaluation (inducedEtaleRingedToposMorphism i' hX' hF') _
        (dmModulePullbackAdj i' hX' hF')
        ((sectionPairsToEtaleInverseImage hX' hF' i' V').hom.app (op W) τ')
        ((Diff(q'; hS', hX')).2.d (X := op V') (cotangentPulledBackRingSections
          (inducedEtaleRingedToposMorphism f₁ hX hX').geometric
          (inducedEtaleRingedToposMorphism f₁ hX hX').structureMap
          ((sectionPairsToEtaleInverseImage hX hX' f₁ V).hom.app (op V') σ₁) b)) =
      (show (ringCatSheaf (structureSheafCommRing F'.toSchPseudofunctor)).obj.obj (op W) from w) •
      moduleUnitEvaluation (inducedEtaleRingedToposMorphism i' hX' hF') _
        (dmModulePullbackAdj i' hX' hF')
        ((sectionPairsToEtaleInverseImage hX' hF' i' V').hom.app (op W) τ')
        ((Diff(q'; hS', hX')).2.d (X := op V') (cotangentPulledBackRingSections
          (inducedEtaleRingedToposMorphism f₂ hX hX').geometric
          (inducedEtaleRingedToposMorphism f₂ hX hX').structureMap
          ((sectionPairsToEtaleInverseImage hX hX' f₂ V).hom.app (op V') σ₂) b)))
    (m : 𝟙_ (Mod(F')) ⟶ 𝟙_ (Mod(F')))
    (hm : m.val.app (op W) (show (ringCatSheaf (structureSheafCommRing
          F'.toSchPseudofunctor)).obj.obj (op W) from 1) = w) :
    ((dmModulePullbackAdj g hF hF').homEquiv _ _ l).val.app (op U)
        (moduleUnitEvaluation (inducedEtaleRingedToposMorphism i hX hF) _
          (dmModulePullbackAdj i hX hF)
          ((sectionPairsToEtaleInverseImage hX hF i V).hom.app (op U) σ)
          ((Diff(q; hS, hX)).2.d b)) =
      ((dmModulePullbackAdj g hF hF').homEquiv _ _
          act[m, (dmModulePullback g hF hF').obj
            ((dmModulePullback i hX hF).obj (Diff(q; hS, hX)).1)]).val.app (op U)
        (moduleUnitEvaluation (inducedEtaleRingedToposMorphism i hX hF) _
          (dmModulePullbackAdj i hX hF)
          ((sectionPairsToEtaleInverseImage hX hF i V).hom.app (op U) σ)
          ((Diff(q; hS, hX)).2.d b)) := by
  have E₁ := squarePullbackMap_moduleUnitEvaluation hF hX hF' hX' i f₁ g i' c₁ φ₁ V U V' W σ τ σ₁ τ'
    H₁ ((Diff(q; hS, hX)).2.d b)
  have E₂ := squarePullbackMap_moduleUnitEvaluation hF hX hF' hX' i f₂ g i' c₂ φ₂ V U V' W σ τ σ₂ τ'
    H₂ ((Diff(q; hS, hX)).2.d b)
  have D₁ := (dmRelativeDifferentialOnSections_iff hS hX hS' hX' q q' f₁ φ₁).1 hφ₁ V V'
    ((sectionPairsToEtaleInverseImage hX hX' f₁ V).hom.app (op V') σ₁) b
  have D₂ := (dmRelativeDifferentialOnSections_iff hS hX hS' hX' q q' f₂ φ₂).1 hφ₂ V V'
    ((sectionPairsToEtaleInverseImage hX hX' f₂ V).hom.app (op V') σ₂) b
  have hS₂ := isIso_squarePullbackMap hF hX hF' hX' i f₂ g i' c₂ φ₂
  generalize squarePullbackMap hF hX hF' hX' i f₁ g i' c₁ φ₁ = S₁ at hl E₁
  generalize squarePullbackMap hF hX hF' hX' i f₂ g i' c₂ φ₂ = S₂ at hl E₂ hS₂
  generalize moduleUnitEvaluation (inducedEtaleRingedToposMorphism i hX hF) _
          (dmModulePullbackAdj i hX hF)
          ((sectionPairsToEtaleInverseImage hX hF i V).hom.app (op U) σ)
          ((Diff(q; hS, hX)).2.d b) = s at E₁ E₂ ⊢
  rw [D₁, hw] at E₁
  rw [D₂] at E₂
  have hinj : Function.Injective (S₂.val.app (op W)) :=
    Function.LeftInverse.injective (g := (inv S₂).val.app (op W))
      (fun x => congrArg (fun k => k.val.app (op W) x) (IsIso.hom_inv_id S₂))
  refine (evaluateDirectImageSection_sectionPair_bijective g hF hF' U W τ hτ
    ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing
            (StackInGroupoids.toSchPseudofunctor F'))) ⋙
          sheafCompose (etaleTopology (StackInGroupoids.toSchPseudofunctor F'))
            (forget AddCommGrpCat.{u + 1})).obj
          ((dmModulePullback g hF hF').obj ((dmModulePullback i hX hF).obj (Diff(q; hS, hX)).1)))).injective ?_
  refine (moduleUnitEvaluation_hom (inducedEtaleRingedToposMorphism g hF hF') _
    (dmModulePullbackAdj g hF hF') l _ s).symm.trans (Eq.trans ?_
      (moduleUnitEvaluation_hom (inducedEtaleRingedToposMorphism g hF hF') _
        (dmModulePullbackAdj g hF hF') act[m, (dmModulePullback g hF hF').obj
            ((dmModulePullback i hX hF).obj (Diff(q; hS, hX)).1)] _ s))
  refine Eq.trans ?_ (unitEndomorphism_tensor_app _ m (op W) _).symm
  rw [hm]
  generalize moduleUnitEvaluation (inducedEtaleRingedToposMorphism g hF hF') _
    (dmModulePullbackAdj g hF hF')
    ((sectionPairsToEtaleInverseImage hF hF' g U).hom.app (op W) τ) s = t at E₁ E₂ ⊢
  have e₁ : S₂.val.app (op W) (l.val.app (op W) t) = S₁.val.app (op W) t :=
    congrArg (fun k => k.val.app (op W) t) hl
  refine hinj (e₁.trans (E₁.trans ?_))
  refine Eq.trans ?_ ((ConcreteCategory.hom (S₂.val.app (op W))).map_smul _ _).symm
  exact congrArg (_ • ·) E₂.symm

/-- Let `l` compare the two squares over `f₁` and `f₂`, let `b` be a function on a chart `V` of `X`
with `f₁^# b = z * f₂^# b` and `d z = 0`, and let `m` be the endomorphism of the structure sheaf of
`F'` given by the restriction of `z`. On the pullback of `d b` to `F`, the transpose of `l` is the
transpose of multiplication by `m`. -/
theorem transpose_app_of_semiinvariant
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X') (hS' : IsDeligneMumford S')
    (i : StackInGroupoids.Hom F X) (f₁ f₂ : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (q : StackInGroupoids.Hom X S) (q' : StackInGroupoids.Hom X' S')
    (c₁ : Cell(F', X; g.vcomp i, i'.vcomp f₁)) (c₂ : Cell(F', X; g.vcomp i, i'.vcomp f₂))
    (φ₁ : (dmModulePullback f₁ hX hX').obj (Diff(q; hS, hX)).1 ⟶ (Diff(q'; hS', hX')).1)
    (φ₂ : (dmModulePullback f₂ hX hX').obj (Diff(q; hS, hX)).1 ⟶ (Diff(q'; hS', hX')).1) [IsIso φ₂]
    (hφ₁ : DmRelativeDifferentialOnSections hS hX hS' hX' q q' f₁ φ₁)
    (hφ₂ : DmRelativeDifferentialOnSections hS hX hS' hX' q q' f₂ φ₂)
    (l : (dmModulePullback g hF hF').obj ((dmModulePullback i hX hF).obj (Diff(q; hS, hX)).1) ⟶
      (dmModulePullback g hF hF').obj ((dmModulePullback i hX hF).obj (Diff(q; hS, hX)).1))
    (hl : l ≫ squarePullbackMap hF hX hF' hX' i f₂ g i' c₂ φ₂ =
      squarePullbackMap hF hX hF' hX' i f₁ g i' c₁ φ₁)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor)
    (σ : (sectionPairPresheaf i V hX hF).obj (op U))
    (τ : (sectionPairPresheaf g U hF hF').obj (op W))
    (hτ : ∀ W' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor,
      Function.Bijective (fun a : W' ⟶ W => (sectionPairPresheaf g U hF hF').map a.op τ))
    (σ₁ : (sectionPairPresheaf f₁ V hX hX').obj (op V'))
    (σ₂ : (sectionPairPresheaf f₂ V hX hX').obj (op V'))
    (τ' : (sectionPairPresheaf i' V' hX' hF').obj (op W))
    (H₁ : (⟨(etaleCompositeSectionPair i g hX hF hF' V U W σ τ).1,
        (etaleCompositeSectionPair i g hX hF hF' V U W σ τ).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v c₁⟩ :
          (sectionPairPresheaf (i'.vcomp f₁) V hX hF').obj (op W)) =
      etaleCompositeSectionPair f₁ i' hX hX' hF' V V' W σ₁ τ')
    (H₂ : (⟨(etaleCompositeSectionPair i g hX hF hF' V U W σ τ).1,
        (etaleCompositeSectionPair i g hX hF hF' V U W σ τ).2 ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v c₂⟩ :
          (sectionPairPresheaf (i'.vcomp f₂) V hX hF').obj (op W)) =
      etaleCompositeSectionPair f₂ i' hX hX' hF' V V' W σ₂ τ')
    (b : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V))
    (z : (structureSheafCommRing X'.toSchPseudofunctor).obj.obj (op V'))
    (hz : (Diff(q'; hS', hX')).2.d (X := op V') z = 0)
    (hb : cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism f₁ hX hX').geometric
        (inducedEtaleRingedToposMorphism f₁ hX hX').structureMap
        ((sectionPairsToEtaleInverseImage hX hX' f₁ V).hom.app (op V') σ₁) b =
      z * cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism f₂ hX hX').geometric
        (inducedEtaleRingedToposMorphism f₂ hX hX').structureMap
        ((sectionPairsToEtaleInverseImage hX hX' f₂ V).hom.app (op V') σ₂) b)
    (m : 𝟙_ (Mod(F')) ⟶ 𝟙_ (Mod(F')))
    (hm : m.val.app (op W) (show (ringCatSheaf (structureSheafCommRing
          F'.toSchPseudofunctor)).obj.obj (op W) from 1) =
      cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism i' hX' hF').geometric
        (inducedEtaleRingedToposMorphism i' hX' hF').structureMap
        ((sectionPairsToEtaleInverseImage hX' hF' i' V').hom.app (op W) τ') z) :
    ((dmModulePullbackAdj g hF hF').homEquiv _ _ l).val.app (op U)
        (moduleUnitEvaluation (inducedEtaleRingedToposMorphism i hX hF) _
          (dmModulePullbackAdj i hX hF)
          ((sectionPairsToEtaleInverseImage hX hF i V).hom.app (op U) σ)
          ((Diff(q; hS, hX)).2.d b)) =
      ((dmModulePullbackAdj g hF hF').homEquiv _ _
          act[m, (dmModulePullback g hF hF').obj
            ((dmModulePullback i hX hF).obj (Diff(q; hS, hX)).1)]).val.app (op U)
        (moduleUnitEvaluation (inducedEtaleRingedToposMorphism i hX hF) _
          (dmModulePullbackAdj i hX hF)
          ((sectionPairsToEtaleInverseImage hX hF i V).hom.app (op U) σ)
          ((Diff(q; hS, hX)).2.d b)) := by
  refine transpose_app_of_evaluation_eq hF hX hS hF' hX' hS' i f₁ f₂ g i' q q' c₁ c₂ φ₁ φ₂ hφ₁ hφ₂ l hl
    V U V' W σ τ hτ σ₁ σ₂ τ' H₁ H₂ b _ ?_ m hm
  refine Eq.trans (congrArg _ ?_) (moduleUnitEvaluation_smul
    (inducedEtaleRingedToposMorphism i' hX' hF') _ (dmModulePullbackAdj i' hX' hF') _ z _)
  rw [hb]
  refine ((Diff(q'; hS', hX')).2.d_mul (X := op V') _ _).trans ?_
  rw [hz]
  exact (congrArg (_ + ·) (smul_zero _)).trans (add_zero _)

end HodgeAtoms
