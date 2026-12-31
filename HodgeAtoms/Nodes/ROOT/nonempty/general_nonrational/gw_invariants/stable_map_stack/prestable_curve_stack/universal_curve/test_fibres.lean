module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.CategoryTheory.Category.ULift
import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleCover
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The universal curve's test fibres are the given families' total spaces over the test schemes.
The comparisons respect restriction, the tautological sections and the projection properties. -/
def HasUniversalPrestableFibres {n : ℕ} (D : MarkedCurveSectionData.{u} n) : Prop :=
  ∀ (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans (markedCurveStack n)),
    let x := (t.app ⟨op T⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    let C : MarkedCurveFamily T n := MarkedCurveSections.familyOf x
    ∃ (R : SpaceRep D.projection t) (e : C.space.left.obj ≅ R.space),
      e.hom ≫ R.toBase = C.space.hom.hom ∧
      IsProperHom R.toBase ∧ HoldsViaSome @Flat R.toBase ∧
      HoldsViaSome @LocallyOfFinitePresentation R.toBase ∧
      ∀ (U : Scheme.{u}) (g : U ⟶ T) (i : Fin n),
        let y : (schemeStack T).toSchPseudofunctor.obj ⟨op U⟩ :=
          (show ULift.{u + 1} (Discrete (U ⟶ T)) from ⟨⟨g⟩⟩)
        let xU := (t.app ⟨op U⟩).toFunctor.obj y
        let s := e.hom.app (op U) ((C.marking i).hom.app (op U) g)
        let marked : CategoryTheory.Limits.CategoricalPullback
            (D.projection.app ⟨op U⟩).toFunctor (t.app ⟨op U⟩).toFunctor :=
          ⟨((D.marking i).app ⟨op U⟩).toFunctor.obj xU, y,
            eqToIso (congrArg (fun k => k.toFunctor.obj xU) (D.marking_over i ⟨op U⟩))⟩
        Nonempty ((R.equiv (op U)).obj
          (show ULift.{u + 1} (Discrete (R.space.obj (op U))) from ⟨⟨s⟩⟩) ≅ marked)

/-- Section of the pullback of `X` along `g : U ⟶ T` determined by a `U`-point `p` of
`familyOf X` lying over `g`. -/
private def spaceRep_secOfAt {n : ℕ} {T U : Scheme.{u}}
    (X : MarkedCurveSections.Family n T) (g : U ⟶ T)
    (p : (MarkedCurveSections.familyOf X).space.left.obj.obj (op U))
    (hpg : (MarkedCurveSections.familyOf X).space.hom.hom.app (op U) p = g) :
    SplitEpi (MarkedCurveSections.familyOf
      (((markedCurveStack n).map g.op.toLoc).toFunctor.obj X)).space.hom :=
  { section_ := InducedCategory.Hom.mk (Limits.pullbackSection
      (MarkedCurveSections.familyOf X).space.hom.hom
      (InducedCategory.Hom.hom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map g))
      (yonedaEquiv.symm p) (by
        apply yonedaEquiv.injective
        change (MarkedCurveSections.familyOf X).space.hom.hom.app (op U)
            (yonedaEquiv (yonedaEquiv.symm p)) = 𝟙 U ≫ g
        rw [Equiv.apply_symm_apply, hpg, Category.id_comp]))
    id := by
      ext1
      exact Limits.pullbackSection_snd _ _ _ _ }

/-- The projection of `spaceRep_secOfAt X g p hpg` to the total space of `familyOf X` is
`yonedaEquiv.symm p`. -/
private theorem spaceRep_secOfAt_fst {n : ℕ} {T U : Scheme.{u}}
    (X : MarkedCurveSections.Family n T) (g : U ⟶ T)
    (p : (MarkedCurveSections.familyOf X).space.left.obj.obj (op U))
    (hpg : (MarkedCurveSections.familyOf X).space.hom.hom.app (op U) p = g) :
    (spaceRep_secOfAt X g p hpg).section_.hom ≫
        Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom
          (InducedCategory.Hom.hom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map g)) =
      yonedaEquiv.symm p := by
  dsimp only [spaceRep_secOfAt]
  erw [Limits.pullbackSection_fst]

/-- A section of the pullback of `X` along `g` equals `spaceRep_secOfAt` once their projections
to the total space of `familyOf X` agree. -/
private theorem spaceRep_secOfAt_eq {n : ℕ} {T U : Scheme.{u}}
    (X : MarkedCurveSections.Family n T) (g : U ⟶ T)
    (p : (MarkedCurveSections.familyOf X).space.left.obj.obj (op U))
    (hpg : (MarkedCurveSections.familyOf X).space.hom.hom.app (op U) p = g)
    (s : SplitEpi (MarkedCurveSections.familyOf
      (((markedCurveStack n).map g.op.toLoc).toFunctor.obj X)).space.hom)
    (hfst : s.section_.hom ≫ Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom
        (InducedCategory.Hom.hom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map g)) =
      yonedaEquiv.symm p) :
    spaceRep_secOfAt X g p hpg = s := by
  apply SplitEpi.ext
  apply InducedCategory.hom_ext
  apply Limits.pullback.hom_ext
  · exact (spaceRep_secOfAt_fst X g p hpg).trans hfst.symm
  · dsimp only [spaceRep_secOfAt]
    erw [Limits.pullbackSection_snd]
    exact (congrArg (·.hom) s.id).symm

/-- For any family `X` over `T`, restricting a section along `g : U ⟶ T` and then `u : op U ⟶ op V`
agrees under the composition isomorphism of `markedCurveStack n` with a section over `V` having the
same projection to the total space of `familyOf X`. -/
private theorem sectionOf_pullback_mapComp {n : ℕ} {T U V : Scheme.{u}}
    (X : MarkedCurveSections.Family n T) (g : U ⟶ T) (u : op U ⟶ op V)
    (sU : SplitEpi (MarkedCurveSections.familyOf
      (((markedCurveStack n).map g.op.toLoc).toFunctor.obj X)).space.hom)
    (sV : SplitEpi (MarkedCurveSections.familyOf
      (((markedCurveStack n).map (u.unop ≫ g).op.toLoc).toFunctor.obj X)).space.hom)
    (hfst : sV.section_.hom ≫ Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom
        (InducedCategory.Hom.hom
          (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (u.unop ≫ g))) =
      InducedCategory.Hom.hom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map u.unop) ≫
        sU.section_.hom ≫ Limits.pullback.fst (MarkedCurveSections.familyOf X).space.hom.hom
          (InducedCategory.Hom.hom
            (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map g))) :
    (MarkedCurveSections.sections n V).map
        ((Cat.Hom.toNatIso ((markedCurveStack n).mapComp g.op.toLoc u.toLoc)).app X).hom sV =
      ({ section_ := InducedCategory.Hom.mk (SplitEpi.pullback
        (f := (MarkedCurveSections.familyOf
          (((markedCurveStack n).map g.op.toLoc).toFunctor.obj X)).space.hom.hom)
        ⟨sU.section_.hom, congrArg (·.hom) sU.id⟩
        (InducedCategory.Hom.hom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map u.unop))).section_
         id := InducedCategory.hom_ext (SplitEpi.pullback
        (f := (MarkedCurveSections.familyOf
          (((markedCurveStack n).map g.op.toLoc).toFunctor.obj X)).space.hom.hom)
        ⟨sU.section_.hom, congrArg (·.hom) sU.id⟩
        (InducedCategory.Hom.hom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map u.unop))).id } :
        SplitEpi (MarkedCurveSections.familyOf (((markedCurveStack n).map u.toLoc).toFunctor.obj
          (((markedCurveStack n).map g.op.toLoc).toFunctor.obj X))).space.hom) := by
  apply SplitEpi.ext
  apply InducedCategory.hom_ext
  let F := markedCurveFamilies.{u} n
  let C := MarkedCurveSections.familyOf X
  change sV.section_.hom ≫
    (((ShrinkHoms.inverse (F.obj ⟨op V⟩)).map ((ShrinkHoms.functor (F.obj ⟨op V⟩)).map
      ((F.mapComp g.op.toLoc u.toLoc).hom.toNatTrans.app X))).hom.iso.hom.1.left).hom =
    (SplitEpi.pullback
        (f := (MarkedCurveSections.familyOf
          (((markedCurveStack n).map g.op.toLoc).toFunctor.obj X)).space.hom.hom)
        ⟨sU.section_.hom, congrArg (·.hom) sU.id⟩
        (InducedCategory.Hom.hom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map u.unop))).section_
  rw [shrinkHoms_inverse_map_functor_map]
  change sV.section_.hom ≫
    ((MarkedCurveFamily.pullbackCompIso g u.unop n).hom.app C).1.left.hom =
    (SplitEpi.pullback
        (f := (MarkedCurveSections.familyOf
          (((markedCurveStack n).map g.op.toLoc).toFunctor.obj X)).space.hom.hom)
        ⟨sU.section_.hom, congrArg (·.hom) sU.id⟩
        (InducedCategory.Hom.hom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map u.unop))).section_
  refine SplitEpi.eq_pullback_section _ _ _ ?_ ?_
  all_goals dsimp only [MarkedCurveFamily.pullbackCompIso, NatIso.ofComponents,
    MarkedCurveFamily.homMk, Over.homMk, CostructuredArrow.homMk, Over.Hom.left]
  · apply Limits.pullback.hom_ext
    · repeat (first | erw [Category.assoc] | erw [Limits.pullback.lift_fst_assoc] |
        erw [Limits.pullback.lift_fst])
      exact hfst
    · repeat (first | erw [Category.assoc] | erw [Limits.pullback.lift_fst_assoc] |
        erw [Limits.pullback.lift_snd])
      have hsV : sV.section_.hom ≫ Limits.pullback.snd C.space.hom.hom
          (InducedCategory.Hom.hom
            (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (u.unop ≫ g))) = 𝟙 _ :=
        congrArg (·.hom) sV.id
      have hsU : sU.section_.hom ≫ Limits.pullback.snd C.space.hom.hom
          (InducedCategory.Hom.hom
            (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map g)) = 𝟙 _ :=
        congrArg (·.hom) sU.id
      erw [hsU, Category.comp_id, ← Category.assoc, hsV, Category.id_comp]
  · repeat (first | erw [Category.assoc] | erw [Limits.pullback.lift_snd])
    exact congrArg (·.hom) sV.id

/-- Canonical isomorphism identifying the pullback of `t(id_T)` along `g : U ⟶ T` with `t(g)`. -/
private def spaceRep_η {n : ℕ} {T U : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans (markedCurveStack n)) (g : U ⟶ T) :
    ((markedCurveStack n).map g.op.toLoc).toFunctor.obj
        ((t.app ⟨op T⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) ≅
      (t.app ⟨op U⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ T)) from ⟨⟨g⟩⟩) :=
  ((Cat.Hom.toNatIso (t.naturality g.op.toLoc)).symm.app
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) ≪≫
    (t.app ⟨op U⟩).toFunctor.mapIso (eqToIso (by
      change (⟨⟨g ≫ 𝟙 T⟩⟩ : ULift.{u + 1} (Discrete (U ⟶ T))) = ⟨⟨g⟩⟩
      rw [Category.comp_id]))

/-- Object-level comparison from `C.space.left.obj` to the categorical pullback of
`(markedCurveSectionData n).projection` with `t` at `b : Schemeᵒᵖ`. -/
private def spaceRep_equivFun {n : ℕ} {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans (markedCurveStack n))
    (b : Scheme.{u}ᵒᵖ) :
    (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (MarkedCurveSections.familyOf
          ((t.app ⟨op T⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))).space.left.obj).obj ⟨b⟩ ⥤
      Limits.CategoricalPullback
        ((markedCurveSectionData.{u} n).projection.app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor :=
  ULift.downFunctor ⋙ Discrete.functor fun p =>
    let x := (t.app ⟨op T⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    let C : MarkedCurveFamily T n := MarkedCurveSections.familyOf x
    let g : b.unop ⟶ T := C.space.hom.hom.app b p
    ⟨⟨spaceRep_secOfAt x g p rfl⟩,
      (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨g⟩⟩),
      spaceRep_η t g⟩

/-- At every test scheme `b`, `spaceRep_equivFun t b` is an equivalence of categories. -/
private theorem spaceRep_isEquiv {n : ℕ} {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans (markedCurveStack n))
    (b : Scheme.{u}ᵒᵖ) :
    (spaceRep_equivFun t b).IsEquivalence := by
  induction b with | op U =>
  let D := markedCurveSectionData.{u} n
  let x := (t.app ⟨op T⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  let C : MarkedCurveFamily T n := MarkedCurveSections.familyOf x
  let mkY (g : U ⟶ T) : (schemeStack T).toSchPseudofunctor.obj ⟨op U⟩ :=
    show ULift.{u + 1} (Discrete (U ⟶ T)) from ⟨⟨g⟩⟩
  let Xg (g : U ⟶ T) : MarkedCurveSections.Family n U :=
    ((markedCurveStack n).map g.op.toLoc).toFunctor.obj x
  have subsing_snd : ∀ {A B : (schemeStack T).toSchPseudofunctor.obj ⟨op U⟩},
      Subsingleton (A ⟶ B) := fun {A} {B} =>
    inferInstanceAs (Subsingleton
      ((show ULift.{u + 1} (Discrete (U ⟶ T)) from A).down ⟶
        (show ULift.{u + 1} (Discrete (U ⟶ T)) from B).down))
  have hobj_eq : ∀ {g g' : U ⟶ T} {p : C.space.left.obj.obj (op U)}
      (h1 : C.space.hom.hom.app (op U) p = g) (h2 : C.space.hom.hom.app (op U) p = g'),
      (⟨⟨spaceRep_secOfAt x g p h1⟩, mkY g, spaceRep_η t g⟩ :
        Limits.CategoricalPullback (D.projection.app ⟨op U⟩).toFunctor (t.app ⟨op U⟩).toFunctor) =
      ⟨⟨spaceRep_secOfAt x g' p h2⟩, mkY g', spaceRep_η t g'⟩ := by
    intro g g' p h1 h2
    subst h1; subst h2; rfl
  have hFaith : (spaceRep_equivFun t (op U)).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have hFull : (spaceRep_equivFun t (op U)).Full := by
    refine ⟨fun {M N} α => ?_⟩
    have hp : pt C.space.left.obj M = pt C.space.left.obj N := by
      have hfst_eq : ∀ {g₁ g₂ : U ⟶ T} {p₁ p₂ : C.space.left.obj.obj (op U)}
          (hp₁ : C.space.hom.hom.app (op U) p₁ = g₁)
          (hp₂ : C.space.hom.hom.app (op U) p₂ = g₂)
          (β : (⟨⟨spaceRep_secOfAt x g₁ p₁ hp₁⟩, mkY g₁, spaceRep_η t g₁⟩ :
            Limits.CategoricalPullback (D.projection.app ⟨op U⟩).toFunctor
              (t.app ⟨op U⟩).toFunctor) ⟶
            ⟨⟨spaceRep_secOfAt x g₂ p₂ hp₂⟩, mkY g₂, spaceRep_η t g₂⟩),
          p₁ = p₂ := by
        intro g₁ g₂ p₁ p₂ hp₁ hp₂ β
        have hg' : g₁ = g₂ := hom_eq (yoneda.obj T) β.snd
        subst hg'
        have hsnd : β.snd = 𝟙 (mkY g₁) := @Subsingleton.elim _ subsing_snd _ _
        have hhom : β.fst.hom = 𝟙 (Xg g₁) := by
          have hw : β.fst.hom ≫ (spaceRep_η t g₁).hom =
              (spaceRep_η t g₁).hom ≫ (t.app ⟨op U⟩).toFunctor.map β.snd := β.w
          rw [hsnd] at hw
          erw [CategoryTheory.Functor.map_id, Category.comp_id] at hw
          exact (cancel_mono (spaceRep_η t g₁).hom).1 (by rw [Category.id_comp]; exact hw)
        have hval := β.fst.map_val
        rw [hhom, CategoryTheory.Functor.map_id] at hval
        have h1 : (spaceRep_secOfAt x g₁ p₁ hp₁).section_.hom = (spaceRep_secOfAt x g₁ p₂ hp₂).section_.hom :=
          congrArg (fun z => z.section_.hom) hval
        have h2 := congrArg (fun k => k ≫ Limits.pullback.fst C.space.hom.hom
          (InducedCategory.Hom.hom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map g₁))) h1
        exact yonedaEquiv.symm.injective
          ((spaceRep_secOfAt_fst x g₁ p₁ hp₁).symm.trans
            (h2.trans (spaceRep_secOfAt_fst x g₁ p₂ hp₂)))
      exact hfst_eq rfl rfl α
    have hMN : M = N := by
      cases M; cases N; cases ‹Discrete _›; cases ‹Discrete _›; cases hp; rfl
    subst hMN
    refine ⟨𝟙 M, ?_⟩
    rw [CategoryTheory.Functor.map_id]
    apply Limits.CategoricalPullback.hom_ext
    · apply Functor.Elements.hom_ext
      change 𝟙 _ = α.fst.hom
      have hsnd : α.snd = 𝟙 _ := @Subsingleton.elim _ subsing_snd _ _
      have hw : α.fst.hom ≫ ((spaceRep_equivFun t (op U)).obj M).iso.hom =
          ((spaceRep_equivFun t (op U)).obj M).iso.hom ≫ (t.app ⟨op U⟩).toFunctor.map α.snd := α.w
      rw [hsnd, CategoryTheory.Functor.map_id, Category.comp_id] at hw
      exact ((cancel_mono ((spaceRep_equivFun t (op U)).obj M).iso.hom).1
        (by erw [Category.id_comp]; exact hw)).symm
    · exact @Subsingleton.elim _ subsing_snd _ _
  have hEss : (spaceRep_equivFun t (op U)).EssSurj := by
    refine ⟨fun Z => ?_⟩
    rcases Z with ⟨fst, ⟨⟨g⟩⟩, iso⟩
    let φ : fst.obj ≅ Xg g := iso ≪≫ (spaceRep_η t g).symm
    let s' : SplitEpi (MarkedCurveSections.familyOf (Xg g)).space.hom :=
      (MarkedCurveSections.sections n U).map φ.hom fst.val
    let p : C.space.left.obj.obj (op U) := yonedaEquiv (s'.section_.hom ≫
      Limits.pullback.fst C.space.hom.hom
        (InducedCategory.Hom.hom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map g)))
    have hpg : C.space.hom.hom.app (op U) p = g := by
      have h1 : C.space.hom.hom.app (op U) p =
          yonedaEquiv ((s'.section_.hom ≫ Limits.pullback.fst C.space.hom.hom
            (InducedCategory.Hom.hom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map g))) ≫
            C.space.hom.hom) := by
        simp [p, yonedaEquiv]
      have h2 : (s'.section_.hom ≫ Limits.pullback.fst C.space.hom.hom
            (InducedCategory.Hom.hom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map g))) ≫
            C.space.hom.hom = yoneda.map g := by
        erw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
        have hs2 : s'.section_.hom ≫ Limits.pullback.snd C.space.hom.hom
            (InducedCategory.Hom.hom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map g)) =
            𝟙 _ := congrArg (·.hom) s'.id
        erw [hs2, Category.id_comp]
        rfl
      rw [h1]
      erw [h2]
      change 𝟙 U ≫ g = g
      exact Category.id_comp g
    have hsec : spaceRep_secOfAt x g p hpg = s' :=
      spaceRep_secOfAt_eq x g p hpg s' (Equiv.symm_apply_apply yonedaEquiv _).symm
    have hiso : (⟨⟨spaceRep_secOfAt x g p hpg⟩, mkY g, spaceRep_η t g⟩ :
        Limits.CategoricalPullback (D.projection.app ⟨op U⟩).toFunctor (t.app ⟨op U⟩).toFunctor) ≅
        ⟨fst, mkY g, iso⟩ := by
      refine Limits.CategoricalPullback.mkIso
        (Functor.Elements.isoMk φ.symm ?_) (Iso.refl _) ?_
      · rw [hsec]
        change (MarkedCurveSections.sections n U).map φ.inv
          ((MarkedCurveSections.sections n U).map φ.hom fst.val) = fst.val
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
          Iso.hom_inv_id, CategoryTheory.Functor.map_id]
        rfl
      · change φ.inv ≫ iso.hom = (spaceRep_η t g).hom ≫ (t.app ⟨op U⟩).toFunctor.map (𝟙 _)
        dsimp only [φ]
        erw [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          CategoryTheory.Functor.map_id, Category.comp_id]
    exact ⟨⟨⟨p⟩⟩, ⟨eqToIso (hobj_eq rfl hpg) ≪≫ hiso⟩⟩
  exact { faithful := hFaith, full := hFull, essSurj := hEss }

/-- Naturality isomorphism for `spaceRep_equivFun t` along a morphism `u : b ⟶ b'` in `Schemeᵒᵖ`. -/
private def spaceRep_naturality {n : ℕ} {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans (markedCurveStack n))
    {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
    ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (MarkedCurveSections.familyOf
          ((t.app ⟨op T⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))).space.left.obj).map
        u.toLoc).toFunctor ⋙ spaceRep_equivFun t b' ≅
      spaceRep_equivFun t b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (markedCurveSectionData.{u} n).projection t u := by
  induction b with | op U =>
  induction b' with | op V =>
  let D := markedCurveSectionData.{u} n
  let x := (t.app ⟨op T⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  let C : MarkedCurveFamily T n := MarkedCurveSections.familyOf x
  let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ :=
    show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩
  let mkY (W : Scheme.{u}) (g : W ⟶ T) : (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩ :=
    show ULift.{u + 1} (Discrete (W ⟶ T)) from ⟨⟨g⟩⟩
  let Xg (W : Scheme.{u}) (g : W ⟶ T) : MarkedCurveSections.Family n W :=
    ((markedCurveStack n).map g.op.toLoc).toFunctor.obj x
  have hid_map : ∀ (W : Scheme.{u}) (g : W ⟶ T),
      ((schemeStack T).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj idT = mkY W g := by
    intro W g
    change (⟨⟨g ≫ 𝟙 T⟩⟩ : ULift.{u + 1} (Discrete (W ⟶ T))) = ⟨⟨g⟩⟩
    rw [Category.comp_id]
  have subsing_snd : ∀ {W : Scheme.{u}} {A B : (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩},
      Subsingleton (A ⟶ B) := fun {W} {A} {B} =>
    inferInstanceAs (Subsingleton
      ((show ULift.{u + 1} (Discrete (W ⟶ T)) from A).down ⟶
        (show ULift.{u + 1} (Discrete (W ⟶ T)) from B).down))
  have hobj_eq : ∀ {g g' : V ⟶ T} {p : C.space.left.obj.obj (op V)}
      (h1 : C.space.hom.hom.app (op V) p = g) (h2 : C.space.hom.hom.app (op V) p = g'),
      (⟨⟨spaceRep_secOfAt x g p h1⟩, mkY V g, spaceRep_η t g⟩ :
        Limits.CategoricalPullback (D.projection.app ⟨op V⟩).toFunctor (t.app ⟨op V⟩).toFunctor) =
      ⟨⟨spaceRep_secOfAt x g' p h2⟩, mkY V g', spaceRep_η t g'⟩ := by
    intro g g' p h1 h2
    subst h1; subst h2; rfl
  let v : V ⟶ U := u.unop
  letI : IsDiscrete ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} C.space.left.obj).obj ⟨op U⟩) :=
    isDiscrete_ulift (Discrete (C.space.left.obj.obj (op U)))
  refine IsDiscrete.natIso fun M => ?_
  let p := pt C.space.left.obj M
  let g : U ⟶ T := C.space.hom.hom.app (op U) p
  let p' := C.space.left.obj.map u p
  have hg' : C.space.hom.hom.app (op V) p' = v ≫ g :=
    congrArg (fun k => k p) (C.space.hom.hom.naturality u)
  let ψ : Xg V (v ≫ g) ≅ ((markedCurveStack n).map u.toLoc).toFunctor.obj (Xg U g) :=
    (Cat.Hom.toNatIso ((markedCurveStack n).mapComp g.op.toLoc u.toLoc)).app x
  have hsec_nat : (MarkedCurveSections.sections n V).map ψ.hom
      (spaceRep_secOfAt x (v ≫ g) p' hg') =
      ({ section_ := InducedCategory.Hom.mk (SplitEpi.pullback
          (f := (MarkedCurveSections.familyOf (Xg U g)).space.hom.hom)
          ⟨(spaceRep_secOfAt x g p rfl).section_.hom,
            congrArg (·.hom) (spaceRep_secOfAt x g p rfl).id⟩
          (InducedCategory.Hom.hom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map u.unop))).section_
         id := InducedCategory.hom_ext (SplitEpi.pullback
          (f := (MarkedCurveSections.familyOf (Xg U g)).space.hom.hom)
          ⟨(spaceRep_secOfAt x g p rfl).section_.hom,
            congrArg (·.hom) (spaceRep_secOfAt x g p rfl).id⟩
          (InducedCategory.Hom.hom (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map u.unop))).id } :
        SplitEpi (MarkedCurveSections.familyOf
          (((markedCurveStack n).map u.toLoc).toFunctor.obj (Xg U g))).space.hom) := by
    refine sectionOf_pullback_mapComp x g u
      (spaceRep_secOfAt x g p rfl) (spaceRep_secOfAt x (v ≫ g) p' hg') ?_
    rw [spaceRep_secOfAt_fst, spaceRep_secOfAt_fst]
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change p' = (yonedaEquiv.symm p).app (op V) (𝟙 V ≫ v)
    rw [Category.id_comp]
    rfl
  have hcomp_iso : (⟨⟨spaceRep_secOfAt x (v ≫ g) p' hg'⟩, mkY V (v ≫ g), spaceRep_η t (v ≫ g)⟩ :
      Limits.CategoricalPullback (D.projection.app ⟨op V⟩).toFunctor (t.app ⟨op V⟩).toFunctor) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} D.projection t u).obj ((spaceRep_equivFun t (op U)).obj M) := by
    refine Limits.CategoricalPullback.mkIso
      (Functor.Elements.isoMk ψ hsec_nat) (Iso.refl _) ?_
    have hnc := t.naturality_comp_inv_app g.op.toLoc u.toLoc idT
    have hiso_two : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} D.projection t u).obj
          ((spaceRep_equivFun t (op U)).obj M)).iso.hom =
        ((markedCurveStack n).map u.toLoc).toFunctor.map (spaceRep_η t g).hom ≫
          (t.naturality u.toLoc).inv.toNatTrans.app (mkY U g) := by
      have h := twoFibreProduct_map_obj_iso_hom.{u, u + 1} D.projection t u
        ((spaceRep_equivFun t (op U)).obj M)
      refine h.trans ?_
      exact Category.id_comp
        (((markedCurveStack n).map u.toLoc).toFunctor.map (spaceRep_η t g).hom ≫
          (t.naturality u.toLoc).inv.toNatTrans.app (mkY U g))
    change ψ.hom ≫ ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} D.projection t u).obj
        ((spaceRep_equivFun t (op U)).obj M)).iso.hom =
      (spaceRep_η t (v ≫ g)).hom ≫ (t.app ⟨op V⟩).toFunctor.map (𝟙 _)
    rw [hiso_two]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    have hnat_u : ((markedCurveStack n).map u.toLoc).toFunctor.map
          ((t.app ⟨op U⟩).toFunctor.map (eqToHom (hid_map U g))) ≫
          (t.naturality u.toLoc).inv.toNatTrans.app (mkY U g) =
        (t.naturality u.toLoc).inv.toNatTrans.app
          (((schemeStack T).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj idT) ≫
          (t.app ⟨op V⟩).toFunctor.map
            (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map
              (eqToHom (hid_map U g))) :=
      (Cat.Hom.toNatIso (t.naturality u.toLoc)).inv.naturality (eqToHom (hid_map U g))
    change ψ.hom ≫ ((markedCurveStack n).map u.toLoc).toFunctor.map
        ((t.naturality g.op.toLoc).inv.toNatTrans.app idT ≫
          (t.app ⟨op U⟩).toFunctor.map (eqToHom (hid_map U g))) ≫
        (t.naturality u.toLoc).inv.toNatTrans.app (mkY U g) =
      (t.naturality (g.op.toLoc ≫ u.toLoc)).inv.toNatTrans.app idT ≫
        (t.app ⟨op V⟩).toFunctor.map (eqToHom (hid_map V (v ≫ g)))
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hnat_u, hnc]
    simp only [Category.assoc]
    congr 3
    rw [← CategoryTheory.Functor.map_comp]
    exact congrArg ((t.app ⟨op V⟩).toFunctor.map) (@Subsingleton.elim _ subsing_snd _ _)
  exact eqToIso (hobj_eq rfl hg') ≪≫ hcomp_iso

/-- For any `t : h_T ⟶ markedCurveStack n`, the 2-fibre product of `t` with the section-data
projection is represented by the total space of `familyOf (t(id_T))` over `T`, compatibly with
all `n` markings. -/
private theorem markedCurveSectionData_spaceRep (n : ℕ) (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans (markedCurveStack n)) :
    let D := markedCurveSectionData.{u} n
    let x := (t.app ⟨op T⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    let C : MarkedCurveFamily T n := MarkedCurveSections.familyOf x
    ∃ (R : SpaceRep D.projection t) (e : C.space.left.obj ≅ R.space),
      e.hom ≫ R.toBase = C.space.hom.hom ∧
      ∀ (U : Scheme.{u}) (g : U ⟶ T) (i : Fin n),
        let y : (schemeStack T).toSchPseudofunctor.obj ⟨op U⟩ :=
          (show ULift.{u + 1} (Discrete (U ⟶ T)) from ⟨⟨g⟩⟩)
        let xU := (t.app ⟨op U⟩).toFunctor.obj y
        let s := e.hom.app (op U) ((C.marking i).hom.app (op U) g)
        let marked : CategoryTheory.Limits.CategoricalPullback
            (D.projection.app ⟨op U⟩).toFunctor (t.app ⟨op U⟩).toFunctor :=
          ⟨((D.marking i).app ⟨op U⟩).toFunctor.obj xU, y,
            eqToIso (congrArg (fun k => k.toFunctor.obj xU) (D.marking_over i ⟨op U⟩))⟩
        Nonempty ((R.equiv (op U)).obj
          (show ULift.{u + 1} (Discrete (R.space.obj (op U))) from ⟨⟨s⟩⟩) ≅ marked) := by
  dsimp only
  let D := markedCurveSectionData.{u} n
  let x := (t.app ⟨op T⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  let C : MarkedCurveFamily T n := MarkedCurveSections.familyOf x
  let R : SpaceRep D.projection t := {
    space := C.space.left.obj
    isAlgebraicSpace := C.space.left.property
    equiv := spaceRep_equivFun t
    isEquivalence := spaceRep_isEquiv t
    naturality := fun u => spaceRep_naturality t u
  }
  refine ⟨R, Iso.refl _, ?_, ?_⟩
  · simp only [Iso.refl_hom, Category.id_comp]
    ext b p
    rfl
  · intro U g i
    let y : (schemeStack T).toSchPseudofunctor.obj ⟨op U⟩ :=
      show ULift.{u + 1} (Discrete (U ⟶ T)) from ⟨⟨g⟩⟩
    let xU := (t.app ⟨op U⟩).toFunctor.obj y
    let Xg := ((markedCurveStack n).map g.op.toLoc).toFunctor.obj x
    let p : C.space.left.obj.obj (op U) := (C.marking i).hom.app (op U) g
    have hpg : C.space.hom.hom.app (op U) p = g :=
      congrArg (fun k => k.hom.app (op U) g) (C.marking_comp_hom i)
    have hobj_eq : ∀ {g₁ g₂ : U ⟶ T}
        (h1 : C.space.hom.hom.app (op U) p = g₁) (h2 : C.space.hom.hom.app (op U) p = g₂),
        (⟨⟨spaceRep_secOfAt x g₁ p h1⟩,
          (show ULift.{u + 1} (Discrete (U ⟶ T)) from ⟨⟨g₁⟩⟩), spaceRep_η t g₁⟩ :
          Limits.CategoricalPullback (D.projection.app ⟨op U⟩).toFunctor (t.app ⟨op U⟩).toFunctor) =
        ⟨⟨spaceRep_secOfAt x g₂ p h2⟩,
          (show ULift.{u + 1} (Discrete (U ⟶ T)) from ⟨⟨g₂⟩⟩), spaceRep_η t g₂⟩ := by
      intro g₁ g₂ h1 h2; subst h1; subst h2; rfl
    have hsec : spaceRep_secOfAt x g p hpg =
        ⟨(C.pullback g).marking i, (C.pullback g).marking_comp_hom i⟩ := by
      refine spaceRep_secOfAt_eq x g p hpg
        ⟨(C.pullback g).marking i, (C.pullback g).marking_comp_hom i⟩ ?_
      dsimp only [MarkedCurveFamily.pullback]
      erw [Limits.pullback.lift_fst]
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change (C.marking i).hom.app (op U) (𝟙 U ≫ g) = p
      rw [Category.id_comp]
    have hiso : (⟨⟨spaceRep_secOfAt x g p hpg⟩, y, spaceRep_η t g⟩ :
        Limits.CategoricalPullback (D.projection.app ⟨op U⟩).toFunctor (t.app ⟨op U⟩).toFunctor) ≅
        ⟨((D.marking i).app ⟨op U⟩).toFunctor.obj xU, y,
          eqToIso (congrArg (fun k => k.toFunctor.obj xU) (D.marking_over i ⟨op U⟩))⟩ := by
      have hmark : (D.marking i).app ⟨op U⟩ =
          (MarkedCurveSections.markingFunctor n i U).toCatHom :=
        MarkedCurveSections.marking_app n i ⟨op U⟩
      generalize D.marking_over i ⟨op U⟩ = hmo
      revert hmo
      rw [hmark]
      intro hmo
      let eSec : (⟨spaceRep_secOfAt x g p hpg⟩ : MarkedCurveSections.Curve n U) ≅
          ((MarkedCurveSections.markingFunctor n i U).toCatHom).toFunctor.obj Xg :=
        Functor.Elements.isoMk (Iso.refl Xg) (by
          change (MarkedCurveSections.sections n U).map (𝟙 _) (spaceRep_secOfAt x g p hpg) =
            ⟨(C.pullback g).marking i, (C.pullback g).marking_comp_hom i⟩
          rw [CategoryTheory.Functor.map_id]
          exact hsec)
      refine Limits.CategoricalPullback.mkIso
        (eSec ≪≫ ((MarkedCurveSections.markingFunctor n i U).toCatHom).toFunctor.mapIso
          (spaceRep_η t g))
        (Iso.refl y) ?_
      change (𝟙 Xg ≫ (spaceRep_η t g).hom) ≫ eqToHom (rfl : xU = xU) =
        (spaceRep_η t g).hom ≫ (t.app ⟨op U⟩).toFunctor.map (𝟙 y)
      rw [Category.id_comp, eqToHom_refl, Category.comp_id]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact ⟨eqToIso (hobj_eq rfl hpg) ≪≫ hiso⟩

/-- For any `n`-marked prestable curve family `C` over `T`, its structure morphism is flat,
locally of finite presentation, and locally of finite type on an étale presentation of its
total space. -/
private theorem markedCurveFamily_holdsViaSome {T : Scheme.{u}} {n : ℕ} (C : MarkedCurveFamily T n) :
    HoldsViaSome @Flat C.space.hom.hom ∧
      HoldsViaSome @LocallyOfFinitePresentation C.space.hom.hom ∧
      HoldsViaSome @LocallyOfFiniteType C.space.hom.hom := by
  obtain ⟨𝒰, h𝒰⟩ := C.etaleLocally
  choose P e he _ using h𝒰
  let q : C.space.left.obj ⟶ yoneda.obj T := C.space.hom.hom
  let U : 𝒰.I₀ → Scheme.{u} := fun i => (P i).total
  let a : ∀ i : 𝒰.I₀, yoneda.obj (U i) ⟶ C.space.left.obj :=
    fun i => (e i).inv ≫ Limits.pullback.fst q (yoneda.map (𝒰.f i))
  have hsq : ∀ i, IsPullback (a i) (yoneda.map (P i).toBase) q (yoneda.map (𝒰.f i)) := by
    intro i
    have h1 : (e i).inv ≫ Limits.pullback.snd q (yoneda.map (𝒰.f i)) =
        yoneda.map (P i).toBase := by
      erw [← he i, Iso.inv_hom_id_assoc]
    refine IsPullback.of_iso_pullback ⟨?_⟩ (e i).symm rfl h1
    erw [Category.assoc, Limits.pullback.condition, ← Category.assoc, h1]
  have ha : ∀ i, MorphismProperty.presheaf @Etale (a i) := by
    intro i
    have het : Etale (𝒰.f i) := 𝒰.map_prop i
    have hye : MorphismProperty.presheaf @Etale (yoneda.map (𝒰.f i)) :=
      MorphismProperty.relative_map_iff.2 het
    exact (MorphismProperty.relative_isStableUnderBaseChange (P := @Etale) (F := yoneda)).of_isPullback
      (hsq i).flip hye
  have hcov : ∀ t : T, ∃ i : 𝒰.I₀, ∃ v : 𝒰.X i, 𝒰.f i v = t :=
    fun t => ((Scheme.ofArrows_mem_precoverage_iff _).1 𝒰.mem₀).1 t
  have hs : ∀ ⦃S : Scheme.{u}⦄ (g : yoneda.obj S ⟶ C.space.left.obj) (s : S),
      ∃ i, s ∈ Set.range ((ha i).rep.snd g) := by
    intro S g s
    let gT : S ⟶ T := yoneda.preimage (g ≫ q)
    obtain ⟨i, v, hv⟩ := hcov (gT s)
    refine ⟨i, ?_⟩
    have hgT : yoneda.map gT = g ≫ q := yoneda.map_preimage _
    have hpb1 : IsPullback (yoneda.map ((ha i).rep.fst' g)) (yoneda.map ((ha i).rep.snd g))
        (a i) g := (ha i).rep.isPullback' g
    have hpb2 : IsPullback (yoneda.map ((ha i).rep.fst' g ≫ (P i).toBase))
        (yoneda.map ((ha i).rep.snd g)) (yoneda.map (𝒰.f i)) (yoneda.map gT) := by
      rw [Functor.map_comp, hgT]
      exact hpb1.paste_horiz (hsq i).flip
    have hpb3 : IsPullback (yoneda.map (Limits.pullback.fst (𝒰.f i) gT))
        (yoneda.map (Limits.pullback.snd (𝒰.f i) gT)) (yoneda.map (𝒰.f i)) (yoneda.map gT) :=
      (IsPullback.of_hasPullback (𝒰.f i) gT).map yoneda
    let isoY : yoneda.obj ((ha i).rep.pullback g) ≅ yoneda.obj (Limits.pullback (𝒰.f i) gT) :=
      hpb2.isoIsPullback _ _ hpb3
    let isoS : (ha i).rep.pullback g ≅ Limits.pullback (𝒰.f i) gT := yoneda.preimageIso isoY
    have hinv_snd : isoS.inv ≫ (ha i).rep.snd g = Limits.pullback.snd (𝒰.f i) gT := by
      apply yoneda.map_injective
      rw [Functor.map_comp]
      have hpre : yoneda.map isoS.inv = isoY.inv := yoneda.map_preimage _
      rw [hpre]
      exact hpb2.isoIsPullback_inv_snd _ _ hpb3
    obtain ⟨z, -, hzs⟩ := Scheme.Pullback.exists_preimage_pullback v s hv
    refine ⟨isoS.inv z, ?_⟩
    rw [← Scheme.Hom.comp_apply, hinv_snd, hzs]
  have hZ : Presieve.IsSheaf Scheme.zariskiTopology C.space.left.obj :=
    Presieve.isSheaf_of_le _ (Precoverage.toGrothendieck_mono
      Scheme.zariskiPrecoverage_le_fppfPrecoverage)
      ((CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).1 C.space.left.property.isSheaf)
  obtain ⟨b, hab⟩ := TauCeti.AlgebraicGeometry.exists_yoneda_sigma_desc hZ a
  have hb : Spaces.EtaleAtlas b :=
    .of_sigma (C.space.left.property.representableDiagonal.relativelyRepresentable b) hab ha hs
  let π : EtalePresentation C.space.left.obj := ⟨∐ U, b, hb⟩
  have hf_eq : yoneda.preimage (b ≫ q) = Limits.Sigma.desc (fun i => (P i).toBase ≫ 𝒰.f i) := by
    apply Limits.Sigma.hom_ext
    intro i
    rw [Limits.colimit.ι_desc]
    apply yoneda.map_injective
    rw [Functor.map_comp, yoneda.map_preimage, ← Category.assoc, hab i, (hsq i).w,
      ← Functor.map_comp]
    rfl
  have hflat_i : ∀ i : 𝒰.I₀, Flat ((P i).toBase ≫ 𝒰.f i) := by
    intro i
    have : PrestableFamily (P i).toBase := (P i).prestableFamily
    have : Flat (P i).toBase := inferInstance
    have : Etale (𝒰.f i) := 𝒰.map_prop i
    have : Flat (𝒰.f i) := inferInstance
    exact MorphismProperty.comp_mem @Flat _ _ inferInstance inferInstance
  have hlfp_i : ∀ i : 𝒰.I₀, LocallyOfFinitePresentation ((P i).toBase ≫ 𝒰.f i) := by
    intro i
    have : PrestableFamily (P i).toBase := (P i).prestableFamily
    have : LocallyOfFinitePresentation (P i).toBase := inferInstance
    have : Etale (𝒰.f i) := 𝒰.map_prop i
    have : LocallyOfFinitePresentation (𝒰.f i) := inferInstance
    exact MorphismProperty.comp_mem @LocallyOfFinitePresentation _ _ inferInstance inferInstance
  have hlft_i : ∀ i : 𝒰.I₀, LocallyOfFiniteType ((P i).toBase ≫ 𝒰.f i) := by
    intro i
    have : LocallyOfFinitePresentation ((P i).toBase ≫ 𝒰.f i) := hlfp_i i
    exact inferInstance
  refine ⟨⟨π, ?_⟩, ⟨π, ?_⟩, ⟨π, ?_⟩⟩
  · change Flat (yoneda.preimage (b ≫ q))
    rw [hf_eq]
    have : IsZariskiLocalAtSource @Flat.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
    exact IsZariskiLocalAtSource.sigmaDesc hflat_i
  · change LocallyOfFinitePresentation (yoneda.preimage (b ≫ q))
    rw [hf_eq]
    have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource
    exact IsZariskiLocalAtSource.sigmaDesc hlfp_i
  · change LocallyOfFiniteType (yoneda.preimage (b ≫ q))
    rw [hf_eq]
    have : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource
    exact IsZariskiLocalAtSource.sigmaDesc hlft_i

/-- Any étale cover of `T` pulled back to an affine scheme `S` along `g : S ⟶ T` admits a finite
affine étale refinement `(W_j ⟶ S)` factoring through the cover. -/
private theorem etaleCover_finiteAffineRefinement {T S : Scheme.{u}} [IsAffine S]
    (𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T) (g : S ⟶ T) :
    ∃ (k : ℕ) (idx : Fin k → 𝒰.I₀) (W : Fin k → Scheme.{u})
      (_ : ∀ j, IsAffine (W j)) (w : ∀ j, W j ⟶ S) (h : ∀ j, W j ⟶ 𝒰.X (idx j)),
      (∀ j, Etale (w j)) ∧ (∀ j, w j ≫ g = h j ≫ 𝒰.f (idx j)) ∧
      (⋃ j : Fin k, Set.range (w j)) = Set.univ := by
  classical
  have hcov : ∀ t : T, ∃ i : 𝒰.I₀, ∃ v : 𝒰.X i, 𝒰.f i v = t :=
    fun t => ((Scheme.ofArrows_mem_precoverage_iff _).1 𝒰.mem₀).1 t
  have hpt : ∀ x : S, ∃ (i : 𝒰.I₀) (W : Scheme.{u}) (_ : IsAffine W)
      (w : W ⟶ S) (h : W ⟶ 𝒰.X i),
      Etale w ∧ w ≫ g = h ≫ 𝒰.f i ∧ x ∈ Set.range w := by
    intro x
    obtain ⟨i, v, hv⟩ := hcov (g x)
    let P := Limits.pullback g (𝒰.f i)
    obtain ⟨z, hzx, -⟩ := Scheme.Pullback.exists_preimage_pullback x v hv.symm
    let j := P.affineCover.idx z
    let W := P.affineCover.X j
    let ι : W ⟶ P := P.affineCover.f j
    have : Etale (𝒰.f i) := 𝒰.map_prop i
    have : Etale (Limits.pullback.fst g (𝒰.f i)) := inferInstance
    have : Etale ι := inferInstance
    have hwet : Etale (ι ≫ Limits.pullback.fst g (𝒰.f i)) := inferInstance
    obtain ⟨a, ha⟩ := P.affineCover.covers z
    refine ⟨i, W, inferInstance, ι ≫ Limits.pullback.fst g (𝒰.f i),
      ι ≫ Limits.pullback.snd g (𝒰.f i), hwet, ?_, a, ?_⟩
    · rw [Category.assoc, Limits.pullback.condition, Category.assoc]
    · rw [Scheme.Hom.comp_apply, ha, hzx]
  choose idx₀ W₀ hW₀ w₀ h₀ hwet₀ hcomm₀ hmem₀ using hpt
  have hopen : ∀ x : S, IsOpen (Set.range (w₀ x)) := by
    intro x
    have : Etale (w₀ x) := hwet₀ x
    have : Flat (w₀ x) := inferInstance
    have : LocallyOfFinitePresentation (w₀ x) := inferInstance
    exact (w₀ x).isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : S => Set.range (w₀ x)) hopen
    (fun x _ => Set.mem_iUnion.2 ⟨x, hmem₀ x⟩)
  let e : Fin (Fintype.card {x // x ∈ t}) ≃ {x // x ∈ t} := (Fintype.equivFin {x // x ∈ t}).symm
  refine ⟨Fintype.card {x // x ∈ t}, fun j => idx₀ (e j).1, fun j => W₀ (e j).1,
    fun j => hW₀ (e j).1, fun j => w₀ (e j).1, fun j => h₀ (e j).1,
    fun j => hwet₀ (e j).1, fun j => hcomm₀ (e j).1, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (ht (Set.mem_univ x))
  obtain ⟨hyt, hxy⟩ := Set.mem_iUnion.1 hy
  refine ⟨e.symm ⟨y, hyt⟩, ?_⟩
  have hrange : ∀ a b : S, a = b → x ∈ Set.range (w₀ b) → x ∈ Set.range (w₀ a) := by
    rintro a _ rfl h; exact h
  exact hrange _ _ (by simp) hxy

/-- For any `n`-marked prestable curve family `C` over `T`, its structure morphism is separated. -/
private theorem markedCurveFamily_isSeparatedHom {T : Scheme.{u}} {n : ℕ} (C : MarkedCurveFamily T n) :
    IsSeparatedHom C.space.hom.hom := by
  let q : C.space.left.obj ⟶ yoneda.obj T := C.space.hom.hom
  change MorphismProperty.presheaf @IsClosedImmersion (Limits.pullback.diagonal q)
  have hpb_diag : IsPullback (𝟙 C.space.left.obj) (Limits.pullback.diagonal q)
      (Limits.diag C.space.left.obj)
      (Limits.prod.lift (Limits.pullback.fst q q) (Limits.pullback.snd q q)) := by
    refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk
      (by
        apply Limits.prod.hom_ext
        · simp
        · simp)
      (fun s => s.fst)
      (fun s => by rw [Category.comp_id])
      (fun s => by
        apply Limits.pullback.hom_ext
        · have h := congrArg (· ≫ Limits.prod.fst) s.condition
          simpa using h
        · have h := congrArg (· ≫ Limits.prod.snd) s.condition
          simpa using h)
      (fun s m hm _ => by simpa using hm))
  have hrep : yoneda.relativelyRepresentable (Limits.pullback.diagonal q) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb_diag
      (Spaces.representableDiagonal_iff_diag.1 C.space.left.property.representableDiagonal)
  have hclosed_aff : ∀ {S : Scheme.{u}} [IsAffine S] (s : yoneda.obj S ⟶ Limits.pullback q q),
      IsClosedImmersion (hrep.snd s) := by
    intro S _ s
    obtain ⟨𝒰, h𝒰⟩ := C.etaleLocally
    choose P e₀ he₀ _ using h𝒰
    let e : ∀ i : 𝒰.I₀, Limits.pullback q (yoneda.map (𝒰.f i)) ≅ yoneda.obj (P i).total := e₀
    have he : ∀ i : 𝒰.I₀, (e i).hom ≫ yoneda.map (P i).toBase =
        Limits.pullback.snd q (yoneda.map (𝒰.f i)) := he₀
    let g : S ⟶ T := yoneda.preimage (s ≫ Limits.pullback.fst q q ≫ q)
    have hg1 : s ≫ Limits.pullback.fst q q ≫ q = yoneda.map g := (yoneda.map_preimage _).symm
    have hg2 : s ≫ Limits.pullback.snd q q ≫ q = yoneda.map g := by
      rw [← Limits.pullback.condition, hg1]
    obtain ⟨k, idx, W, hWaff, w, h, hwet, hcomm, hsurj⟩ :=
      etaleCover_finiteAffineRefinement 𝒰 g
    let Wtot : Scheme.{u} := ∐ W
    let wtot : Wtot ⟶ S := Limits.Sigma.desc w
    have hsurj_tot : Surjective wtot := by
      refine ⟨fun x => ?_⟩
      have hx : x ∈ ⋃ j : Fin k, Set.range (w j) := by rw [hsurj]; trivial
      obtain ⟨j, a, ha⟩ := Set.mem_iUnion.1 hx
      refine ⟨Limits.Sigma.ι W j a, ?_⟩
      rw [← Scheme.Hom.comp_apply, Limits.colimit.ι_desc]
      exact ha
    have het_tot : Etale wtot := by
      have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
      exact IsZariskiLocalAtSource.sigmaDesc hwet
    have hflat_tot : Flat wtot := inferInstance
    have hqc_tot : QuasiCompact wtot := by
      rw [quasiCompact_iff_forall_isAffineOpen]
      intro V hV
      have hpre : wtot ⁻¹' (V : Set S) =
          ⋃ j : Fin k, (Limits.Sigma.ι W j) '' (w j ⁻¹' (V : Set S)) := by
        ext z
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
        constructor
        · intro hz
          let j : Fin k := (AlgebraicGeometry.sigmaOpenCover W).idx z
          obtain ⟨a, ha⟩ := (AlgebraicGeometry.sigmaOpenCover W).covers z
          change W j at a
          change Limits.Sigma.ι W j a = z at ha
          refine ⟨j, a, ?_, ha⟩
          have hcomp : wtot (Limits.Sigma.ι W j a) = w j a := by
            rw [← Scheme.Hom.comp_apply, Limits.colimit.ι_desc]
            rfl
          rwa [← hcomp, ha]
        · rintro ⟨j, a, ha, rfl⟩
          have hcomp : wtot (Limits.Sigma.ι W j a) = w j a := by
            rw [← Scheme.Hom.comp_apply, Limits.colimit.ι_desc]
            rfl
          rwa [hcomp]
      change IsCompact (wtot ⁻¹' (V : Set S))
      rw [hpre]
      refine isCompact_iUnion fun j => ?_
      have : IsAffine (W j) := hWaff j
      have : QuasiCompact (w j) := inferInstance
      have hkc : IsCompact (w j ⁻¹' (V : Set S)) :=
        quasiCompact_iff_forall_isAffineOpen.1 inferInstance V hV
      exact hkc.image (Limits.Sigma.ι W j).continuous
    have hpb_j : ∀ j : Fin k,
        IsClosedImmersion (Limits.pullback.snd (hrep.snd s) (w j)) := by
      intro j
      let i := idx j
      let eP := e i
      have hq_fst : yoneda.map (w j) ≫ s ≫ Limits.pullback.fst q q ≫ q =
          yoneda.map (h j) ≫ yoneda.map (𝒰.f i) := by
        rw [hg1, ← Functor.map_comp, hcomm j, Functor.map_comp]
      have hq_snd : yoneda.map (w j) ≫ s ≫ Limits.pullback.snd q q ≫ q =
          yoneda.map (h j) ≫ yoneda.map (𝒰.f i) := by
        rw [hg2, ← Functor.map_comp, hcomm j, Functor.map_comp]
      let f₁ : yoneda.obj (W j) ⟶ yoneda.obj (P i).total :=
        Limits.pullback.lift (yoneda.map (w j) ≫ s ≫ Limits.pullback.fst q q) (yoneda.map (h j))
          (by simpa [Category.assoc] using hq_fst) ≫ eP.hom
      let f₂ : yoneda.obj (W j) ⟶ yoneda.obj (P i).total :=
        Limits.pullback.lift (yoneda.map (w j) ≫ s ≫ Limits.pullback.snd q q) (yoneda.map (h j))
          (by simpa [Category.assoc] using hq_snd) ≫ eP.hom
      have hf_eq : f₁ ≫ yoneda.map (P i).toBase = f₂ ≫ yoneda.map (P i).toBase := by
        simp only [f₁, f₂, eP, Category.assoc, he i, Limits.pullback.lift_snd]
      let sP : yoneda.obj (W j) ⟶ Limits.pullback (yoneda.map (P i).toBase) (yoneda.map (P i).toBase) :=
        Limits.pullback.lift f₁ f₂ hf_eq
      have hsepP : IsSeparatedHom (yoneda.map (P i).toBase) := by
        have : PrestableFamily (P i).toBase := (P i).prestableFamily
        have : IsProper (P i).toBase := inferInstance
        have : IsSeparated (P i).toBase := inferInstance
        exact ((scheme_agreement (P i).toBase).2.2.2.2.2.1).2 inferInstance
      let φ : Limits.pullback (yoneda.map (P i).toBase) (yoneda.map (P i).toBase) ⟶
          Limits.pullback q q :=
        Limits.pullback.lift
          (Limits.pullback.fst _ _ ≫ eP.inv ≫ Limits.pullback.fst q (yoneda.map (𝒰.f i)))
          (Limits.pullback.snd _ _ ≫ eP.inv ≫ Limits.pullback.fst q (yoneda.map (𝒰.f i)))
          (by
            have heinv : eP.inv ≫ Limits.pullback.snd q (yoneda.map (𝒰.f i)) =
                yoneda.map (P i).toBase := by
              rw [← he i, Iso.inv_hom_id_assoc]
            simp only [Category.assoc, Limits.pullback.condition]
            rw [← Category.assoc eP.inv, heinv, ← Category.assoc, Limits.pullback.condition,
              Category.assoc])
      have hsP_comp : sP ≫ φ = yoneda.map (w j) ≫ s := by
        apply Limits.pullback.hom_ext
        · simp [sP, φ, f₁, Category.assoc]
        · simp [sP, φ, f₂, Category.assoc]
      have hpb_diagP : IsPullback (eP.inv ≫ Limits.pullback.fst q (yoneda.map (𝒰.f i)))
          (Limits.pullback.diagonal (yoneda.map (P i).toBase))
          (Limits.pullback.diagonal q) φ := by
        have heinv : eP.inv ≫ Limits.pullback.snd q (yoneda.map (𝒰.f i)) =
            yoneda.map (P i).toBase := by
          dsimp only [eP]
          rw [← he i, Iso.inv_hom_id_assoc]
        let liftC (c : Limits.PullbackCone (Limits.pullback.diagonal q) φ) :
            c.pt ⟶ Limits.pullback q (yoneda.map (𝒰.f i)) :=
          Limits.pullback.lift c.fst
            (c.snd ≫ Limits.pullback.fst _ _ ≫ yoneda.map (P i).toBase)
            (by
              have h1 := congrArg (· ≫ Limits.pullback.fst q q) c.condition
              simp only [Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id,
                Limits.pullback.lift_fst, φ] at h1
              have heinv' : eP.inv ≫ Limits.pullback.snd q (yoneda.map (𝒰.f i)) ≫
                  yoneda.map (𝒰.f i) =
                  yoneda.map (P i).toBase ≫ yoneda.map (𝒰.f i) := by
                rw [← Category.assoc, heinv]
              rw [h1]
              simp only [Category.assoc, Limits.pullback.condition, heinv',
                Limits.pullback.condition_assoc])
        refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk
          (by apply Limits.pullback.hom_ext <;> simp [φ])
          (fun c => liftC c ≫ eP.hom)
          (fun c => by simp [liftC, Category.assoc])
          (fun c => by
            apply Limits.pullback.hom_ext
            · have h1 := congrArg (· ≫ Limits.pullback.fst q q) c.condition
              simp only [Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id,
                Limits.pullback.lift_fst, φ] at h1
              have hdiag : Limits.pullback.diagonal (yoneda.map (P i).toBase) ≫
                  Limits.pullback.fst _ _ = 𝟙 _ := Limits.pullback.diagonal_fst _
              calc (liftC c ≫ eP.hom) ≫ Limits.pullback.diagonal (yoneda.map (P i).toBase) ≫
                    Limits.pullback.fst _ _
                _ = liftC c ≫ eP.hom := by rw [hdiag, Category.comp_id]
                _ = c.snd ≫ Limits.pullback.fst _ _ := by
                    rw [← Iso.eq_comp_inv]
                    apply Limits.pullback.hom_ext
                    · simp [liftC, h1]
                    · simp [liftC, Category.assoc, heinv]
            · have h2 := congrArg (· ≫ Limits.pullback.snd q q) c.condition
              simp only [Category.assoc, Limits.pullback.diagonal_snd, Category.comp_id,
                Limits.pullback.lift_snd, φ] at h2
              have hdiag : Limits.pullback.diagonal (yoneda.map (P i).toBase) ≫
                  Limits.pullback.snd _ _ = 𝟙 _ := Limits.pullback.diagonal_snd _
              calc (liftC c ≫ eP.hom) ≫ Limits.pullback.diagonal (yoneda.map (P i).toBase) ≫
                    Limits.pullback.snd _ _
                _ = liftC c ≫ eP.hom := by rw [hdiag, Category.comp_id]
                _ = c.snd ≫ Limits.pullback.snd _ _ := by
                    rw [← Iso.eq_comp_inv]
                    apply Limits.pullback.hom_ext
                    · simp [liftC, h2]
                    · simp [liftC, Category.assoc, heinv, Limits.pullback.condition])
          (fun c m hm1 hm2 => by
            rw [← Iso.comp_inv_eq]
            apply Limits.pullback.hom_ext
            · simpa [liftC, Category.assoc] using hm1
            · simp only [liftC, Category.assoc, heinv, Limits.pullback.lift_snd]
              have h2 := congrArg (· ≫ Limits.pullback.fst _ _ ≫ yoneda.map (P i).toBase) hm2
              simpa [Category.assoc, Limits.pullback.diagonal_fst] using h2))
      have hpb_j_sq : IsPullback
          (yoneda.map (Limits.pullback.fst (hrep.snd s) (w j)) ≫ hrep.fst s)
          (yoneda.map (Limits.pullback.snd (hrep.snd s) (w j)))
          (Limits.pullback.diagonal q) (sP ≫ φ) := by
        rw [hsP_comp]
        exact ((IsPullback.of_hasPullback (hrep.snd s) (w j)).map yoneda).paste_horiz
          (hrep.isPullback s)
      have hpb_P_sq := IsPullback.of_right' hpb_j_sq hpb_diagP
      exact hsepP.property sP _ _ hpb_P_sq
    refine MorphismProperty.of_pullback_fst_of_descendsAlong
      (P := @IsClosedImmersion) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (f := wtot) (g := hrep.snd s) ⟨⟨hsurj_tot, hflat_tot⟩, hqc_tot⟩ ?_
    refine IsZariskiLocalAtTarget.of_openCover (AlgebraicGeometry.sigmaOpenCover W) ?_
    intro j
    have hpb_tot : IsPullback
        (Limits.pullback.fst (Limits.pullback.fst wtot (hrep.snd s)) (Limits.Sigma.ι W j) ≫
          Limits.pullback.snd wtot (hrep.snd s))
        (Limits.pullback.snd (Limits.pullback.fst wtot (hrep.snd s)) (Limits.Sigma.ι W j))
        (hrep.snd s) (w j) := by
      have h1 := (IsPullback.of_hasPullback (Limits.pullback.fst wtot (hrep.snd s))
        (Limits.Sigma.ι W j)).paste_horiz (IsPullback.of_hasPullback wtot (hrep.snd s)).flip
      simpa [wtot] using h1
    change IsClosedImmersion
      (Limits.pullback.snd (Limits.pullback.fst wtot (hrep.snd s)) (Limits.Sigma.ι W j))
    rw [← hpb_tot.isoPullback_hom_snd]
    have : IsClosedImmersion (Limits.pullback.snd (hrep.snd s) (w j)) := hpb_j j
    infer_instance
  refine MorphismProperty.relative_of_snd hrep fun S s => ?_
  refine IsZariskiLocalAtTarget.of_openCover S.affineCover fun j => ?_
  have hpb_aff : IsPullback
      (yoneda.map (Limits.pullback.fst (hrep.snd s) (S.affineCover.f j)) ≫ hrep.fst s)
      (yoneda.map (Limits.pullback.snd (hrep.snd s) (S.affineCover.f j)))
      (Limits.pullback.diagonal q) (yoneda.map (S.affineCover.f j) ≫ s) :=
    ((IsPullback.of_hasPullback (hrep.snd s) (S.affineCover.f j)).map yoneda).paste_horiz
      (hrep.isPullback s)
  let h_iso := hpb_aff.isoIsPullback _ _ (hrep.isPullback (yoneda.map (S.affineCover.f j) ≫ s))
  let e_aff := yoneda.preimageIso h_iso
  have hcomm_aff : e_aff.hom ≫ hrep.snd (yoneda.map (S.affineCover.f j) ≫ s) =
      Limits.pullback.snd (hrep.snd s) (S.affineCover.f j) := by
    apply yoneda.map_injective
    rw [Functor.map_comp]
    have hpre : yoneda.map e_aff.hom = h_iso.hom := yoneda.map_preimage _
    rw [hpre]
    exact hpb_aff.isoIsPullback_hom_snd _ _ (hrep.isPullback _)
  change IsClosedImmersion (Limits.pullback.snd (hrep.snd s) (S.affineCover.f j))
  rw [← hcomm_aff]
  have : IsClosedImmersion (hrep.snd (yoneda.map (S.affineCover.f j) ≫ s)) :=
    hclosed_aff (yoneda.map (S.affineCover.f j) ≫ s)
  infer_instance

/-- For any `n`-marked prestable curve family `C` over `T`, its structure morphism is
quasi-compact. -/
private theorem markedCurveFamily_isQuasiCompactHom {T : Scheme.{u}} {n : ℕ} (C : MarkedCurveFamily T n) :
    IsQuasiCompactHom C.space.hom.hom := by
  let q : C.space.left.obj ⟶ yoneda.obj T := C.space.hom.hom
  change ∀ (V : Scheme.{u}) (_ : IsAffine V) (s : V ⟶ T),
    CompactSpace (Points (Limits.pullback q (yoneda.map s)))
  intro V _ s
  obtain ⟨𝒰, h𝒰⟩ := C.etaleLocally
  choose P e₀ he₀ _ using h𝒰
  let e : ∀ i : 𝒰.I₀, Limits.pullback q (yoneda.map (𝒰.f i)) ≅ yoneda.obj (P i).total := e₀
  have he : ∀ i : 𝒰.I₀, (e i).hom ≫ yoneda.map (P i).toBase =
      Limits.pullback.snd q (yoneda.map (𝒰.f i)) := he₀
  obtain ⟨k, idx, W, hWaff, w, h, _, hcomm, hsurj⟩ :=
    etaleCover_finiteAffineRefinement 𝒰 s
  let E : Fin k → SchemePresheaf.{u} :=
    fun j => Limits.pullback (yoneda.map (P (idx j)).toBase) (yoneda.map (h j))
  have heinv : ∀ i : 𝒰.I₀,
      (e i).inv ≫ Limits.pullback.snd q (yoneda.map (𝒰.f i)) = yoneda.map (P i).toBase := by
    intro i
    rw [← he i, Iso.inv_hom_id_assoc]
  let p : ∀ j : Fin k, E j ⟶ Limits.pullback q (yoneda.map s) := fun j =>
    Limits.pullback.lift
      (Limits.pullback.fst (yoneda.map (P (idx j)).toBase) (yoneda.map (h j)) ≫
        (e (idx j)).inv ≫ Limits.pullback.fst q (yoneda.map (𝒰.f (idx j))))
      (Limits.pullback.snd (yoneda.map (P (idx j)).toBase) (yoneda.map (h j)) ≫
        yoneda.map (w j))
      (by
        simp only [Category.assoc]
        rw [Limits.pullback.condition, ← Category.assoc (e (idx j)).inv, heinv (idx j),
          ← Category.assoc, Limits.pullback.condition, Category.assoc, ← Functor.map_comp,
          ← hcomm j, Functor.map_comp])
  have hcpt_E : ∀ j : Fin k, CompactSpace (Points (E j)) := by
    intro j
    have : PrestableFamily (P (idx j)).toBase := (P (idx j)).prestableFamily
    have : IsProper (P (idx j)).toBase := inferInstance
    have : QuasiCompact (P (idx j)).toBase := inferInstance
    have hqcP : IsQuasiCompactHom (yoneda.map (P (idx j)).toBase) :=
      ((scheme_agreement (P (idx j)).toBase).2.2.2.2.2.2.1).2 inferInstance
    exact hqcP (W j) (hWaff j) (h j)
  have huniv : (Set.univ : Set (Points (Limits.pullback q (yoneda.map s)))) =
      ⋃ j : Fin k, Set.range (Points.map (p j)) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
    obtain ⟨a, rfl⟩ := Points.exists_rep x
    let a' : yoneda.obj a.S ⟶ Limits.pullback q (yoneda.map s) := yonedaEquiv.symm a.x
    let v₀ : a.S ⟶ V := yoneda.preimage (a' ≫ Limits.pullback.snd q (yoneda.map s))
    have hv₀ : yoneda.map v₀ = a' ≫ Limits.pullback.snd q (yoneda.map s) := yoneda.map_preimage _
    obtain ⟨K, hK, ⟨eS⟩⟩ := a.isSpecOfField
    let _ := hK.toField
    let eS' : a.S ≅ Spec (CommRingCat.of K) := eS
    let ptS : a.S := eS'.inv default
    have hv_mem : v₀ ptS ∈ ⋃ j : Fin k, Set.range (w j) := by rw [hsurj]; trivial
    obtain ⟨j, w₀, hw₀⟩ := Set.mem_iUnion.1 hv_mem
    let Z := Limits.pullback v₀ (w j)
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback ptS w₀ hw₀.symm
    let L := Spec (Z.residueField z)
    have hL : IsSpecOfField L := ⟨Z.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let lS : L ⟶ a.S := Z.fromSpecResidueField z ≫ Limits.pullback.fst v₀ (w j)
    let lW : L ⟶ W j := Z.fromSpecResidueField z ≫ Limits.pullback.snd v₀ (w j)
    have hl : lS ≫ v₀ = lW ≫ w j := by
      simp only [lS, lW, Category.assoc, Limits.pullback.condition]
    have hcond1 : (yoneda.map lS ≫ a' ≫ Limits.pullback.fst q (yoneda.map s)) ≫ q =
        yoneda.map (lW ≫ h j) ≫ yoneda.map (𝒰.f (idx j)) := by
      rw [Category.assoc, Category.assoc, Limits.pullback.condition, ← Category.assoc a', ← hv₀,
        ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      rw [← Category.assoc lS, hl, Category.assoc, hcomm j, Category.assoc]
      simp only [lW, Category.assoc]
    let toP : yoneda.obj L ⟶ yoneda.obj (P (idx j)).total :=
      Limits.pullback.lift (yoneda.map lS ≫ a' ≫ Limits.pullback.fst q (yoneda.map s))
        (yoneda.map (lW ≫ h j)) hcond1 ≫ (e (idx j)).hom
    have hcond2 : toP ≫ yoneda.map (P (idx j)).toBase = yoneda.map lW ≫ yoneda.map (h j) := by
      dsimp only [toP]
      rw [Category.assoc, he (idx j), Limits.pullback.lift_snd, Functor.map_comp]
    let aL : yoneda.obj L ⟶ E j := Limits.pullback.lift toP (yoneda.map lW) hcond2
    have haL_comp : aL ≫ p j = yoneda.map lS ≫ a' := by
      apply Limits.pullback.hom_ext
      · simp only [aL, p, toP, Category.assoc, Limits.pullback.lift_fst,
          Limits.pullback.lift_fst_assoc, Iso.hom_inv_id_assoc]
      · simp only [aL, p, Category.assoc, Limits.pullback.lift_snd,
          Limits.pullback.lift_snd_assoc]
        rw [← Functor.map_comp, ← hl, Functor.map_comp, hv₀]
    refine ⟨j, Points.mk ⟨L, hL, yonedaEquiv aL⟩, ?_⟩
    rw [Points.map_mk]
    refine Points.sound ⟨L, hL, 𝟙 L, lS, ?_⟩
    have h1 : (Limits.pullback q (yoneda.map s)).map (𝟙 L).op ((p j).app (op L) (yonedaEquiv aL)) =
        yonedaEquiv (aL ≫ p j) := by
      simp [yonedaEquiv]
    have h2 : (Limits.pullback q (yoneda.map s)).map lS.op a.x =
        yonedaEquiv (yoneda.map lS ≫ a') := by
      rw [yonedaEquiv_comp]
      simp [a', yonedaEquiv]
    rw [h1, h2, haL_comp]
  refine ⟨?_⟩
  rw [huniv]
  refine isCompact_iUnion fun j => ?_
  have := hcpt_E j
  exact isCompact_range (pointsMap_continuous (p j))

/-- For any `n`-marked prestable curve family `C` over `T`, its structure morphism is
universally closed. -/
private theorem markedCurveFamily_isUniversallyClosedHom {T : Scheme.{u}} {n : ℕ}
    (C : MarkedCurveFamily T n) :
    IsUniversallyClosedHom C.space.hom.hom := by
  let q : C.space.left.obj ⟶ yoneda.obj T := C.space.hom.hom
  change ∀ (T' : Scheme.{u}) (s : T' ⟶ T),
    IsClosedMap (Points.map (Limits.pullback.snd q (yoneda.map s)))
  intro T' s K hK
  obtain ⟨𝒰, h𝒰⟩ := C.etaleLocally
  choose P e₀ he₀ _ using h𝒰
  let e : ∀ i : 𝒰.I₀, Limits.pullback q (yoneda.map (𝒰.f i)) ≅ yoneda.obj (P i).total := e₀
  have he : ∀ i : 𝒰.I₀, (e i).hom ≫ yoneda.map (P i).toBase =
      Limits.pullback.snd q (yoneda.map (𝒰.f i)) := he₀
  have hcov : ∀ t : T, ∃ i : 𝒰.I₀, ∃ v : 𝒰.X i, 𝒰.f i v = t :=
    fun t => ((Scheme.ofArrows_mem_precoverage_iff _).1 𝒰.mem₀).1 t
  have heinv : ∀ i : 𝒰.I₀,
      (e i).inv ≫ Limits.pullback.snd q (yoneda.map (𝒰.f i)) = yoneda.map (P i).toBase := by
    intro i
    rw [← he i, Iso.inv_hom_id_assoc]
  let A : Set (Points (yoneda.obj T')) :=
    Points.map (Limits.pullback.snd q (yoneda.map s)) '' K
  change IsClosed A
  rw [isClosed_iSup_iff]
  intro U
  rw [isClosed_iSup_iff]
  intro u
  rw [isClosed_coinduced]
  let v : U ⟶ T' := yoneda.preimage u
  have hv : yoneda.map v = u := yoneda.map_preimage u
  let B : Set U := (fun y : U => Points.map u (schemePoint U y)) ⁻¹' A
  change IsClosed B
  have hopen_compl : IsOpen Bᶜ := by
    have hcov_U : ∀ i : 𝒰.I₀,
        let Uᵢ := Limits.pullback (v ≫ s) (𝒰.f i)
        let fᵢ : Uᵢ ⟶ U := Limits.pullback.fst (v ≫ s) (𝒰.f i)
        IsClosed (fᵢ ⁻¹' B) := by
      intro i
      let Uᵢ := Limits.pullback (v ≫ s) (𝒰.f i)
      let fᵢ : Uᵢ ⟶ U := Limits.pullback.fst (v ≫ s) (𝒰.f i)
      let hᵢ : Uᵢ ⟶ 𝒰.X i := Limits.pullback.snd (v ≫ s) (𝒰.f i)
      have hcomm : fᵢ ≫ v ≫ s = hᵢ ≫ 𝒰.f i := Limits.pullback.condition
      let Eᵢ := Limits.pullback (yoneda.map (P i).toBase) (yoneda.map hᵢ)
      let pᵢ : Eᵢ ⟶ Limits.pullback q (yoneda.map s) :=
        Limits.pullback.lift
          (Limits.pullback.fst (yoneda.map (P i).toBase) (yoneda.map hᵢ) ≫
            (e i).inv ≫ Limits.pullback.fst q (yoneda.map (𝒰.f i)))
          (Limits.pullback.snd (yoneda.map (P i).toBase) (yoneda.map hᵢ) ≫
            yoneda.map (fᵢ ≫ v))
          (by
            simp only [Category.assoc]
            rw [Limits.pullback.condition, ← Category.assoc (e i).inv, heinv i, ← Category.assoc,
              Limits.pullback.condition, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
              Category.assoc, hcomm])
      have hpre_eq : fᵢ ⁻¹' B =
          (fun y : Uᵢ => schemePoint Uᵢ y) ⁻¹'
            (Points.map (Limits.pullback.snd (yoneda.map (P i).toBase) (yoneda.map hᵢ)) ''
              (Points.map pᵢ ⁻¹' K)) := by
        ext y
        simp only [B, A, Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨x, hxK, hxeq⟩
          obtain ⟨a, rfl⟩ := Points.exists_rep x
          have hmap_y : Points.map u (schemePoint U (fᵢ y)) =
              Points.map (yoneda.map (fᵢ ≫ v)) (schemePoint Uᵢ y) := by
            rw [← hv, Functor.map_comp, pointsMap_comp]
            congr 1
            simp only [HodgeAtoms.Stack.schemePoint_eq, Points.map_mk]
            refine Points.sound ⟨Spec (Uᵢ.residueField y),
              ⟨Uᵢ.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              Spec.map (fᵢ.residueFieldMap y), 𝟙 _, ?_⟩
            simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
              Category.id_comp]
            exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField fᵢ y
          rw [hmap_y] at hxeq
          obtain ⟨L, hL, j₁, j₂, heqL⟩ :=
            (points_mk_eq_iff (X := yoneda.obj T')
              (a := ⟨a.S, a.isSpecOfField,
                (Limits.pullback.snd q (yoneda.map s)).app (op a.S) a.x⟩)
              (b := ⟨Spec (Uᵢ.residueField y),
                ⟨Uᵢ.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
                (yoneda.map (fᵢ ≫ v)).app (op (Spec (Uᵢ.residueField y)))
                  (Uᵢ.fromSpecResidueField y)⟩)).1 (by
                    simpa only [HodgeAtoms.Stack.schemePoint_eq, Points.map_mk] using hxeq)
          let a' : yoneda.obj a.S ⟶ Limits.pullback q (yoneda.map s) := yonedaEquiv.symm a.x
          let lU : L ⟶ Uᵢ := j₂ ≫ Uᵢ.fromSpecResidueField y
          have hl : yoneda.map j₁ ≫ a' ≫ Limits.pullback.snd q (yoneda.map s) =
              yoneda.map (lU ≫ fᵢ ≫ v) := by
            apply yonedaEquiv.injective
            have hL1 : yonedaEquiv (yoneda.map j₁ ≫ a' ≫ Limits.pullback.snd q (yoneda.map s)) =
                (yoneda.obj T').map j₁.op
                  ((Limits.pullback.snd q (yoneda.map s)).app (op a.S) a.x) := by
              rw [← Category.assoc, yonedaEquiv_comp, yonedaEquiv_comp]
              simp [a', yonedaEquiv]
            rw [hL1, heqL]
            simp [lU, yonedaEquiv]
          have hcond1 : (yoneda.map j₁ ≫ a' ≫ Limits.pullback.fst q (yoneda.map s)) ≫ q =
              yoneda.map (lU ≫ hᵢ) ≫ yoneda.map (𝒰.f i) := by
            rw [Category.assoc, Category.assoc, Limits.pullback.condition, ← Category.assoc a',
              ← Category.assoc (yoneda.map j₁), hl, ← Functor.map_comp, ← Functor.map_comp]
            congr 1
            simp only [Category.assoc, hcomm]
          let toP : yoneda.obj L ⟶ yoneda.obj (P i).total :=
            Limits.pullback.lift (yoneda.map j₁ ≫ a' ≫ Limits.pullback.fst q (yoneda.map s))
              (yoneda.map (lU ≫ hᵢ)) hcond1 ≫ (e i).hom
          have hcond2 : toP ≫ yoneda.map (P i).toBase = yoneda.map lU ≫ yoneda.map hᵢ := by
            dsimp only [toP]
            rw [Category.assoc, he i, Limits.pullback.lift_snd, Functor.map_comp]
          let zL : yoneda.obj L ⟶ Eᵢ := Limits.pullback.lift toP (yoneda.map lU) hcond2
          have hz_p : zL ≫ pᵢ = yoneda.map j₁ ≫ a' := by
            apply Limits.pullback.hom_ext
            · simp only [zL, pᵢ, toP, Category.assoc, Limits.pullback.lift_fst,
                Limits.pullback.lift_fst_assoc, Iso.hom_inv_id_assoc]
            · simp only [zL, pᵢ, Category.assoc, Limits.pullback.lift_snd,
                Limits.pullback.lift_snd_assoc]
              rw [← Functor.map_comp, hl]
          let zPt : Points Eᵢ := Points.mk ⟨L, hL, yonedaEquiv zL⟩
          have hzK : Points.map pᵢ zPt = Points.mk a := by
            dsimp only [zPt]
            rw [Points.map_mk]
            refine Points.sound ⟨L, hL, 𝟙 L, j₁, ?_⟩
            have h1 : (Limits.pullback q (yoneda.map s)).map (𝟙 L).op
                (pᵢ.app (op L) (yonedaEquiv zL)) = yonedaEquiv (zL ≫ pᵢ) := by
              simp [yonedaEquiv]
            have h2 : (Limits.pullback q (yoneda.map s)).map j₁.op a.x =
                yonedaEquiv (yoneda.map j₁ ≫ a') := by
              rw [yonedaEquiv_comp]
              simp [a', yonedaEquiv]
            rw [h1, h2, hz_p]
          have hzY : Points.map (Limits.pullback.snd (yoneda.map (P i).toBase) (yoneda.map hᵢ))
              zPt = schemePoint Uᵢ y := by
            simp only [zPt, HodgeAtoms.Stack.schemePoint_eq, Points.map_mk]
            refine Points.sound ⟨L, hL, 𝟙 L, j₂, ?_⟩
            have h1 : (yoneda.obj Uᵢ).map (𝟙 L).op
                ((Limits.pullback.snd (yoneda.map (P i).toBase) (yoneda.map hᵢ)).app (op L)
                  (yonedaEquiv zL)) =
                yonedaEquiv (zL ≫ Limits.pullback.snd (yoneda.map (P i).toBase) (yoneda.map hᵢ)) := by
              simp [yonedaEquiv]
            rw [h1]
            simp [zL, lU, yonedaEquiv]
          exact ⟨zPt, by rw [hzK]; exact hxK, hzY⟩
        · rintro ⟨z, hzK, hzy⟩
          refine ⟨Points.map pᵢ z, hzK, ?_⟩
          rw [← pointsMap_comp]
          have hps : pᵢ ≫ Limits.pullback.snd q (yoneda.map s) =
              Limits.pullback.snd (yoneda.map (P i).toBase) (yoneda.map hᵢ) ≫
                yoneda.map (fᵢ ≫ v) := by
            simp [pᵢ]
          rw [hps, pointsMap_comp, hzy, Functor.map_comp, pointsMap_comp, hv]
          congr 1
          simp only [HodgeAtoms.Stack.schemePoint_eq, Points.map_mk]
          refine Points.sound ⟨Spec (Uᵢ.residueField y),
            ⟨Uᵢ.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            𝟙 _, Spec.map (fᵢ.residueFieldMap y), ?_⟩
          simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
            Category.id_comp]
          exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField fᵢ y).symm
      dsimp only
      rw [hpre_eq]
      have hK' : IsClosed (Points.map pᵢ ⁻¹' K) := hK.preimage (pointsMap_continuous pᵢ)
      have hucP : IsUniversallyClosedHom (yoneda.map (P i).toBase) := by
        have : PrestableFamily (P i).toBase := (P i).prestableFamily
        have : IsProper (P i).toBase := inferInstance
        have : UniversallyClosed (P i).toBase := inferInstance
        exact ((scheme_agreement (P i).toBase).2.2.2.2.2.2.2.1).2 inferInstance
      have hcl : IsClosed (Points.map (Limits.pullback.snd (yoneda.map (P i).toBase) (yoneda.map hᵢ)) ''
          (Points.map pᵢ ⁻¹' K)) := hucP Uᵢ hᵢ _ hK'
      have hcont_sp : Continuous (schemePoint Uᵢ) := by
        have : (fun y : Uᵢ => Points.map (𝟙 (yoneda.obj Uᵢ)) (schemePoint Uᵢ y)) = schemePoint Uᵢ :=
          funext fun y => pointsMap_id _ _
        exact this ▸ continuous_iSup_rng (i := Uᵢ) (continuous_iSup_rng (i := 𝟙 _)
          continuous_coinduced_rng)
      exact hcl.preimage hcont_sp
    have hcompl_eq : Bᶜ = ⋃ i : 𝒰.I₀,
        (Limits.pullback.fst (v ≫ s) (𝒰.f i)) '' ((Limits.pullback.fst (v ≫ s) (𝒰.f i)) ⁻¹' Bᶜ) := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
      constructor
      · intro hy
        obtain ⟨i, w, hw⟩ := hcov ((v ≫ s) y)
        obtain ⟨z, hzy, -⟩ := Scheme.Pullback.exists_preimage_pullback y w hw.symm
        exact ⟨i, z, by rwa [hzy], hzy⟩
      · rintro ⟨i, z, hz, rfl⟩
        exact hz
    rw [hcompl_eq]
    refine isOpen_iUnion fun i => ?_
    have : Etale (𝒰.f i) := 𝒰.map_prop i
    have : Etale (Limits.pullback.fst (v ≫ s) (𝒰.f i)) := inferInstance
    have : Flat (Limits.pullback.fst (v ≫ s) (𝒰.f i)) := inferInstance
    have : LocallyOfFinitePresentation (Limits.pullback.fst (v ≫ s) (𝒰.f i)) := inferInstance
    exact (Limits.pullback.fst (v ≫ s) (𝒰.f i)).isOpenMap _ (hcov_U i).isOpen_compl
  exact isOpen_compl_iff.1 hopen_compl

/-- The test fibre obtained by adding an arbitrary section is represented by the original family.
The representing projection is proper, flat and locally of finite presentation. -/
@[blueprint "prestable_curve_section_fibres"]
theorem markedCurveSectionData_hasUniversalFibres (n : ℕ) :
    HasUniversalPrestableFibres (markedCurveSectionData.{u} n) := by
  intro T t
  rcases markedCurveSectionData_spaceRep n T t with ⟨R, e, hbase, hmark⟩
  let x := (t.app ⟨op T⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  let C : MarkedCurveFamily T n := MarkedCurveSections.familyOf x
  let q : C.space.left.obj ⟶ yoneda.obj T := C.space.hom.hom
  let q' : R.space ⟶ yoneda.obj T := R.toBase
  let e' : C.space.left.obj ≅ R.space := e
  have hbase' : e'.hom ≫ q' = q := hbase
  have hbase_inv : e'.inv ≫ q = q' := by
    rw [← hbase', Iso.inv_hom_id_assoc]
  obtain ⟨hFlatC, hLFPC, hLFTC⟩ := markedCurveFamily_holdsViaSome C
  have hSepC : IsSeparatedHom q := markedCurveFamily_isSeparatedHom C
  have hQCC : IsQuasiCompactHom q := markedCurveFamily_isQuasiCompactHom C
  have hUCC : IsUniversallyClosedHom q := markedCurveFamily_isUniversallyClosedHom C
  have hsome_iso : ∀ {Q : MorphismProperty Scheme.{u}},
      HoldsViaSome Q q → HoldsViaSome Q q' := by
    rintro Q ⟨π, hQ⟩
    refine ⟨⟨π.U, π.a ≫ e'.hom, π.isEtaleAtlas.comp_iso e'⟩, ?_⟩
    rw [Category.assoc, hbase']
    exact hQ
  have hProper : IsProperHom q' := by
    refine ⟨?_, ⟨?_, hsome_iso hLFTC⟩, ?_⟩
    · unfold IsSeparatedHom at hSepC ⊢
      let pbIso : Limits.pullback q q ≅ Limits.pullback q' q' := asIso
        (Limits.pullback.map q q q' q' e'.hom e'.hom (𝟙 (yoneda.obj T))
          (by rw [Category.comp_id, hbase']) (by rw [Category.comp_id, hbase']))
      have hdiag : e'.hom ≫ Limits.pullback.diagonal q' =
          Limits.pullback.diagonal q ≫ pbIso.hom := by
        apply Limits.pullback.hom_ext <;> simp [pbIso]
      have : (MorphismProperty.presheaf @IsClosedImmersion).RespectsIso :=
        MorphismProperty.relative_respectsIso (P := @IsClosedImmersion) (F := yoneda)
      exact (MorphismProperty.arrow_mk_iso_iff
        (P := MorphismProperty.presheaf @IsClosedImmersion)
        (Arrow.isoMk e' pbIso hdiag)).1 hSepC
    · intro V hV s
      let pbIso : Limits.pullback q (yoneda.map s) ≅ Limits.pullback q' (yoneda.map s) := asIso
        (Limits.pullback.map q (yoneda.map s) q' (yoneda.map s) e'.hom (𝟙 _) (𝟙 (yoneda.obj T))
          (by rw [Category.comp_id, hbase']) (by simp))
      exact @Homeomorph.compactSpace _ _ _ _ (hQCC V hV s)
        (pointsMap_isHomeomorph pbIso.hom).homeomorph
    · intro T' s
      let pbIso : Limits.pullback q' (yoneda.map s) ≅ Limits.pullback q (yoneda.map s) := asIso
        (Limits.pullback.map q' (yoneda.map s) q (yoneda.map s) e'.inv (𝟙 _) (𝟙 (yoneda.obj T))
          (by rw [Category.comp_id, hbase_inv]) (by simp))
      have hproj : pbIso.hom ≫ Limits.pullback.snd q (yoneda.map s) =
          Limits.pullback.snd q' (yoneda.map s) := by
        simp [pbIso]
      have hcomp : Points.map (Limits.pullback.snd q (yoneda.map s)) ∘
          Points.map pbIso.hom = Points.map (Limits.pullback.snd q' (yoneda.map s)) := by
        funext z
        change Points.map _ (Points.map _ z) = _
        rw [← pointsMap_comp, hproj]
      rw [← hcomp]
      exact (hUCC T' s).comp (pointsMap_isHomeomorph pbIso.hom).homeomorph.isClosedMap
  exact ⟨R, e, hbase, hProper, hsome_iso hFlatC, hsome_iso hLFPC, hmark⟩

end HodgeAtoms.Stack
