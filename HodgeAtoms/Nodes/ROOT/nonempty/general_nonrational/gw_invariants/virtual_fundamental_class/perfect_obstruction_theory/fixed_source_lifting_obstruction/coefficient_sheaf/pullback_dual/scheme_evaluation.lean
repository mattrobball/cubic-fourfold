module

public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.scheme_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.scheme_comparison.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
import TauCeti.AlgebraicGeometry.Modules.Dual
import TauCeti.CategoryTheory.Monoidal.Closed.Functor

/-!
# The scheme evaluation-pullback compatibility

Step 2 of the proof of `quasiCoherentPullback_dualComparison` (node
`fixed_source_pullback_dual_comparison`): evaluating the scheme pullback-dual comparison on
global sections commutes with restriction along a morphism of schemes over the base. This is
the input for constructing the étale morphism on charts.
-/

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
  AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

/-- The morphism out of the structure sheaf encoding the global section of the dual of the
pullback obtained by applying the canonical comparison to the section of the pulled-back dual. -/
def schemeDualEvalUnitHom {U Y : Scheme.{u}} (gU : U ⟶ Y) (E : FiniteLocallyFreeSheaf Y)
    (s : Γ((Scheme.Modules.pullback gU).obj E.dual.obj, ⊤)) :
    𝟙_ U.Modules ⟶ (ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules) :=
  let EU := (Scheme.Modules.pullback gU).obj E.obj
  (Scheme.Modules.unitHomEquivTop ((ihom EU).obj (𝟙_ U.Modules))).symm
    ((schemeDualComparison gU E).app ⊤ s)

/-- The single morphism `(pullback gU).obj E.dual.obj ⟶ 𝟙_ U.Modules` obtained by evaluating a
global section of the pullback of `E` against the pullback of the dual: it packages the action of
`schemeDualEvalHom` as a linear map in the dual section. -/
def schemeDualEvalLinHom {U Y : Scheme.{u}} (gU : U ⟶ Y) (E : FiniteLocallyFreeSheaf Y)
    (x : Γ((Scheme.Modules.pullback gU).obj E.obj, ⊤)) :
    (Scheme.Modules.pullback gU).obj E.dual.obj ⟶ 𝟙_ U.Modules :=
  let EU := (Scheme.Modules.pullback gU).obj E.obj
  schemeDualComparison gU E ≫
    (λ_ ((ihom EU).obj (𝟙_ U.Modules))).inv ≫
    EU.unitHomEquivTop.symm x ▷ (ihom EU).obj (𝟙_ U.Modules) ≫
    (ihom.ev EU).app (𝟙_ U.Modules)

/-- Step 2b: the action of `h.appTop` on endomorphisms of the structure sheaf, expressed via
the pullback-unit isomorphism. -/
theorem appTop_unitHomEquivTop {V U : Scheme.{u}} (h : V ⟶ U)
    (α : 𝟙_ U.Modules ⟶ 𝟙_ U.Modules) :
    h.appTop.hom ((𝟙_ U.Modules).unitHomEquivTop α) =
      (𝟙_ V.Modules).unitHomEquivTop
        ((Scheme.Modules.pullbackObjUnitIso h).inv ≫
          (Scheme.Modules.pullback h).map α ≫
          (Scheme.Modules.pullbackObjUnitIso h).hom) := by
  have h1 : (𝟙_ V.Modules).unitHomEquivTop
      ((Scheme.Modules.pullbackObjUnitIso h).inv ≫
        (Scheme.Modules.pullback h).map α ≫
        (Scheme.Modules.pullbackObjUnitIso h).hom) =
      ((Scheme.Modules.pullback h).map α ≫
        (Scheme.Modules.pullbackObjUnitIso h).hom).app ⊤
        (((Scheme.Modules.pullback h).obj (𝟙_ U.Modules)).unitHomEquivTop
          (Scheme.Modules.pullbackObjUnitIso h).inv) :=
    AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_comp _ _ _
  have h2 : ((Scheme.Modules.pullback h).obj (𝟙_ U.Modules)).unitHomEquivTop
      (Scheme.Modules.pullbackObjUnitIso h).inv =
      h.pullbackSections (𝟙_ U.Modules) ⊤ (1 : U.ringCatSheaf.obj.obj (op ⊤)) :=
    (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_apply _ _).trans
      (AlgebraicGeometry.Scheme.Hom.pullbackObjUnitIso_inv_app_one h)
  have h3 : ((Scheme.Modules.pullback h).map α ≫
        (Scheme.Modules.pullbackObjUnitIso h).hom).app ⊤
        (((Scheme.Modules.pullback h).obj (𝟙_ U.Modules)).unitHomEquivTop
          (Scheme.Modules.pullbackObjUnitIso h).inv) =
      (Scheme.Modules.pullbackObjUnitIso h).hom.app ⊤
        (h.pullbackSections (𝟙_ U.Modules) ⊤ (α.app ⊤ (1 : U.ringCatSheaf.obj.obj (op ⊤)))) :=
    (congrArg _ h2).trans <|
      congrArg _
        (AlgebraicGeometry.Scheme.Hom.pullbackSections_naturality h (𝟙_ U.Modules) ⊤ α
          (1 : U.ringCatSheaf.obj.obj (op ⊤)))
  have h4 : (Scheme.Modules.pullbackObjUnitIso h).hom.app ⊤
        (h.pullbackSections (𝟙_ U.Modules) ⊤ (α.app ⊤ (1 : U.ringCatSheaf.obj.obj (op ⊤)))) =
      h.appTop.hom ((𝟙_ U.Modules).unitHomEquivTop α) := by
    have hT := AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply
      h (Scheme.Modules.pullbackObjUnitIso h).hom ⊤ (α.app ⊤ (1 : U.ringCatSheaf.obj.obj (op ⊤)))
    rw [AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom] at hT
    show (Scheme.Modules.pullbackObjUnitIso h).hom.app ((TopologicalSpace.Opens.map h.base).obj ⊤)
        (h.pullbackSections (𝟙_ U.Modules) ⊤ (α.app ⊤ (1 : U.ringCatSheaf.obj.obj (op ⊤)))) =
      h.appTop.hom ((𝟙_ U.Modules).unitHomEquivTop α)
    refine hT.symm.trans ?_
    have key : (Scheme.Modules.Hom.app (SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom) ⊤)
          (α.app ⊤ (1 : U.ringCatSheaf.obj.obj (op ⊤))) =
        h.appTop.hom (ConcreteCategory.hom (α.val.app (op ⊤)) (1 : U.ringCatSheaf.obj.obj (op ⊤))) := rfl
    exact key.trans
      (congrArg h.appTop.hom (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_apply _ _).symm)
  exact (h1.trans (h3.trans h4)).symm

/-- Absorbing an internal-Hom precomposition into the evaluation morphism at the unit:
pulling evaluation back along `pre f` is evaluation after composing the section map with `f`. -/
theorem pre_app_comp_eval {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [MonoidalClosed C] {A B : C} (f : B ⟶ A) (t : 𝟙_ C ⟶ B) :
    (pre f).app (𝟙_ C) ≫ (λ_ ((ihom B).obj (𝟙_ C))).inv ≫ t ▷ ((ihom B).obj (𝟙_ C)) ≫
        (ihom.ev B).app (𝟙_ C) =
      (λ_ ((ihom A).obj (𝟙_ C))).inv ≫ (t ≫ f) ▷ ((ihom A).obj (𝟙_ C)) ≫
        (ihom.ev A).app (𝟙_ C) := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    id_tensor_pre_app_comp_ev, ← comp_whiskerRight_assoc]

/-- Step 2c: `bigSectionsRestrict` on global sections corresponds to pullback of the
underlying morphism of `𝒪_U ⟶ (gU^* F)`. -/
theorem unitHomEquivTop_symm_bigSectionsRestrict {V U Y : Scheme.{u}}
    (h : V ⟶ U) (gU : U ⟶ Y) (gV : V ⟶ Y) (hbase : h ≫ gU = gV)
    (F : Y.Modules) (m : Γ((Scheme.Modules.pullback gU).obj F, ⊤)) :
    ((Scheme.Modules.pullback gV).obj F).unitHomEquivTop.symm
        (Scheme.Modules.bigSectionsRestrict F
          (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) m) =
      (Scheme.Modules.pullbackObjUnitIso h).inv ≫
        (Scheme.Modules.pullback h).map (((Scheme.Modules.pullback gU).obj F).unitHomEquivTop.symm m) ≫
        (Scheme.Modules.pullbackComp h gU).hom.app F ≫
        (Scheme.Modules.pullbackCongr hbase).hom.app F := by
  have hsymm :=
    AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_symm_pullbackSections h
      ((Scheme.Modules.pullback gU).obj F) m
  have h3 :
      ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback gU).obj F)).unitHomEquivTop
        ((Scheme.Modules.pullbackObjUnitIso h).inv ≫
          (Scheme.Modules.pullback h).map
            (((Scheme.Modules.pullback gU).obj F).unitHomEquivTop.symm m)) =
      h.pullbackSections ((Scheme.Modules.pullback gU).obj F) ⊤ m :=
    (congrArg _ hsymm).symm.trans (Equiv.apply_symm_apply _ _)
  have h2 :=
    AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_comp
      ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback gU).obj F))
      ((Scheme.Modules.pullbackObjUnitIso h).inv ≫
        (Scheme.Modules.pullback h).map
          (((Scheme.Modules.pullback gU).obj F).unitHomEquivTop.symm m))
      ((Scheme.Modules.pullbackComp h gU).hom.app F)
  have h1 :=
    AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_comp
      ((Scheme.Modules.pullback (h ≫ gU)).obj F)
      (((Scheme.Modules.pullbackObjUnitIso h).inv ≫
        (Scheme.Modules.pullback h).map
          (((Scheme.Modules.pullback gU).obj F).unitHomEquivTop.symm m)) ≫
        (Scheme.Modules.pullbackComp h gU).hom.app F)
      ((Scheme.Modules.pullbackCongr hbase).hom.app F)
  have h2' :=
    h2.trans (congrArg (ConcreteCategory.hom (((Scheme.Modules.pullbackComp h gU).hom.app F).app ⊤)) h3)
  have h1' :=
    h1.trans (congrArg (ConcreteCategory.hom (((Scheme.Modules.pullbackCongr hbase).hom.app F).app ⊤)) h2')
  have hbsr :=
    AlgebraicGeometry.Scheme.Modules.bigSectionsRestrict_apply F
      (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) m
  have hreq :
      Scheme.Modules.bigSectionsRestrict F
          (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) m =
        ((Scheme.Modules.pullback gV).obj F).unitHomEquivTop
          ((Scheme.Modules.pullbackObjUnitIso h).inv ≫
            (Scheme.Modules.pullback h).map
              (((Scheme.Modules.pullback gU).obj F).unitHomEquivTop.symm m) ≫
            (Scheme.Modules.pullbackComp h gU).hom.app F ≫
            (Scheme.Modules.pullbackCongr hbase).hom.app F) :=
    hbsr.trans
      ((ConcreteCategory.comp_apply _ _ _).trans h1'.symm)
  exact (Equiv.symm_apply_eq _).mpr hreq

/-- Step 2a: `schemeDualEvalHom gU E s` is evaluation of the single morphism
`schemeDualEvalLinHom gU E x` at `s`, so it is additive and module-linear in `s`. -/
theorem schemeDualEvalHom_app_eq_dualEval {U Y : Scheme.{u}} (gU : U ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y)
    (s : Γ((Scheme.Modules.pullback gU).obj E.dual.obj, ⊤))
    (x : Γ((Scheme.Modules.pullback gU).obj E.obj, ⊤)) :
    (schemeDualEvalHom gU E s).app ⊤ x = (schemeDualEvalLinHom gU E x).app ⊤ s := by
  let t : 𝟙_ U.Modules ⟶
      (ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules) :=
    schemeDualEvalUnitHom gU E s
  let Sd := schemeDualComparison gU E
  have key :
      ((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x ≫
          schemeDualEvalHom gU E s =
        t ≫ ((λ_ ((ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules))).inv ≫
          ((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x ▷
            (ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules) ≫
          (ihom.ev ((Scheme.Modules.pullback gU).obj E.obj)).app (𝟙_ U.Modules)) := by
    rw [schemeDualEvalHom_eq_def]
    exact (AlgebraicGeometry.Scheme.Modules.comp_uncurry'_eq_comp_dualHomUnitEquiv_symm _ t).trans
      (congrArg _
        (AlgebraicGeometry.Scheme.Modules.dualHomUnitEquiv_symm_apply
          ((Scheme.Modules.pullback gU).obj E.obj)
          (((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x)))
  have h1 : (𝟙_ U.Modules).unitHomEquivTop
        (((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x ≫
          schemeDualEvalHom gU E s) =
      (schemeDualEvalHom gU E s).app ⊤ x :=
    (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_comp _ _ _).trans
      (congrArg _ (Equiv.apply_symm_apply _ _))
  have h3 : ((ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules)).unitHomEquivTop t =
      Sd.app ⊤ s :=
    Equiv.apply_symm_apply _ _
  have h2 : (𝟙_ U.Modules).unitHomEquivTop
        (t ≫ ((λ_ ((ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules))).inv ≫
          ((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x ▷
            (ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules) ≫
          (ihom.ev ((Scheme.Modules.pullback gU).obj E.obj)).app (𝟙_ U.Modules))) =
      ((λ_ ((ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules))).inv ≫
        ((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x ▷
          (ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules) ≫
        (ihom.ev ((Scheme.Modules.pullback gU).obj E.obj)).app (𝟙_ U.Modules)).app ⊤
          (Sd.app ⊤ s) :=
    (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_comp _ _ _).trans
      (congrArg _ h3)
  have key2 : (schemeDualEvalHom gU E s).app ⊤ x =
      ((λ_ ((ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules))).inv ≫
        ((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x ▷
          (ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules) ≫
        (ihom.ev ((Scheme.Modules.pullback gU).obj E.obj)).app (𝟙_ U.Modules)).app ⊤
          (Sd.app ⊤ s) :=
    h1.symm.trans ((congrArg _ key).trans h2)
  exact key2

/-- Step 2d: evaluation commutes with `bigSectionsRestrict`. -/
theorem schemeDualEvalHom_bigSectionsRestrict {V U Y : Scheme.{u}}
    (h : V ⟶ U) (gU : U ⟶ Y) (gV : V ⟶ Y) (hbase : h ≫ gU = gV)
    (E : FiniteLocallyFreeSheaf Y)
    (s : Γ((Scheme.Modules.pullback gU).obj E.dual.obj, ⊤))
    (x : Γ((Scheme.Modules.pullback gU).obj E.obj, ⊤)) :
    h.appTop.hom ((schemeDualEvalHom gU E s).app ⊤ x) =
      (schemeDualEvalHom gV E
          (Scheme.Modules.bigSectionsRestrict E.dual.obj
            (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) s)).app ⊤
        (Scheme.Modules.bigSectionsRestrict E.obj
          (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) x) := by
  have h2a : (schemeDualEvalHom gU E s).app ⊤ x =
      (𝟙_ U.Modules).unitHomEquivTop
        ((((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s ≫
          schemeDualEvalLinHom gU E x)) := by
    have hs := Equiv.apply_symm_apply ((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop s
    have uec := AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_comp
      ((Scheme.Modules.pullback gU).obj E.dual.obj)
      (((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s)
      (schemeDualEvalLinHom gU E x)
    exact (schemeDualEvalHom_app_eq_dualEval gU E s x).trans
      ((congrArg (ConcreteCategory.hom ((schemeDualEvalLinHom gU E x).app ⊤)) hs.symm).trans
        uec.symm)
  have h2aV : (schemeDualEvalHom gV E
      (Scheme.Modules.bigSectionsRestrict E.dual.obj
        (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) s)).app ⊤
      (Scheme.Modules.bigSectionsRestrict E.obj
        (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) x) =
      (𝟙_ V.Modules).unitHomEquivTop
        ((((Scheme.Modules.pullback gV).obj E.dual.obj).unitHomEquivTop.symm
            (Scheme.Modules.bigSectionsRestrict E.dual.obj
              (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) s) ≫
          schemeDualEvalLinHom gV E
            (Scheme.Modules.bigSectionsRestrict E.obj
              (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) x))) := by
    have hs' := Equiv.apply_symm_apply ((Scheme.Modules.pullback gV).obj E.dual.obj).unitHomEquivTop
      (Scheme.Modules.bigSectionsRestrict E.dual.obj
        (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) s)
    have uec' := AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_comp
      ((Scheme.Modules.pullback gV).obj E.dual.obj)
      (((Scheme.Modules.pullback gV).obj E.dual.obj).unitHomEquivTop.symm
        (Scheme.Modules.bigSectionsRestrict E.dual.obj
          (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) s))
      (schemeDualEvalLinHom gV E
        (Scheme.Modules.bigSectionsRestrict E.obj
          (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) x))
    exact (schemeDualEvalHom_app_eq_dualEval gV E _ _).trans
      ((congrArg (ConcreteCategory.hom ((schemeDualEvalLinHom gV E _).app ⊤)) hs'.symm).trans
        uec'.symm)
  have pmid :
      (Scheme.Modules.pullback h).map
          ((((Scheme.Modules.pullback gU).ihomComparison E.obj).app (𝟙_ Y.Modules) ≫
            (ihom ((Scheme.Modules.pullback gU).obj E.obj)).map
              (Scheme.Modules.pullbackObjUnitIso gU).hom)) ≫
        (((Scheme.Modules.pullback h).ihomComparison
            ((Scheme.Modules.pullback gU).obj E.obj)).app (𝟙_ U.Modules) ≫
          (ihom ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback gU).obj E.obj))).map
            (Scheme.Modules.pullbackObjUnitIso h).hom) =
      (Scheme.Modules.pullbackComp h gU).hom.app E.dual.obj ≫
        ((Scheme.Modules.pullback (h ≫ gU)).ihomComparison E.obj).app (𝟙_ Y.Modules) ≫
        (ihom ((Scheme.Modules.pullback (h ≫ gU)).obj E.obj)).map
          (Scheme.Modules.pullbackObjUnitIso (h ≫ gU)).hom ≫
        (pre ((Scheme.Modules.pullbackComp h gU).hom.app E.obj)).app (𝟙_ V.Modules) := by
    have ppp := CategoryTheory.Iso.hom_inv_id_app (Scheme.Modules.pullbackComp h gU)
      ((ihom E.obj).obj (𝟙_ Y.Modules))
    have PCL :=
      AlgebraicGeometry.Scheme.Hom.pullback_ihomComparison_app_unit_comp h gU E.obj
    have key :
        (Scheme.Modules.pullback h).map
            ((((Scheme.Modules.pullback gU).ihomComparison E.obj).app (𝟙_ Y.Modules) ≫
              (ihom ((Scheme.Modules.pullback gU).obj E.obj)).map
                (Scheme.Modules.pullbackObjUnitIso gU).hom)) ≫
          (((Scheme.Modules.pullback h).ihomComparison
              ((Scheme.Modules.pullback gU).obj E.obj)).app (𝟙_ U.Modules) ≫
            (ihom ((Scheme.Modules.pullback h).obj
              ((Scheme.Modules.pullback gU).obj E.obj))).map
                (Scheme.Modules.pullbackObjUnitIso h).hom) =
        (Scheme.Modules.pullbackComp h gU).hom.app ((ihom E.obj).obj (𝟙_ Y.Modules)) ≫
          ((Scheme.Modules.pullbackComp h gU).inv.app ((ihom E.obj).obj (𝟙_ Y.Modules)) ≫
            (Scheme.Modules.pullback h).map
                ((((Scheme.Modules.pullback gU).ihomComparison E.obj).app (𝟙_ Y.Modules) ≫
                  (ihom ((Scheme.Modules.pullback gU).obj E.obj)).map
                    (Scheme.Modules.pullbackObjUnitIso gU).hom)) ≫
              (((Scheme.Modules.pullback h).ihomComparison
                  ((Scheme.Modules.pullback gU).obj E.obj)).app (𝟙_ U.Modules) ≫
                (ihom ((Scheme.Modules.pullback h).obj
                  ((Scheme.Modules.pullback gU).obj E.obj))).map
                    (Scheme.Modules.pullbackObjUnitIso h).hom)) := by
      rw [← Category.assoc ((Scheme.Modules.pullbackComp h gU).hom.app
          ((ihom E.obj).obj (𝟙_ Y.Modules)))
          ((Scheme.Modules.pullbackComp h gU).inv.app ((ihom E.obj).obj (𝟙_ Y.Modules)))
          _, ppp, Category.id_comp]
    exact key.trans (congrArg _ PCL)
  have peval :=
    AlgebraicGeometry.Scheme.Hom.pullback_map_evaluation_comp_pullbackObjUnitIso_hom h
      ((Scheme.Modules.pullback gU).obj E.obj)
      (((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x)
  have hx := unitHomEquivTop_symm_bigSectionsRestrict h gU gV hbase E.obj x
  have hs := unitHomEquivTop_symm_bigSectionsRestrict h gU gV hbase E.dual.obj s
  have hcongr : schemeDualComparison (h ≫ gU) E =
      (Scheme.Modules.pullbackCongr hbase).hom.app E.dual.obj ≫
        schemeDualComparison gV E ≫
        (pre ((Scheme.Modules.pullbackCongr hbase).hom.app E.obj)).app (𝟙_ V.Modules) := by
    have h0 := TauCeti.AlgebraicGeometry.pullback_ihomComparison_app_unit_congr hbase E.obj
    have happ := congrArg
      (fun t => t.app ((ihom E.obj).obj (𝟙_ Y.Modules)))
      (Scheme.Modules.pullbackCongr hbase).hom_inv_id
    simp only [NatTrans.comp_app, NatTrans.id_app] at happ
    have h3 : (Scheme.Modules.pullbackCongr hbase).hom.app
          ((ihom E.obj).obj (𝟙_ Y.Modules)) ≫
        schemeDualComparison gV E ≫
          (pre ((Scheme.Modules.pullbackCongr hbase).hom.app E.obj)).app (𝟙_ V.Modules) =
        schemeDualComparison (h ≫ gU) E := by
      rw [schemeDualComparison_eq_def gV E, schemeDualComparison_eq_def (h ≫ gU) E,
        Category.assoc, h0, ← Category.assoc, happ, Category.id_comp]
    exact h3.symm
  have hpre : (pre ((Scheme.Modules.pullbackCongr hbase).hom.app E.obj)).app
        (𝟙_ V.Modules) ≫
      (pre ((Scheme.Modules.pullbackComp h gU).hom.app E.obj)).app (𝟙_ V.Modules) =
      (pre ((Scheme.Modules.pullbackComp h gU).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr hbase).hom.app E.obj)).app (𝟙_ V.Modules) := by
    rw [← NatTrans.comp_app, ← pre_map]
  have hunify :=
    pre_app_comp_eval
      ((Scheme.Modules.pullbackComp h gU).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr hbase).hom.app E.obj)
      ((Scheme.Modules.pullbackObjUnitIso h).inv ≫ (Scheme.Modules.pullback h).map
        (((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x))
  have hunfoldU : schemeDualEvalLinHom gU E x =
      schemeDualComparison gU E ≫
        (λ_ ((ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules))).inv ≫
        ((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x ▷
          (ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules) ≫
        (ihom.ev ((Scheme.Modules.pullback gU).obj E.obj)).app (𝟙_ U.Modules) := rfl
  have hunfoldV : schemeDualEvalLinHom gV E
        (Scheme.Modules.bigSectionsRestrict E.obj
          (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) x) =
      schemeDualComparison gV E ≫
        (λ_ ((ihom ((Scheme.Modules.pullback gV).obj E.obj)).obj (𝟙_ V.Modules))).inv ≫
        ((Scheme.Modules.pullback gV).obj E.obj).unitHomEquivTop.symm
          (Scheme.Modules.bigSectionsRestrict E.obj
            (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) x) ▷
          (ihom ((Scheme.Modules.pullback gV).obj E.obj)).obj (𝟙_ V.Modules) ≫
        (ihom.ev ((Scheme.Modules.pullback gV).obj E.obj)).app (𝟙_ V.Modules) := rfl
  have hcomp :
      (Scheme.Modules.pullbackObjUnitIso h).inv ≫
        (Scheme.Modules.pullback h).map
          ((((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s) ≫
            schemeDualEvalLinHom gU E x) ≫
        (Scheme.Modules.pullbackObjUnitIso h).hom =
      (((Scheme.Modules.pullback gV).obj E.dual.obj).unitHomEquivTop.symm
          (Scheme.Modules.bigSectionsRestrict E.dual.obj
            (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) s)) ≫
        schemeDualEvalLinHom gV E
          (Scheme.Modules.bigSectionsRestrict E.obj
            (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) x) := by
    have hA : (Scheme.Modules.pullback h).map
          ((((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s) ≫
            schemeDualEvalLinHom gU E x) =
        (Scheme.Modules.pullback h).map
            (((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s) ≫
          (Scheme.Modules.pullback h).map (schemeDualComparison gU E) ≫
          (Scheme.Modules.pullback h).map
            ((λ_ ((ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules))).inv ≫
              ((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x ▷
                (ihom ((Scheme.Modules.pullback gU).obj E.obj)).obj (𝟙_ U.Modules) ≫
              (ihom.ev ((Scheme.Modules.pullback gU).obj E.obj)).app (𝟙_ U.Modules)) := by
      rw [hunfoldU]
      exact (Functor.map_comp _ _ _).trans
        (congrArg (fun t => (Scheme.Modules.pullback h).map
          (((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s) ≫ t)
          (Functor.map_comp _ _ _))
    have pmid2 : (Scheme.Modules.pullback h).map (schemeDualComparison gU E) ≫
          (((Scheme.Modules.pullback h).ihomComparison
              ((Scheme.Modules.pullback gU).obj E.obj)).app (𝟙_ U.Modules) ≫
            (ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).map
              (Scheme.Modules.pullbackObjUnitIso h).hom ≫
            (λ_ ((ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules))).inv ≫
            ((Scheme.Modules.pullbackObjUnitIso h).inv ≫ (Scheme.Modules.pullback h).map
                (((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x)) ▷
              (ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules) ≫
            (ihom.ev ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).app (𝟙_ V.Modules)) =
        (Scheme.Modules.pullbackComp h gU).hom.app E.dual.obj ≫
          ((Scheme.Modules.pullback (h ≫ gU)).ihomComparison E.obj).app (𝟙_ Y.Modules) ≫
          (ihom ((Scheme.Modules.pullback (h ≫ gU)).obj E.obj)).map
            (Scheme.Modules.pullbackObjUnitIso (h ≫ gU)).hom ≫
          (pre ((Scheme.Modules.pullbackComp h gU).hom.app E.obj)).app (𝟙_ V.Modules) ≫
          (λ_ ((ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules))).inv ≫
          ((Scheme.Modules.pullbackObjUnitIso h).inv ≫ (Scheme.Modules.pullback h).map
                (((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x)) ▷
            (ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules) ≫
          (ihom.ev ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).app (𝟙_ V.Modules) := by
      have h1 := congrArg
        (fun t => t ≫
          (λ_ ((ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules))).inv ≫
            ((Scheme.Modules.pullbackObjUnitIso h).inv ≫ (Scheme.Modules.pullback h).map
                (((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x)) ▷
              (ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules) ≫
            (ihom.ev ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).app (𝟙_ V.Modules))
        pmid
      simp only [Category.assoc] at h1
      rw [← schemeDualComparison_eq_def gU E] at h1
      exact h1
    have hcongr2 :
          ((Scheme.Modules.pullback (h ≫ gU)).ihomComparison E.obj).app (𝟙_ Y.Modules) ≫
            (ihom ((Scheme.Modules.pullback (h ≫ gU)).obj E.obj)).map
              (Scheme.Modules.pullbackObjUnitIso (h ≫ gU)).hom ≫
          (pre ((Scheme.Modules.pullbackComp h gU).hom.app E.obj)).app (𝟙_ V.Modules) ≫
          (λ_ ((ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules))).inv ≫
          ((Scheme.Modules.pullbackObjUnitIso h).inv ≫ (Scheme.Modules.pullback h).map
                (((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x)) ▷
            (ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules) ≫
          (ihom.ev ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).app (𝟙_ V.Modules) =
        (Scheme.Modules.pullbackCongr hbase).hom.app E.dual.obj ≫
          schemeDualComparison gV E ≫
          (pre ((Scheme.Modules.pullbackCongr hbase).hom.app E.obj)).app (𝟙_ V.Modules) ≫
          (pre ((Scheme.Modules.pullbackComp h gU).hom.app E.obj)).app (𝟙_ V.Modules) ≫
          (λ_ ((ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules))).inv ≫
          ((Scheme.Modules.pullbackObjUnitIso h).inv ≫ (Scheme.Modules.pullback h).map
                (((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x)) ▷
            (ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules) ≫
          (ihom.ev ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).app (𝟙_ V.Modules) := by
      have h1 := congrArg
        (fun t => t ≫
          (pre ((Scheme.Modules.pullbackComp h gU).hom.app E.obj)).app (𝟙_ V.Modules) ≫
          (λ_ ((ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules))).inv ≫
            ((Scheme.Modules.pullbackObjUnitIso h).inv ≫ (Scheme.Modules.pullback h).map
                (((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x)) ▷
              (ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules) ≫
            (ihom.ev ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).app (𝟙_ V.Modules))
        hcongr
      rw [schemeDualComparison_eq_def (h ≫ gU) E] at h1
      simp only [Category.assoc] at h1
      exact h1
    have hpre2 : (pre ((Scheme.Modules.pullbackCongr hbase).hom.app E.obj)).app
          (𝟙_ V.Modules) ≫
        (pre ((Scheme.Modules.pullbackComp h gU).hom.app E.obj)).app (𝟙_ V.Modules) ≫
        (λ_ ((ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules))).inv ≫
          ((Scheme.Modules.pullbackObjUnitIso h).inv ≫ (Scheme.Modules.pullback h).map
                (((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x)) ▷
            (ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules) ≫
          (ihom.ev ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).app (𝟙_ V.Modules) =
        (pre ((Scheme.Modules.pullbackComp h gU).hom.app E.obj ≫
          (Scheme.Modules.pullbackCongr hbase).hom.app E.obj)).app (𝟙_ V.Modules) ≫
        (λ_ ((ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules))).inv ≫
          ((Scheme.Modules.pullbackObjUnitIso h).inv ≫ (Scheme.Modules.pullback h).map
                (((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x)) ▷
            (ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules) ≫
          (ihom.ev ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).app (𝟙_ V.Modules) := by
      have h1 := congrArg
        (fun t => t ≫
          (λ_ ((ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules))).inv ≫
            ((Scheme.Modules.pullbackObjUnitIso h).inv ≫ (Scheme.Modules.pullback h).map
                (((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x)) ▷
              (ihom ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).obj (𝟙_ V.Modules) ≫
            (ihom.ev ((Scheme.Modules.pullback h).obj
                ((Scheme.Modules.pullback gU).obj E.obj))).app (𝟙_ V.Modules))
        hpre
      simp only [Category.assoc] at h1
      exact h1
    rw [hA]
    simp only [Category.assoc]
    have step1 := congrArg
      (fun t => (Scheme.Modules.pullbackObjUnitIso h).inv ≫
        ((Scheme.Modules.pullback h).map
            (((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s) ≫
          ((Scheme.Modules.pullback h).map (schemeDualComparison gU E) ≫ t)))
      peval
    have step2 := congrArg
      (fun t => (Scheme.Modules.pullbackObjUnitIso h).inv ≫
        ((Scheme.Modules.pullback h).map
            (((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s) ≫ t))
      pmid2
    have step3 := congrArg
      (fun t => (Scheme.Modules.pullbackObjUnitIso h).inv ≫
        ((Scheme.Modules.pullback h).map
            (((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s) ≫
          (Scheme.Modules.pullbackComp h gU).hom.app E.dual.obj ≫ t))
      hcongr2
    have step4 := congrArg
      (fun t => (Scheme.Modules.pullbackObjUnitIso h).inv ≫
        ((Scheme.Modules.pullback h).map
            (((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s) ≫
          (Scheme.Modules.pullbackComp h gU).hom.app E.dual.obj ≫
          (Scheme.Modules.pullbackCongr hbase).hom.app E.dual.obj ≫
          schemeDualComparison gV E ≫ t))
      hpre2
    have step5 := congrArg
      (fun t => (Scheme.Modules.pullbackObjUnitIso h).inv ≫
        ((Scheme.Modules.pullback h).map
            (((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s) ≫
          (Scheme.Modules.pullbackComp h gU).hom.app E.dual.obj ≫
          (Scheme.Modules.pullbackCongr hbase).hom.app E.dual.obj ≫
          schemeDualComparison gV E ≫ t))
      hunify
    have htx : ((Scheme.Modules.pullbackObjUnitIso h).inv ≫
          (Scheme.Modules.pullback h).map
            (((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x)) ≫
          (Scheme.Modules.pullbackComp h gU).hom.app E.obj ≫
          (Scheme.Modules.pullbackCongr hbase).hom.app E.obj =
        (Scheme.Modules.pullbackObjUnitIso h).inv ≫
          ((Scheme.Modules.pullback h).map
              (((Scheme.Modules.pullback gU).obj E.obj).unitHomEquivTop.symm x) ≫
            (Scheme.Modules.pullbackComp h gU).hom.app E.obj ≫
            (Scheme.Modules.pullbackCongr hbase).hom.app E.obj) := by
      simp only [Category.assoc]
    have step6 := congrArg
      (fun t => (Scheme.Modules.pullbackObjUnitIso h).inv ≫
        ((Scheme.Modules.pullback h).map
            (((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s) ≫
          (Scheme.Modules.pullbackComp h gU).hom.app E.dual.obj ≫
          (Scheme.Modules.pullbackCongr hbase).hom.app E.dual.obj ≫
          schemeDualComparison gV E ≫
          (λ_ ((ihom ((Scheme.Modules.pullback gV).obj E.obj)).obj (𝟙_ V.Modules))).inv ≫
          t ▷ (ihom ((Scheme.Modules.pullback gV).obj E.obj)).obj (𝟙_ V.Modules) ≫
          (ihom.ev ((Scheme.Modules.pullback gV).obj E.obj)).app (𝟙_ V.Modules)))
      htx
    have step7 := congrArg
      (fun t => (Scheme.Modules.pullbackObjUnitIso h).inv ≫
        ((Scheme.Modules.pullback h).map
            (((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s) ≫
          (Scheme.Modules.pullbackComp h gU).hom.app E.dual.obj ≫
          (Scheme.Modules.pullbackCongr hbase).hom.app E.dual.obj ≫
          schemeDualComparison gV E ≫
          (λ_ ((ihom ((Scheme.Modules.pullback gV).obj E.obj)).obj (𝟙_ V.Modules))).inv ≫
          t ▷ (ihom ((Scheme.Modules.pullback gV).obj E.obj)).obj (𝟙_ V.Modules) ≫
          (ihom.ev ((Scheme.Modules.pullback gV).obj E.obj)).app (𝟙_ V.Modules)))
      hx.symm
    have step8 := congrArg
      (fun t => (Scheme.Modules.pullbackObjUnitIso h).inv ≫
        ((Scheme.Modules.pullback h).map
            (((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s) ≫
          (Scheme.Modules.pullbackComp h gU).hom.app E.dual.obj ≫
          (Scheme.Modules.pullbackCongr hbase).hom.app E.dual.obj ≫ t))
      hunfoldV.symm
    have step9 : (Scheme.Modules.pullbackObjUnitIso h).inv ≫
          (Scheme.Modules.pullback h).map
            (((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s) ≫
          (Scheme.Modules.pullbackComp h gU).hom.app E.dual.obj ≫
          (Scheme.Modules.pullbackCongr hbase).hom.app E.dual.obj ≫
          schemeDualEvalLinHom gV E
            (Scheme.Modules.bigSectionsRestrict E.obj
              (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) x) =
        ((Scheme.Modules.pullbackObjUnitIso h).inv ≫
            (Scheme.Modules.pullback h).map
              (((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s) ≫
            (Scheme.Modules.pullbackComp h gU).hom.app E.dual.obj ≫
            (Scheme.Modules.pullbackCongr hbase).hom.app E.dual.obj) ≫
          schemeDualEvalLinHom gV E
            (Scheme.Modules.bigSectionsRestrict E.obj
              (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) x) := by
      simp only [Category.assoc]
    have step10 := congrArg
      (fun t => t ≫ schemeDualEvalLinHom gV E
        (Scheme.Modules.bigSectionsRestrict E.obj
          (Over.homMk (U := Over.mk gV) (V := Over.mk gU) h hbase) x))
      hs.symm
    exact step1.trans (step2.trans (step3.trans (step4.trans (step5.trans
      (step6.trans (step7.trans (step8.trans (step9.trans step10))))))))
  have e1 := congrArg h.appTop.hom h2a
  have e2 := appTop_unitHomEquivTop h
    ((((Scheme.Modules.pullback gU).obj E.dual.obj).unitHomEquivTop.symm s) ≫
      schemeDualEvalLinHom gU E x)
  have e3 := congrArg (𝟙_ V.Modules).unitHomEquivTop hcomp
  exact e1.trans (e2.trans (e3.trans h2aV.symm))

end HodgeAtoms.Stack

