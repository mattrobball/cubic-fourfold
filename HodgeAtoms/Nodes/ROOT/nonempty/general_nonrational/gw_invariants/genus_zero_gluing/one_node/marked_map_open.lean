module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.curve_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.representing_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_open_hpoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)
/-- The value of the stable maps at the mark `i`. -/
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)
open CategoryTheory.Pseudofunctor (CoGrothendieck)

open MarkedCurveSections
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (StackInGroupoids.toSchPseudofunctor A).obj ⟨op S⟩
local notation "dom(" a "," d ")" => (ap(Over.Hom.left a,_)).obj d
local notation "pt(" e "," S "," x ")" => ((e).hom.as.app ⟨op S⟩).toNatTrans.app x

section One
variable {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
  {T : PrestableTheory Y n β} (m : T.CurveModel) {S : Scheme.{0}}
local notation "baseOf(" d ")" => ((ap(T.theory.b,S)).obj d).down.as

theorem markedMapOnFamilyOpen_aux
    [hClosedAux : (degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (p₀ : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      prestableCurveStack n (Spec (.of ℂ)))
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n (Spec (.of ℂ)) ≅
      forgetfulMorphismOn (degreeStableMapProperty Y n β))
    (iM : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory))
    (iB : prestableCurveStack n (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n (Spec (.of ℂ)))))
    (pS : sliceExtension (degreeStableMapProperty Y n β).fullsubcategory ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (bCurve : sliceExtension (prestableCurveStack n (Spec (.of ℂ))) ⟶ markedCurveStack.{0} n)
    (ib : iB ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft bCurve ≅
      𝟙 (prestableCurveStack n (Spec (.of ℂ))))
    (ip : iM ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft pS ≅ p₀ ≫ iB)
    (hSliceM : IsSliceInclusion.{1, 0, 0, 1}
      (degreeStableMapProperty Y n β).fullsubcategory iM)
    (hSliceB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n (Spec (.of ℂ))) iB)
    (σ : S ⟶ Spec (.of ℂ)) (A : Family n S)
    (v : (familyOf A).space.left.obj ⟶ yoneda.obj Y.scheme)
    (t : (schemeStack S).toSchPseudofunctor ⟶
      sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
    (ht_g : SliceExtension.g ((t.app ⟨op S⟩).toFunctor.obj
        (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩)) = σ)
    (φ : (familyOf (((t ≫ bCurve).app ⟨op S⟩).toFunctor.obj
      (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩))).space.left.obj ≅ (familyOf A).space.left.obj)
    (_hφbase : φ.hom ≫ (familyOf A).space.hom.hom = (familyOf (((t ≫ bCurve).app ⟨op S⟩).toFunctor.obj
      (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩))).space.hom.hom)
    (m_e : (((t ≫ bCurve).app ⟨op S⟩).toFunctor.obj
      (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩)) ⟶ A) (m_e_inv : A ⟶ (((t ≫ bCurve).app ⟨op S⟩).toFunctor.obj
      (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩)))
    (hφhom : φ.hom = (MarkedCurveSections.familyHom m_e).left.hom)
    (hφinvhom : (MarkedCurveSections.familyHom m_e_inv).left.hom = φ.inv)
    (R : SpaceRep pS t) (H : Over (yoneda.obj S)) (j : R.space ⟶ H.left)
    (hj : j ≫ H.hom = R.toBase)
    (homRep : (Over.post (X := S) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})).op ⋙
        yoneda.obj H ≅
      (((Over.post (X := S) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})) ⋙
        Over.pullback (familyOf (((t ≫ bCurve).app ⟨op S⟩).toFunctor.obj
      (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩))).space.hom.hom ⋙
        Over.map ((familyOf (((t ≫ bCurve).app ⟨op S⟩).toFunctor.obj
      (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩))).space.hom.hom ≫
          yoneda.map (SliceExtension.g ((t.app ⟨op S⟩).toFunctor.obj
            (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩))))).op ⋙
      yoneda.obj (Over.mk (yoneda.map Y.structureMap))))
    (hpointClean : ∀ (V : Over S)
        (x : ((Over.post (X := S) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})).op ⋙
          yoneda.obj (Over.mk R.toBase)).obj (op V)),
      ∃ (k : V.left ⟶ Spec (.of ℂ))
        (u : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk k)⟩)
        (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅
          ((R.equiv (op V.left)).obj ⟨⟨x.left.app (op V.left) (𝟙 V.left)⟩⟩).fst)
        (h : ((schemeStack S).toSchPseudofunctor.map V.hom.op.toLoc).toFunctor.obj
            (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩) =
          ((R.equiv (op V.left)).obj ⟨⟨x.left.app (op V.left) (𝟙 V.left)⟩⟩).snd),
        (homRep.hom.app (op V) (x ≫ Over.homMk j hj)).left =
          liftCurveMap (degreeStableMapProperty Y n β) p₀ mp iM iB pS bCurve ib ip t
            (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩) V.hom
            ((R.equiv (op V.left)).obj ⟨⟨x.left.app (op V.left) (𝟙 V.left)⟩⟩) h k u e)
    (hG : ∀ V : Scheme.{0}, IsGroupoid
      ((sliceExtension (prestableCurveStack n (Spec (.of ℂ)))).obj ⟨op V⟩))
    (hvD : (φ.hom ≫ v) ≫ yoneda.map Y.structureMap =
      (familyOf (((t ≫ bCurve).app ⟨op S⟩).toFunctor.obj
      (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩))).space.hom.hom ≫ yoneda.map σ)
    (vH : yoneda.obj S ⟶ H.left)
    (hvHelem : ∀ (hκid : (pullback.snd (yoneda.map (𝟙 S)) (familyOf (((t ≫ bCurve).app ⟨op S⟩).toFunctor.obj
      (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩))).space.hom.hom ≫
          (φ.hom ≫ v)) ≫ yoneda.map Y.structureMap =
        (((Over.post (X := S) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})) ⋙
          Over.pullback (familyOf (((t ≫ bCurve).app ⟨op S⟩).toFunctor.obj
      (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩))).space.hom.hom ⋙
          Over.map ((familyOf (((t ≫ bCurve).app ⟨op S⟩).toFunctor.obj
      (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩))).space.hom.hom ≫
            yoneda.map (SliceExtension.g ((t.app ⟨op S⟩).toFunctor.obj
              (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩))))).obj
            (Over.mk (𝟙 S))).hom),
      (homRep.inv.app (op (Over.mk (𝟙 S)))
        (Over.homMk (pullback.snd (yoneda.map (𝟙 S)) (familyOf (((t ≫ bCurve).app ⟨op S⟩).toFunctor.obj
      (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩))).space.hom.hom ≫
          (φ.hom ≫ v)) hκid)).left = vH)
    (O : S.Opens)
    (hfactor : ∀ (V : Scheme.{0}) (p : V ⟶ S),
      (∃ x : (Over.post (X := S) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})).obj
          (Over.mk p) ⟶ Over.mk R.toBase, x.left ≫ j = yoneda.map p ≫ vH) ↔
        ∃ g : V ⟶ O.toScheme, g ≫ O.ι = p)
    (hrange_iff : ∀ (V : Scheme.{0}) (p : V ⟶ S),
      (∃ g : V ⟶ O.toScheme, g ≫ O.ι = p) ↔ Set.range p ⊆ O) :
    ∀ (V : Scheme.{0}) (p : V ⟶ S),
      (∃ ξ : MarkedMapObject Y.structureMap (p ≫ σ) n,
        (degreeStableMapProperty Y n β).prop ⟨op (Over.mk (p ≫ σ))⟩ ξ ∧
        IsMapOnFamily (sY := Y.structureMap) (s := ⟨op (Over.mk (p ≫ σ))⟩) ξ
          (((markedCurveStack n).map p.op.toLoc).toFunctor.obj A)
          (pullback.fst (familyOf A).space.hom.hom (yoneda.map p) ≫ v)) ↔
        Set.range p ⊆ O := by
  intro V p
  let X : (markedCurveStack.{0} n).obj ⟨op S⟩ :=
    ((t ≫ bCurve).app ⟨op S⟩).toFunctor.obj
      (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩)
  let κ_D : (familyOf X).space.left.obj ⟶ yoneda.obj Y.scheme := φ.hom ≫ v
  have hvD' : κ_D ≫ yoneda.map Y.structureMap =
      (familyOf X).space.hom.hom ≫ yoneda.map σ := hvD
  let dD : (familyOf X).space.left.obj ⟶ yoneda.obj S := (familyOf X).space.hom.hom
  let tests : Over S ⥤ Over (yoneda.obj S) :=
    Over.post (X := S) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})
  let g₀ : S ⟶ Spec (.of ℂ) :=
    SliceExtension.g ((t.app ⟨op S⟩).toFunctor.obj
      (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩))
  have hg₀ : g₀ = σ := ht_g
  let domains : Over S ⥤ Over (yoneda.obj (Spec (.of ℂ))) :=
    tests ⋙ Over.pullback dD ⋙ Over.map (dD ≫ yoneda.map g₀)
  let κid : (domains.obj (Over.mk (𝟙 S))).left ⟶ yoneda.obj Y.scheme :=
    pullback.snd (yoneda.map (𝟙 S)) dD ≫ κ_D
  have hκid : κid ≫ yoneda.map Y.structureMap = (domains.obj (Over.mk (𝟙 S))).hom := by
    change (pullback.snd (yoneda.map (𝟙 S)) dD ≫ κ_D) ≫ yoneda.map Y.structureMap =
      (pullback.snd (yoneda.map (𝟙 S)) dD ≫ dD) ≫ yoneda.map g₀
    rw [hg₀, Category.assoc,
      Category.assoc (pullback.snd (yoneda.map (𝟙 S)) dD) dD (yoneda.map σ), hvD']
  let eK : domains.obj (Over.mk (𝟙 S)) ⟶ Over.mk (yoneda.map Y.structureMap) :=
    Over.homMk κid hκid
  let vHelem := homRep.inv.app (op (Over.mk (𝟙 S))) eK
  have hvH : vHelem.left = vH := hvHelem hκid
  let κp_D : Limits.pullback (yoneda.map p) dD ⟶ yoneda.obj Y.scheme :=
    pullback.snd (yoneda.map p) dD ≫ κ_D
  have hκp_D : κp_D ≫ yoneda.map Y.structureMap = (domains.obj (Over.mk p)).hom := by
    change (pullback.snd (yoneda.map p) dD ≫ κ_D) ≫ yoneda.map Y.structureMap =
      (pullback.snd (yoneda.map p) dD ≫ dD) ≫ yoneda.map g₀
    rw [hg₀, Category.assoc,
      Category.assoc (pullback.snd (yoneda.map p) dD) dD (yoneda.map σ), hvD']
  let eKp : domains.obj (Over.mk p) ⟶ Over.mk (yoneda.map Y.structureMap) :=
    Over.homMk κp_D hκp_D
  let u_p : (Over.mk p) ⟶ Over.mk (𝟙 S) := Over.homMk p rfl
  have hL : (domains.map u_p).left =
      Limits.pullback.lift (Limits.pullback.fst (yoneda.map p) dD ≫ yoneda.map p)
        (Limits.pullback.snd (yoneda.map p) dD)
        (by
          have hsub : (tests.obj (Over.mk (𝟙 S))).hom = yoneda.map (𝟙 S) := rfl
          rw [Category.assoc, hsub, ← Functor.map_comp]
          exact Limits.pullback.condition) := rfl
  have hpaste : domains.map u_p ≫ eK = eKp := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, hL]
    show Limits.pullback.lift _ _ _ ≫ (pullback.snd (yoneda.map (𝟙 S)) dD ≫ κ_D) = κp_D
    rw [← Category.assoc, Limits.pullback.lift_snd]
  have hvHW : (homRep.inv.app (op (Over.mk p)) eKp).left = yoneda.map p ≫ vH := by
    have hn : homRep.inv.app (op (Over.mk p)) eKp = tests.map u_p ≫ vHelem := by
      rw [← hpaste]
      exact NatTrans.naturality_apply homRep.inv u_p.op eK
    rw [hn, Over.comp_left, hvH]
    rfl
  let mp_e : (((markedCurveStack.{0} n).map p.op.toLoc).toFunctor).obj X ⟶
      (((markedCurveStack.{0} n).map p.op.toLoc).toFunctor).obj A :=
    (((markedCurveStack.{0} n).map p.op.toLoc).toFunctor).map m_e
  let mp_e_inv : (((markedCurveStack.{0} n).map p.op.toLoc).toFunctor).obj A ⟶
      (((markedCurveStack.{0} n).map p.op.toLoc).toFunctor).obj X :=
    (((markedCurveStack.{0} n).map p.op.toLoc).toFunctor).map m_e_inv
  have hφp_fst : (MarkedCurveSections.familyHom mp_e).left.hom ≫
        pullback.fst (familyOf A).space.hom.hom (yoneda.map p) =
      pullback.fst dD (yoneda.map p) ≫ φ.hom := by
    rw [HodgeAtoms.familyHom_restrict_map]
    exact (pullback.lift_fst _ _ _).trans
      (congrArg (pullback.fst (familyOf X).space.hom.hom (yoneda.map p) ≫ ·)
        hφhom.symm)
  have hφp_inv_fst : (MarkedCurveSections.familyHom mp_e_inv).left.hom ≫
        pullback.fst dD (yoneda.map p) =
      pullback.fst (familyOf A).space.hom.hom (yoneda.map p) ≫ φ.inv := by
    rw [HodgeAtoms.familyHom_restrict_map]
    exact (pullback.lift_fst _ _ _).trans
      (congrArg (pullback.fst (familyOf A).space.hom.hom (yoneda.map p) ≫ ·)
        hφinvhom)
  have hsyminv : (pullbackSymmetry (yoneda.map p) dD).inv ≫
        pullback.snd (yoneda.map p) dD =
      pullback.fst dD (yoneda.map p) :=
    pullbackSymmetry_inv_comp_snd _ _
  constructor
  · rintro ⟨ξ, hξprop, hξmap⟩
    let u : (degreeStableMapProperty Y n β).fullsubcategory.obj
        ⟨op (Over.mk (p ≫ σ))⟩ := ⟨ξ, hξprop⟩
    have h1 : IsMapOnFamily (sY := Y.structureMap) (s := ⟨op (Over.mk (p ≫ σ))⟩) u.obj
        ((((markedCurveStack.{0} n).map p.op.toLoc).toFunctor).obj X)
        ((pullbackSymmetry (yoneda.map p) dD).inv ≫ κp_D) := by
      have h := IsMapOnFamily.comp_familyHom hξmap mp_e
      have h2 : (MarkedCurveSections.familyHom mp_e).left.hom ≫
            (pullback.fst (familyOf A).space.hom.hom (yoneda.map p) ≫ v) =
          (pullbackSymmetry (yoneda.map p) dD).inv ≫ κp_D := by
        calc (MarkedCurveSections.familyHom mp_e).left.hom ≫
              (pullback.fst (familyOf A).space.hom.hom (yoneda.map p) ≫ v)
            = pullback.fst dD (yoneda.map p) ≫ κ_D := by
              show (MarkedCurveSections.familyHom mp_e).left.hom ≫
                  (pullback.fst (familyOf A).space.hom.hom (yoneda.map p) ≫ v) =
                pullback.fst dD (yoneda.map p) ≫ (φ.hom ≫ v)
              rw [← Category.assoc (MarkedCurveSections.familyHom mp_e).left.hom
                (pullback.fst (familyOf A).space.hom.hom (yoneda.map p)) v, hφp_fst,
                Category.assoc]
          _ = (pullbackSymmetry (yoneda.map p) dD).inv ≫ κp_D :=
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ κ_D) hsyminv)).symm
      exact h2 ▸ h
    obtain ⟨m, hm⟩ := exists_testCurveMap_eq (degreeStableMapProperty Y n β) p₀ mp X
      (s := ⟨op (Over.mk (p ≫ σ))⟩) p u κp_D h1
    obtain ⟨x, e, hx⟩ := exists_spaceRep_point iB hSliceB bCurve ib
      (degreeStableMapProperty Y n β) p₀ mp iM pS ip t R (Over.mk p)
      (hG V) (p ≫ σ) (by show p ≫ _ = p ≫ σ; rw [ht_g]) u m
    obtain ⟨k', u', e', h', hform'⟩ := hpointClean (Over.mk p) x
    have hk' : k' = p ≫ σ := by
      have h := sliceLift_base_of_fibre iM iB hSliceB p₀ pS ip t
        (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩) p _
        (spaceRep_test_snd R (Over.mk p) x) k' u' e'
      rw [ht_g] at h
      exact h.symm
    subst hk'
    haveI := sliceInclusion_full iM hSliceM (p ≫ σ)
    have hleft : (homRep.hom.app (op (Over.mk p)) (x ≫ Over.homMk j hj)).left =
        κp_D := by
      rw [hform',
        liftCurveMap_eq_of_lift (degreeStableMapProperty Y n β) p₀ mp iM iB pS bCurve ib ip t
          (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩) (Over.mk p).hom _ h'
          (p ≫ σ)
          u u' e e']
      exact hx.trans hm
    have hhom : homRep.hom.app (op (Over.mk p)) (x ≫ Over.homMk j hj) = eKp := by
      apply Over.OverMorphism.ext
      rw [hleft]
      rfl
    have hinv : homRep.inv.app (op (Over.mk p)) eKp = x ≫ Over.homMk j hj := by
      have h := congrArg (fun m => homRep.inv.app (op (Over.mk p)) m) hhom
      have h2 := Iso.hom_inv_id_apply (homRep.app (op (Over.mk p)))
        (show ((Over.post (X := S) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})).op ⋙
          yoneda.obj H).obj (op (Over.mk p)) from x ≫ Over.homMk j hj)
      exact h.symm.trans h2
    have hxl : x.left ≫ j = yoneda.map p ≫ vH := by
      have h2 := congrArg Over.Hom.left hinv
      rw [hvHW, Over.comp_left] at h2
      exact h2.symm
    exact (hrange_iff V p).mp ((hfactor V p).mp ⟨x, hxl⟩)
  · intro hr
    obtain ⟨g, hg⟩ := (hrange_iff V p).mpr hr
    obtain ⟨x, hx⟩ := (hfactor V p).mpr ⟨g, hg⟩
    obtain ⟨k, u, e, h, hform⟩ := hpointClean (Over.mk p) x
    have hk : k = p ≫ σ := by
      have h := sliceLift_base_of_fibre iM iB hSliceB p₀ pS ip t
        (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩) p _
        (spaceRep_test_snd R (Over.mk p) x) k u e
      rw [ht_g] at h
      exact h.symm
    subst hk
    have hinv : homRep.inv.app (op (Over.mk p)) eKp = x ≫ Over.homMk j hj := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left, hvHW]
      exact hx.symm
    have hhom : homRep.hom.app (op (Over.mk p)) (x ≫ Over.homMk j hj) = eKp := by
      rw [← hinv]
      exact Iso.inv_hom_id_apply (homRep.app (op (Over.mk p))) eKp
    have hζ : liftCurveMap (degreeStableMapProperty Y n β) p₀ mp iM iB pS bCurve ib ip t
        (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩) p _ h (p ≫ σ) u e =
        κp_D :=
      hform.symm.trans (congrArg Over.Hom.left hhom)
    rw [liftCurveMap_def, testCurveMap_def] at hζ
    have hmap1 : IsMapOnFamily (sY := Y.structureMap) (s := ⟨op (Over.mk (p ≫ σ))⟩) u.obj
        ((((markedCurveStack.{0} n).map p.op.toLoc).toFunctor).obj X)
        ((pullbackSymmetry (yoneda.map p) dD).inv ≫ κp_D) := by
      have hcomp := IsMapOnFamily.comp_familyHom (isMapOnFamily_smallCurveMap
        (degreeStableMapProperty Y n β) p₀ mp u)
        (fibreCurveComparison pS bCurve t p
          (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩) _ h ≫
          (bCurve.app ⟨op V⟩).toFunctor.map ((pS.app ⟨op V⟩).toFunctor.map e.inv) ≫
          liftCurveComparison p₀ iM iB pS bCurve ib ip u)
      have h2 : (MarkedCurveSections.familyHom
            (fibreCurveComparison pS bCurve t p
              (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩) _ h ≫
              (bCurve.app ⟨op V⟩).toFunctor.map ((pS.app ⟨op V⟩).toFunctor.map e.inv) ≫
              liftCurveComparison p₀ iM iB pS bCurve ib ip u)).left.hom ≫
            smallCurveMap (degreeStableMapProperty Y n β) p₀ mp u =
          (pullbackSymmetry (yoneda.map p) dD).inv ≫ κp_D := by
        calc (MarkedCurveSections.familyHom
              (fibreCurveComparison pS bCurve t p
                (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩) _ h ≫
                (bCurve.app ⟨op V⟩).toFunctor.map ((pS.app ⟨op V⟩).toFunctor.map e.inv) ≫
                liftCurveComparison p₀ iM iB pS bCurve ib ip u)).left.hom ≫
              smallCurveMap (degreeStableMapProperty Y n β) p₀ mp u
            = (pullbackSymmetry (yoneda.map p) dD).inv ≫
              ((pullbackSymmetry (yoneda.map p) dD).hom ≫
                (MarkedCurveSections.familyHom
                  (fibreCurveComparison pS bCurve t p
                    (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩) _ h ≫
                    (bCurve.app ⟨op V⟩).toFunctor.map
                      ((pS.app ⟨op V⟩).toFunctor.map e.inv) ≫
                    liftCurveComparison p₀ iM iB pS bCurve ib ip u)).left.hom ≫
                smallCurveMap (degreeStableMapProperty Y n β) p₀ mp u) := by
              simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          _ = (pullbackSymmetry (yoneda.map p) dD).inv ≫ κp_D :=
            congrArg _ hζ
      exact h2 ▸ hcomp
    have hκp : IsMapOnFamily (sY := Y.structureMap) (s := ⟨op (Over.mk (p ≫ σ))⟩) u.obj
        ((((markedCurveStack.{0} n).map p.op.toLoc).toFunctor).obj A)
        (pullback.fst (familyOf A).space.hom.hom (yoneda.map p) ≫ v) := by
      have h := IsMapOnFamily.comp_familyHom hmap1 mp_e_inv
      have h2 : (MarkedCurveSections.familyHom mp_e_inv).left.hom ≫
            ((pullbackSymmetry (yoneda.map p) dD).inv ≫ κp_D) =
          pullback.fst (familyOf A).space.hom.hom (yoneda.map p) ≫ v := by
        calc (MarkedCurveSections.familyHom mp_e_inv).left.hom ≫
              ((pullbackSymmetry (yoneda.map p) dD).inv ≫ κp_D)
            = (MarkedCurveSections.familyHom mp_e_inv).left.hom ≫
              (pullback.fst dD (yoneda.map p) ≫ κ_D) := by
              congr 1
              exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ κ_D) hsyminv)
          _ = pullback.fst (familyOf A).space.hom.hom (yoneda.map p) ≫
              (φ.inv ≫ κ_D) :=
            (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ κ_D) hφp_inv_fst).trans (Category.assoc _ _ _))
          _ = pullback.fst (familyOf A).space.hom.hom (yoneda.map p) ≫ v := by
              congr 1
              show φ.inv ≫ (φ.hom ≫ v) = v
              rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      exact h2 ▸ h
    exact ⟨u.obj, u.2, hκp⟩


@[blueprint "HodgeAtoms.Stack.markedMapOnFamilyOpen"]
theorem markedMapOnFamilyOpen (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (S : Scheme.{0}) (σ : S ⟶ Spec (.of ℂ)) (A : Family n S)
    (v : (familyOf A).space.left.obj ⟶ yoneda.obj Y.scheme)
    (hv : v ≫ yoneda.map Y.structureMap = (familyOf A).space.hom.hom ≫ yoneda.map σ) :
    ∃ O : S.Opens, ∀ (V : Scheme.{0}) (p : V ⟶ S),
      (∃ ξ : MarkedMapObject Y.structureMap (p ≫ σ) n,
        (degreeStableMapProperty Y n β).prop ⟨op (Over.mk (p ≫ σ))⟩ ξ ∧
        IsMapOnFamily (sY := Y.structureMap) (s := ⟨op (Over.mk (p ≫ σ))⟩) ξ
          (((markedCurveStack n).map p.op.toLoc).toFunctor.obj A)
          (pullback.fst (familyOf A).space.hom.hom (yoneda.map p) ≫ v)) ↔
        Set.range p ⊆ O := by
  classical
  haveI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  have hSq := stableMapUniversalSquare Y n β
  rw [stableMapUniversalSquareWith_eq] at hSq
  obtain ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, pS, q, bCurve, ib, ip, iq, hData⟩ := hSq
  have hSliceM := hData.1
  have hSliceB := hData.2.1
  have hMaps := hData.2.2.2.2.2.2
  have hReprQ := hMaps.2.2.1
  have hFamily := hMaps.2.2.2.1
  let Babs : SchPseudofunctor.{0} :=
    sliceExtension (prestableCurveStack n (Spec (.of ℂ)))
  let yA : Babs.obj ⟨op S⟩ := SliceExtension.mk σ A
  let t : (schemeStack S).toSchPseudofunctor ⟶ Babs :=
    (Pseudofunctor.yonedaPullback Babs S).obj yA
  have ht_id : (t.app ⟨op S⟩).toFunctor.obj
        (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩) =
      ((Babs.map (𝟙 S).op.toLoc).toFunctor).obj yA := rfl
  have ht_g : SliceExtension.g ((t.app ⟨op S⟩).toFunctor.obj
        (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩)) = σ := by
    rw [ht_id]
    exact (sliceExtension_g_map (𝟙 S) yA).trans
      (by rw [Category.id_comp]
          show SliceExtension.g (SliceExtension.mk
            (F := prestableCurveStack n (Spec (.of ℂ))) σ A) = σ
          exact sliceExtension_g_mk σ
            (show (prestableCurveStack n (Spec (.of ℂ))).obj ⟨op (Over.mk σ)⟩ from A))
  let D0 : (markedCurveStack.{0} n).obj ⟨op S⟩ :=
    ((t ≫ bCurve).app ⟨op S⟩).toFunctor.obj
      (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩)
  have hmapIdIso : ((Babs.map (𝟙 S).op.toLoc).toFunctor).obj yA ≅ yA :=
    (Cat.Hom.toNatIso (Babs.mapId ⟨op S⟩)).app yA
  have hincl : (iB.app ⟨op (Over.mk σ)⟩).toFunctor.obj
        (show (prestableCurveStack n (Spec (.of ℂ))).obj ⟨op (Over.mk σ)⟩ from A) ≅ yA := by
    rw [hSliceB.1 (Over.mk σ)]
    exact Iso.refl _
  haveI : IsIso ((ib.hom.as.app ⟨op (Over.mk σ)⟩).toNatTrans.app
      (show (prestableCurveStack n (Spec (.of ℂ))).obj ⟨op (Over.mk σ)⟩ from A)) :=
    isIso_sliceRetraction_app iB bCurve ib _
  have hretr : (bCurve.app ⟨op S⟩).toFunctor.obj
        ((iB.app ⟨op (Over.mk σ)⟩).toFunctor.obj
          (show (prestableCurveStack n (Spec (.of ℂ))).obj ⟨op (Over.mk σ)⟩ from A)) ≅ A :=
    asIso ((ib.hom.as.app ⟨op (Over.mk σ)⟩).toNatTrans.app _)
  let eD0 : D0 ≅ A :=
    ((bCurve.app ⟨op S⟩).toFunctor.mapIso (by
      show (t.app ⟨op S⟩).toFunctor.obj
          (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩) ≅ yA
      rw [ht_id]; exact hmapIdIso)) ≪≫
      ((bCurve.app ⟨op S⟩).toFunctor.mapIso hincl.symm) ≪≫ hretr
  let m_e : D0 ⟶ A := eD0.hom
  let m_e_inv : A ⟶ D0 := eD0.inv
  obtain ⟨φ, hφhom, hφbase, hφmark⟩ := exists_total_iso_of_familyHom m_e
  obtain ⟨φinv, hφinvhom, hφinvbase, hφinvmark⟩ := exists_total_iso_of_familyHom m_e_inv
  have hcomp2 : φinv.hom ≫ φ.hom = 𝟙 _ := by
    have hid : m_e_inv ≫ m_e = 𝟙 A := by
      show eD0.inv ≫ eD0.hom = 𝟙 A
      exact eD0.inv_hom_id
    have h := congrArg (fun r => (MarkedCurveSections.familyHom r).left.hom) hid
    rw [familyHom_comp_left_hom, ← hφhom, ← hφinvhom] at h
    rw [h]
    exact congrArg (fun r => r.left.hom) (HodgeAtoms.familyHom_id A)
  have hφinv_hom : φinv.hom = φ.inv :=
    (cancel_mono φ.hom).1 (hcomp2.trans (Iso.inv_hom_id φ).symm)
  let κ_D : (familyOf D0).space.left.obj ⟶ yoneda.obj Y.scheme := φ.hom ≫ v
  have hvD : κ_D ≫ yoneda.map Y.structureMap =
      (familyOf D0).space.hom.hom ≫ yoneda.map σ := by
    calc κ_D ≫ yoneda.map Y.structureMap
        = φ.hom ≫ ((familyOf A).space.hom.hom ≫ yoneda.map σ) := by
          rw [Category.assoc, hv]
      _ = (familyOf D0).space.hom.hom ≫ yoneda.map σ := by
          rw [← Category.assoc, hφbase]
  obtain ⟨R, H, j, hHalg, hOpenJ, hj, homRep, hpoint⟩ := hFamily S t
  obtain ⟨R', -⟩ := hReprQ.2.2 S t
  have hpointClean := hpoint_apply_liftCurveMap (sY := Y.structureMap)
    (S := Spec (.of ℂ)) (Y := Y.scheme) (degreeStableMapProperty Y n β) p₀ mp iM iB pS q
    bCurve ib ip t R' R H j hj homRep hpoint
  let dD : (familyOf D0).space.left.obj ⟶ yoneda.obj S := (familyOf D0).space.hom.hom
  let tests : Over S ⥤ Over (yoneda.obj S) :=
    Over.post (X := S) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})
  let g₀ : S ⟶ Spec (.of ℂ) :=
    SliceExtension.g ((t.app ⟨op S⟩).toFunctor.obj
      (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩))
  have hg₀ : g₀ = σ := ht_g
  let domains : Over S ⥤ Over (yoneda.obj (Spec (.of ℂ))) :=
    tests ⋙ Over.pullback dD ⋙ Over.map (dD ≫ yoneda.map g₀)
  let κid : (domains.obj (Over.mk (𝟙 S))).left ⟶ yoneda.obj Y.scheme :=
    pullback.snd (yoneda.map (𝟙 S)) dD ≫ κ_D
  have hκid : κid ≫ yoneda.map Y.structureMap = (domains.obj (Over.mk (𝟙 S))).hom := by
    change (pullback.snd (yoneda.map (𝟙 S)) dD ≫ κ_D) ≫ yoneda.map Y.structureMap =
      (pullback.snd (yoneda.map (𝟙 S)) dD ≫ dD) ≫ yoneda.map g₀
    rw [hg₀, Category.assoc,
      Category.assoc (pullback.snd (yoneda.map (𝟙 S)) dD) dD (yoneda.map σ), hvD]
  let eK : domains.obj (Over.mk (𝟙 S)) ⟶ Over.mk (yoneda.map Y.structureMap) :=
    Over.homMk κid hκid
  let vHelem := homRep.inv.app (op (Over.mk (𝟙 S))) eK
  let vH : yoneda.obj S ⟶ H.left := vHelem.left
  have hvH_hom : vH ≫ H.hom = yoneda.map (𝟙 S) := Over.w vHelem
  obtain ⟨b, sndV, fU, hpb⟩ := hOpenJ.rep vH
  have hsndV_open : IsOpenImmersion sndV := hOpenJ.property vH fU sndV hpb
  let O : S.Opens := sndV.opensRange
  let e0 : b ≅ O.toScheme := sndV.isoOpensRange
  have he0 : e0.hom ≫ O.ι = sndV := sndV.isoOpensRange_hom_ι
  have hfU_base : fU ≫ R.toBase = yoneda.map sndV := by
    calc fU ≫ R.toBase = fU ≫ (j ≫ H.hom) := by rw [← hj]
      _ = (fU ≫ j) ≫ H.hom := (Category.assoc _ _ _).symm
      _ = (yoneda.map sndV ≫ vH) ≫ H.hom := by rw [hpb.w]
      _ = yoneda.map sndV ≫ (vH ≫ H.hom) := Category.assoc _ _ _
      _ = yoneda.map sndV ≫ yoneda.map (𝟙 S) := by rw [hvH_hom]
      _ = yoneda.map sndV := by rw [yoneda.map_id, Category.comp_id]
  have hfactor : ∀ (V : Scheme.{0}) (p : V ⟶ S),
      (∃ x : tests.obj (Over.mk p) ⟶ Over.mk R.toBase,
        x.left ≫ j = yoneda.map p ≫ vH) ↔
        ∃ g : V ⟶ O.toScheme, g ≫ O.ι = p := by
    intro V p
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨hh', hh'f, hh's⟩ := hpb.exists_lift x.left (yoneda.map p) hx
      let hh : V ⟶ b := yoneda.preimage hh'
      have hhmap : yoneda.map hh = hh' := yoneda.map_preimage hh'
      have hhsnd : hh ≫ sndV = p := by
        have hcomp : yoneda.map (hh ≫ sndV) = yoneda.map p := by
          rw [Functor.map_comp, hhmap]; exact hh's
        exact yoneda.map_injective hcomp
      exact ⟨hh ≫ e0.hom, by rw [Category.assoc, he0, hhsnd]⟩
    · rintro ⟨g', hg'⟩
      let hh : V ⟶ b := g' ≫ e0.inv
      have hhsnd : hh ≫ sndV = p := by
        calc hh ≫ sndV = (g' ≫ e0.inv) ≫ (e0.hom ≫ O.ι) := by rw [he0]
          _ = g' ≫ (e0.inv ≫ e0.hom) ≫ O.ι := by simp only [Category.assoc]
          _ = p := by rw [Iso.inv_hom_id, Category.id_comp, hg']
      have hleft : (yoneda.map hh ≫ fU) ≫ j = yoneda.map p ≫ vH := by
        calc (yoneda.map hh ≫ fU) ≫ j = yoneda.map hh ≫ (fU ≫ j) :=
            Category.assoc _ _ _
          _ = yoneda.map hh ≫ (yoneda.map sndV ≫ vH) := by rw [hpb.w]
          _ = yoneda.map (hh ≫ sndV) ≫ vH := by
              rw [← Category.assoc, ← Functor.map_comp]
          _ = yoneda.map p ≫ vH := by rw [hhsnd]
      have hbase : (yoneda.map hh ≫ fU) ≫ R.toBase = yoneda.map p := by
        calc (yoneda.map hh ≫ fU) ≫ R.toBase
            = yoneda.map hh ≫ (fU ≫ R.toBase) := Category.assoc _ _ _
          _ = yoneda.map hh ≫ yoneda.map sndV := by rw [hfU_base]
          _ = yoneda.map (hh ≫ sndV) := (Functor.map_comp _ _ _).symm
          _ = yoneda.map p := by rw [hhsnd]
      exact ⟨Over.homMk (yoneda.map hh ≫ fU) hbase, hleft⟩
  have hrange_iff : ∀ (V : Scheme.{0}) (p : V ⟶ S),
      (∃ g : V ⟶ O.toScheme, g ≫ O.ι = p) ↔ Set.range p ⊆ O := by
    intro V p
    constructor
    · rintro ⟨g, hg⟩ y hy
      obtain ⟨w, rfl⟩ := hy
      rw [← hg]
      exact (g w).2
    · intro hr
      have hr' : Set.range p ⊆ Set.range O.ι := by
        intro y hy
        obtain ⟨w, rfl⟩ := hy
        exact ⟨⟨p w, hr ⟨w, rfl⟩⟩, rfl⟩
      exact ⟨IsOpenImmersion.lift O.ι p hr', IsOpenImmersion.lift_fac O.ι p hr'⟩
  refine ⟨O, markedMapOnFamilyOpen_aux p₀ mp iM iB pS bCurve ib ip hSliceM hSliceB σ A v t
    ht_g φ hφbase m_e m_e_inv hφhom (hφinvhom.symm.trans hφinv_hom) R H j hj homRep hpointClean
    (fun V => hReprQ.2.1 V) hvD vH ?_ O hfactor hrange_iff⟩
  intro hκid
  have heK : Over.homMk (pullback.snd (yoneda.map (𝟙 S)) (familyOf D0).space.hom.hom ≫
        (φ.hom ≫ v)) hκid = eK := by
    apply Over.OverMorphism.ext
    rfl
  rw [heK]

end One
end HodgeAtoms.Stack
