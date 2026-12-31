module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.InducedTopology

import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.pseudofunctor_is_stack_iff_forget
import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.trivial_torsor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_descent_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_isStack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.pullback_smul
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.site_equivalence_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.lifts
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.FiberedCategory.FiberedInGroupoids
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck
import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

public section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open Bicategory
open scoped Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

section GeneralPointsComparison

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Type 1} [Category.{1} D] {K : GrothendieckTopology D}

/-- The universe-lifted sheaf of sections over `U` of a morphism `π : E ⟶ tests U`. -/
private noncomputable def uliftPointsSheaf (tests : D ⥤ Over S) [tests.IsEquivalence]
    (hK : tests.inducedTopology (GrothendieckTopology.over Scheme.fppfTopology S) = K)
    {U : D} {E : Over S} (π : E ⟶ tests.obj U) :
    Sheaf (K.over U) (Type 1) :=
  let sh0 : Sheaf (K.over U) (Type 0) :=
    ⟨(Over.post tests).op ⋙ yoneda.obj (Over.mk π), by
      subst hK
      have : tests.IsContinuous
          (tests.inducedTopology (GrothendieckTopology.over Scheme.fppfTopology S))
          (GrothendieckTopology.over Scheme.fppfTopology S) := inferInstance
      have := Stacks.CategoryTheory.Functor.isContinuous_overPost
        (tests.inducedTopology (GrothendieckTopology.over Scheme.fppfTopology S))
        (GrothendieckTopology.over Scheme.fppfTopology S) tests U
      exact (Over.post tests).op_comp_isSheaf _
        ((GrothendieckTopology.over Scheme.fppfTopology S).over (tests.obj U))
        ⟨yoneda.obj (Over.mk π), (isSheaf_iff_isSheaf_of_type _ _).2
          (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)⟩⟩
  (sheafCompose (K.over U) uliftFunctor.{1, 0}).obj sh0

section PointsFunctor

variable (tests : D ⥤ Over S) [tests.IsEquivalence]
  (hK : tests.inducedTopology (GrothendieckTopology.over Scheme.fppfTopology S) = K)
  {G C : Over S} [GrpObj G] [ModObj G C]
  {A B : Sheaf K AddCommGrpCat.{1}} (d : A ⟶ B)
  (pG : tests.op ⋙ yoneda.obj G ⋙ uliftFunctor.{1, 0} ≅ A.obj ⋙ forget AddCommGrpCat)
  (pC : tests.op ⋙ yoneda.obj C ⋙ uliftFunctor.{1, 0} ≅ B.obj ⋙ forget AddCommGrpCat)

private noncomputable def uliftGrpInv (V : D) (a : A.obj.obj (op V)) : tests.obj V ⟶ G :=
  (pG.inv.app (op V) a).down

/-- The object of the abelian quotient stack given by universe-lifted sections of a geometric
torsor over `tests U`. -/
private noncomputable def uliftPointsObj
    (hG_mul : ∀ V (x y : tests.obj V ⟶ G),
      pG.hom.app (op V) (ULift.up (x * y)) =
        pG.hom.app (op V) (ULift.up x) + pG.hom.app (op V) (ULift.up y))
    (hC_act : ∀ V (v : tests.obj V ⟶ G) (c : tests.obj V ⟶ C),
      pC.hom.app (op V) (ULift.up (v • c)) =
        @HAdd.hAdd (B.obj.obj (op V)) (B.obj.obj (op V)) (B.obj.obj (op V)) _
          (d.hom.app (op V) (pG.hom.app (op V) (ULift.up v)))
          (pC.hom.app (op V) (ULift.up c)))
    {U : D} (x : QuotientStackObj G C (tests.obj U)) :
    sliceQuotientObjects K A B d U := by
  have hpG_inv_hom : ∀ V (a : A.obj.obj (op V)),
      pG.hom.app (op V) (ULift.up (uliftGrpInv tests pG V a)) = a := fun V a =>
    congrArg (fun f : (A.obj ⋙ forget AddCommGrpCat).obj (op V) ⟶ _ => f a)
      (NatTrans.congr_app pG.inv_hom_id (op V))
  have hpG_hom_inv : ∀ V (v : tests.obj V ⟶ G),
      uliftGrpInv tests pG V (pG.hom.app (op V) (ULift.up v)) = v := fun V v =>
    congrArg ULift.down (congrArg
      (fun f : (tests.op ⋙ yoneda.obj G ⋙ uliftFunctor.{1, 0}).obj (op V) ⟶ _ => f (ULift.up v))
      (NatTrans.congr_app pG.hom_inv_id (op V)))
  have hpG_inv_nat : ∀ {V W : D} (f : V ⟶ W) (a : A.obj.obj (op W)),
      uliftGrpInv tests pG V (A.obj.map f.op a) = tests.map f ≫ uliftGrpInv tests pG W a :=
    fun {V W} f a =>
      congrArg ULift.down (congrArg
        (fun k : (A.obj ⋙ forget AddCommGrpCat).obj (op W) ⟶ _ => k a)
        (pG.inv.naturality f.op))
  have hpC_hom_nat : ∀ {V W : D} (f : V ⟶ W) (c : tests.obj W ⟶ C),
      B.obj.map f.op (pC.hom.app (op W) (ULift.up c)) =
        pC.hom.app (op V) (ULift.up (tests.map f ≫ c)) :=
    fun {V W} f c =>
      (congrArg (fun k : (tests.op ⋙ yoneda.obj C ⋙ uliftFunctor.{1, 0}).obj (op W) ⟶ _ =>
        k (ULift.up c)) (pC.hom.naturality f.op)).symm
  have hG_inv_zero : ∀ V, uliftGrpInv tests pG V 0 = (1 : tests.obj V ⟶ G) := by
    intro V
    have h1 : pG.hom.app (op V) (ULift.up (1 : tests.obj V ⟶ G)) = 0 := by
      have h := hG_mul V 1 1
      rw [mul_one] at h
      exact add_eq_left.1 h.symm
    exact (congrArg (uliftGrpInv tests pG V) h1).symm.trans (hpG_hom_inv V 1)
  have hG_inv_add : ∀ V (a b : A.obj.obj (op V)),
      uliftGrpInv tests pG V (a + b) = uliftGrpInv tests pG V a * uliftGrpInv tests pG V b := by
    intro V a b
    have h := hG_mul V (uliftGrpInv tests pG V a) (uliftGrpInv tests pG V b)
    rw [hpG_inv_hom V a, hpG_inv_hom V b] at h
    exact (congrArg (uliftGrpInv tests pG V) h.symm).trans (hpG_hom_inv V _)
  have hsmul_comp : ∀ {Z : Over S} (m : Z ⟶ G) (s : Z ⟶ x.E), (m • s) ≫ x.π = s ≫ x.π := by
    intro Z m s
    rw [Hom.smul_def, Category.assoc, x.isTorsor.actOver, lift_snd_assoc]
  let act : ∀ (W : Over U), A.obj.obj (op W.left) →
      ULift.{1, 0} ((Over.post tests).obj W ⟶ Over.mk x.π) →
      ULift.{1, 0} ((Over.post tests).obj W ⟶ Over.mk x.π) :=
    fun W a s => ULift.up (Over.homMk
      (uliftGrpInv tests pG W.left a • (show tests.obj W.left ⟶ x.E from s.down.left))
      ((hsmul_comp _ _).trans (Over.w s.down)))
  refine
    { torsor :=
        { sheaf := uliftPointsSheaf tests hK x.π
          mulAction := fun W =>
            { smul := fun g s =>
                act W.unop ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm g).toAdd s
              one_smul := fun s => by
                apply ULift.ext
                apply Over.OverMorphism.ext
                change uliftGrpInv tests pG W.unop.left
                  ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm 1).toAdd •
                  (show tests.obj W.unop.left ⟶ x.E from s.down.left) = s.down.left
                rw [map_one, toAdd_one, hG_inv_zero, one_smul]
              mul_smul := fun g h s => by
                apply ULift.ext
                apply Over.OverMorphism.ext
                change uliftGrpInv tests pG W.unop.left
                  ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm (g * h)).toAdd •
                  (show tests.obj W.unop.left ⟶ x.E from s.down.left) = _
                rw [map_mul, toAdd_mul, hG_inv_add, mul_smul]
                rfl }
          map_smul := fun {W W'} f g s => by
            obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) W).surjective g
            apply ULift.ext
            apply Over.OverMorphism.ext
            let sL : tests.obj W.unop.left ⟶ x.E := s.down.left
            change tests.map f.unop.left ≫
                (uliftGrpInv tests pG W.unop.left
                  ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm
                    (abelianSheafToGrpSheafObjEquiv (A.over U) W a)).toAdd • sL) =
              uliftGrpInv tests pG W'.unop.left
                ((abelianSheafToGrpSheafObjEquiv (A.over U) W').symm
                  (((abelianSheafToGrpSheaf (K.over U)).obj (A.over U)).obj.map f
                    (abelianSheafToGrpSheafObjEquiv (A.over U) W a))).toAdd •
                (tests.map f.unop.left ≫ sL)
            rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv,
              MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, toAdd_ofAdd]
            refine (ModObj.comp_smul _ _ _).trans ?_
            exact congrArg (· • (tests.map f.unop.left ≫ sL))
              (hpG_inv_nat f.unop.left a.toAdd).symm
          coversTop := fun W => by
            have := x.isTorsor.isFlat
            have := x.isTorsor.isSurjective
            have := x.isTorsor.locallyOfFinitePresentation
            have hR : ∃ R ∈ K U, ∀ ⦃Y' : D⦄ (f : Y' ⟶ U), R f →
                ∃ k : tests.obj Y' ⟶ x.E, k ≫ x.π = tests.map f := by
              subst hK
              have hp : Sieve.generate (Presieve.singleton x.π) ∈
                  (GrothendieckTopology.over Scheme.fppfTopology S) (tests.obj U) := by
                rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_generate]
                refine GrothendieckTopology.superset_covering _ ?_
                  (Precoverage.generate_mem_toGrothendieck x.π.left.singleton_mem_fppfPrecoverage)
                rw [Sieve.generate_le_iff]
                rintro _ _ ⟨⟩
                exact Sieve.le_generate _ _ _
                  ⟨_, x.π, 𝟙 _, Presieve.singleton.mk, (Category.id_comp _).symm⟩
              have : tests.IsCocontinuous
                  (tests.inducedTopology (GrothendieckTopology.over Scheme.fppfTopology S))
                  (GrothendieckTopology.over Scheme.fppfTopology S) := inferInstance
              refine ⟨_, tests.cover_lift _ _ hp, fun Y' f hf => ?_⟩
              obtain ⟨Z, h, g, hg, e⟩ := hf
              cases hg
              exact ⟨h, e⟩
            obtain ⟨R, hR, hl⟩ := hR
            rw [GrothendieckTopology.mem_over_iff]
            refine GrothendieckTopology.superset_covering _ ?_ (K.pullback_stable W.hom hR)
            intro Y f hf
            obtain ⟨k, hk⟩ := hl _ hf
            rw [Sieve.overEquiv_iff]
            exact ⟨⟨Over.mk (f ≫ W.hom), ⟨ULift.up (Over.homMk k hk)⟩⟩, ⟨𝟙 _⟩⟩
          bijective := fun W => by
            refine ⟨fun ⟨g₁, s₁⟩ ⟨g₂, s₂⟩ h => ?_, fun ⟨t, s⟩ => ?_⟩
            · obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 h
              let sL : tests.obj W.unop.left ⟶ x.E := s₁.down.left
              have hm := (IsFppfGTorsor.existsUnique_smul_eq (G := G) x.π sL
                (uliftGrpInv tests pG W.unop.left
                  ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm g₁).toAdd • sL)
                (hsmul_comp _ _).symm).unique rfl
                (congrArg (fun r : ULift.{1, 0} ((Over.post tests).obj W.unop ⟶ Over.mk x.π) =>
                  (show tests.obj W.unop.left ⟶ x.E from r.down.left)) h1.symm)
              have ha : ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm g₁).toAdd =
                  ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm g₂).toAdd := by
                have := congrArg (fun m => pG.hom.app (op W.unop.left) (ULift.up m)) hm
                simpa only [hpG_inv_hom] using this
              exact Prod.ext ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm.injective
                (Multiplicative.toAdd.injective ha)) rfl
            · obtain ⟨m, hm, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) x.π
                (show tests.obj W.unop.left ⟶ x.E from s.down.left)
                (show tests.obj W.unop.left ⟶ x.E from t.down.left)
                ((Over.w s.down).trans (Over.w t.down).symm)
              refine ⟨(abelianSheafToGrpSheafObjEquiv (A.over U) W
                (Multiplicative.ofAdd (pG.hom.app (op W.unop.left) (ULift.up m))), s),
                Prod.ext ?_ rfl⟩
              apply ULift.ext
              apply Over.OverMorphism.ext
              change uliftGrpInv tests pG W.unop.left
                ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm
                  (abelianSheafToGrpSheafObjEquiv (A.over U) W
                    (Multiplicative.ofAdd (pG.hom.app (op W.unop.left) (ULift.up m))))).toAdd •
                (show tests.obj W.unop.left ⟶ x.E from s.down.left) = t.down.left
              rw [MulEquiv.symm_apply_apply, toAdd_ofAdd, hpG_hom_inv]
              exact hm }
      toB := fun W s => pC.hom.app (op W.left) (ULift.up (s.down.left ≫ x.eps))
      toB_natural := fun {W W'} f s => by
        refine (hpC_hom_nat f.left _).trans ?_
        exact congrArg (fun k => pC.hom.app (op W.left) (ULift.up k)) (Category.assoc _ _ _).symm
      equivariant := fun W a s => by
        change pC.hom.app (op W.left) (ULift.up
          ((uliftGrpInv tests pG W.left
            ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).symm
              (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
                (Multiplicative.ofAdd a))).toAdd •
              (show tests.obj W.left ⟶ x.E from s.down.left)) ≫ x.eps)) = _
        rw [MulEquiv.symm_apply_apply, toAdd_ofAdd, IsModHom.map_smul x.eps,
          hC_act W.left (uliftGrpInv tests pG W.left a) (s.down.left ≫ x.eps), hpG_inv_hom]
        rfl }

private lemma uliftPointsObj_smul
    (hG_mul : ∀ V (x y : tests.obj V ⟶ G),
      pG.hom.app (op V) (ULift.up (x * y)) =
        pG.hom.app (op V) (ULift.up x) + pG.hom.app (op V) (ULift.up y))
    (hC_act : ∀ V (v : tests.obj V ⟶ G) (c : tests.obj V ⟶ C),
      pC.hom.app (op V) (ULift.up (v • c)) =
        @HAdd.hAdd (B.obj.obj (op V)) (B.obj.obj (op V)) (B.obj.obj (op V)) _
          (d.hom.app (op V) (pG.hom.app (op V) (ULift.up v)))
          (pC.hom.app (op V) (ULift.up c)))
    {U : D} (x : QuotientStackObj G C (tests.obj U)) (W : Over U) (a : A.obj.obj (op W.left))
    (s : (Over.post tests).obj W ⟶ Over.mk x.π) :
    (show tests.obj W.left ⟶ x.E from
      ((@HSMul.hSMul _ ((uliftPointsObj tests hK d pG pC hG_mul hC_act x).torsor.sheaf.obj.obj (op W))
        _ instHSMul (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a))
        (ULift.up s) : ULift.{1, 0} ((Over.post tests).obj W ⟶ Over.mk x.π)).down).left) =
      uliftGrpInv tests pG W.left a • (show tests.obj W.left ⟶ x.E from s.left) := by
  change uliftGrpInv tests pG W.left
    ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).symm
      (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
        (Multiplicative.ofAdd a))).toAdd • (show tests.obj W.left ⟶ x.E from s.left) = _
  rw [MulEquiv.symm_apply_apply, toAdd_ofAdd]

/-- The functor sending geometric torsors over `tests U` to universe-lifted sheaf torsors over `U`. -/
private noncomputable def uliftPointsFunctor
    (hG_mul : ∀ V (x y : tests.obj V ⟶ G),
      pG.hom.app (op V) (ULift.up (x * y)) =
        pG.hom.app (op V) (ULift.up x) + pG.hom.app (op V) (ULift.up y))
    (hC_act : ∀ V (v : tests.obj V ⟶ G) (c : tests.obj V ⟶ C),
      pC.hom.app (op V) (ULift.up (v • c)) =
        @HAdd.hAdd (B.obj.obj (op V)) (B.obj.obj (op V)) (B.obj.obj (op V)) _
          (d.hom.app (op V) (pG.hom.app (op V) (ULift.up v)))
          (pC.hom.app (op V) (ULift.up c)))
    (U : D) :
    QuotientStackObj G C (tests.obj U) ⥤ sliceQuotientObjects K A B d U where
  obj := uliftPointsObj tests hK d pG pC hG_mul hC_act
  map {x y} f :=
    { toIso := asIso (X := (uliftPointsObj tests hK d pG pC hG_mul hC_act x).torsor)
        (Y := (uliftPointsObj tests hK d pG pC hG_mul hC_act y).torsor)
        ⟨⟨Functor.whiskerRight
            (Functor.whiskerLeft (Over.post tests).op
              (yoneda.map (Over.homMk f.u f.overT : Over.mk x.π ⟶ Over.mk y.π)))
            uliftFunctor.{1, 0}⟩,
          fun W g s => by
            apply ULift.ext
            apply Over.OverMorphism.ext
            exact IsModHom.map_smul (M := G) f.u _
              (show tests.obj W.unop.left ⟶ x.E from s.down.left)⟩
      compatible := fun W s => by
        refine congrArg (fun k => pC.hom.app (op W.left) (ULift.up k)) ?_
        exact (Category.assoc _ _ _).trans (congrArg (s.down.left ≫ ·) f.commutes) }
  map_id x := by
    apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.hom_ext; ext W s
    exact ULift.ext (Over.OverMorphism.ext (Category.comp_id s.down.left))
  map_comp {x _ _} f g := by
    apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.hom_ext; ext W s
    exact ULift.ext (Over.OverMorphism.ext (Category.assoc s.down.left f.u g.u).symm)

private noncomputable def uliftPointsFunctor_fullyFaithful
    (hG_mul : ∀ V (x y : tests.obj V ⟶ G),
      pG.hom.app (op V) (ULift.up (x * y)) =
        pG.hom.app (op V) (ULift.up x) + pG.hom.app (op V) (ULift.up y))
    (hC_act : ∀ V (v : tests.obj V ⟶ G) (c : tests.obj V ⟶ C),
      pC.hom.app (op V) (ULift.up (v • c)) =
        @HAdd.hAdd (B.obj.obj (op V)) (B.obj.obj (op V)) (B.obj.obj (op V)) _
          (d.hom.app (op V) (pG.hom.app (op V) (ULift.up v)))
          (pC.hom.app (op V) (ULift.up c)))
    (U : D) :
    (uliftPointsFunctor tests hK d pG pC hG_mul hC_act U).FullyFaithful := by
  have hpG_hom_inv : ∀ V (v : tests.obj V ⟶ G),
      uliftGrpInv tests pG V (pG.hom.app (op V) (ULift.up v)) = v := fun V v =>
    congrArg ULift.down (congrArg
      (fun f : (tests.op ⋙ yoneda.obj G ⋙ uliftFunctor.{1, 0}).obj (op V) ⟶ _ => f (ULift.up v))
      (NatTrans.congr_app pG.hom_inv_id (op V)))
  have existsUnique_of_pts :
      ∀ {P Q : Over (tests.obj U)}
        (φ : ∀ W : Over U, ((Over.post tests).obj W ⟶ P) → ((Over.post tests).obj W ⟶ Q)),
        (∀ {W W'} (f : W ⟶ W') (s : (Over.post tests).obj W' ⟶ P),
          φ W ((Over.post tests).map f ≫ s) = (Over.post tests).map f ≫ φ W' s) →
        ∃! v : P ⟶ Q, ∀ W s, φ W s = s ≫ v := by
    intro P Q φ hφ
    let K' := Over.post (X := U) tests
    let e := K'.objObjPreimageIso P
    refine ⟨e.inv ≫ φ _ e.hom, fun W s => ?_, fun v hv => ?_⟩
    · obtain ⟨t, ht⟩ := K'.map_surjective (s ≫ e.inv)
      have hs : s = K'.map t ≫ e.hom := by rw [ht, Category.assoc, e.inv_hom_id, Category.comp_id]
      rw [← Category.assoc, ← ht, ← hφ, ← hs]
    · rw [hv, Iso.inv_hom_id_assoc]
  have : (uliftPointsFunctor tests hK d pG pC hG_mul hC_act U).Faithful := ⟨fun {x y} f g hfg => by
    obtain ⟨v, -, hv⟩ := existsUnique_of_pts (P := Over.mk x.π) (Q := Over.mk y.π)
      (fun W s => s ≫ (Over.homMk f.u f.overT : Over.mk x.π ⟶ Over.mk y.π))
      (fun _ _ => Category.assoc _ _ _)
    have h1 := hv (Over.homMk f.u f.overT) fun _ _ => rfl
    have h2 := hv (Over.homMk g.u g.overT) fun W s =>
      congrArg ULift.down (congrArg (fun k : uliftPointsObj tests hK d pG pC hG_mul hC_act x ⟶
        uliftPointsObj tests hK d pG pC hG_mul hC_act y =>
          k.toIso.hom.hom.hom.app (op W) (ULift.up s)) hfg)
    exact QuotientStackHom.ext (congrArg CommaMorphism.left (h1.trans h2.symm))⟩
  have : (uliftPointsFunctor tests hK d pG pC hG_mul hC_act U).Full := ⟨fun {x y} φ => by
    let a : ∀ W : Over U, ((Over.post tests).obj W ⟶ Over.mk x.π) →
        ((Over.post tests).obj W ⟶ Over.mk y.π) :=
      fun W s => (φ.toIso.hom.hom.hom.app (op W) (ULift.up s)).down
    let b : ∀ W : Over U, ((Over.post tests).obj W ⟶ Over.mk y.π) →
        ((Over.post tests).obj W ⟶ Over.mk x.π) :=
      fun W s => (φ.toIso.inv.hom.hom.app (op W) (ULift.up s)).down
    have ha : ∀ {W W'} (f : W ⟶ W') s, a W ((Over.post tests).map f ≫ s) =
        (Over.post tests).map f ≫ a W' s := fun f s =>
      congrArg ULift.down (congrArg (fun k : ULift.{1, 0} _ ⟶ _ => k (ULift.up s))
        (φ.toIso.hom.hom.hom.naturality f.op))
    have hb : ∀ {W W'} (f : W ⟶ W') s, b W ((Over.post tests).map f ≫ s) =
        (Over.post tests).map f ≫ b W' s := fun f s =>
      congrArg ULift.down (congrArg (fun k : ULift.{1, 0} _ ⟶ _ => k (ULift.up s))
        (φ.toIso.inv.hom.hom.naturality f.op))
    have hab : ∀ W s, b W (a W s) = s := fun W s =>
      congrArg ULift.down (congrArg (fun k : (uliftPointsObj tests hK d pG pC hG_mul hC_act x).torsor ⟶ _ =>
        k.hom.hom.app (op W) (ULift.up s)) φ.toIso.hom_inv_id)
    have hba : ∀ W s, a W (b W s) = s := fun W s =>
      congrArg ULift.down (congrArg (fun k : (uliftPointsObj tests hK d pG pC hG_mul hC_act y).torsor ⟶ _ =>
        k.hom.hom.app (op W) (ULift.up s)) φ.toIso.inv_hom_id)
    obtain ⟨v, hv, -⟩ := existsUnique_of_pts a ha
    obtain ⟨v', hv', -⟩ := existsUnique_of_pts b hb
    have hvv' : v ≫ v' = 𝟙 _ := by
      refine (existsUnique_of_pts (fun _ s => s) (fun _ _ => rfl)).unique (fun W s => ?_)
        (fun W s => (Category.comp_id s).symm)
      rw [← Category.assoc, ← hv, ← hv', hab]
    have hv'v : v' ≫ v = 𝟙 _ := by
      refine (existsUnique_of_pts (fun _ s => s) (fun _ _ => rfl)).unique (fun W s => ?_)
        (fun W s => (Category.comp_id s).symm)
      rw [← Category.assoc, ← hv', ← hv, hba]
    let vL : x.E ⟶ y.E := v.left
    have heq : IsModHom G vL := by
      refine ⟨?_⟩
      let e := tests.objObjPreimageIso (G ⊗ x.E)
      have hpts : ∀ (Y : D) (m : tests.obj Y ⟶ G) (s : tests.obj Y ⟶ x.E),
          (m • s) ≫ vL = m • (s ≫ vL) := by
        intro Y m s
        let W : Over U := Over.mk (tests.preimage (s ≫ x.π))
        let s' : (Over.post tests).obj W ⟶ Over.mk x.π := Over.homMk s (tests.map_preimage _).symm
        let sU : (uliftPointsObj tests hK d pG pC hG_mul hC_act x).torsor.sheaf.obj.obj (op W) :=
          ULift.up s'
        let gW := abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
          (Multiplicative.ofAdd (pG.hom.app (op Y) (ULift.up m)))
        have h1 := φ.toIso.hom.map_smul (op W) gW sU
        have h1' := congrArg (fun r : ULift.{1, 0} ((Over.post tests).obj W ⟶ Over.mk y.π) =>
          (show tests.obj Y ⟶ y.E from r.down.left)) h1
        have hL : (show tests.obj Y ⟶ y.E from
            (φ.toIso.hom.hom.hom.app (op W) (gW • sU)).down.left) = (m • s) ≫ vL := by
          have := hv W (gW • sU).down
          have h2 := congrArg CommaMorphism.left this
          have hsm : (show tests.obj Y ⟶ x.E from (gW • sU).down.left) =
              uliftGrpInv tests pG Y (pG.hom.app (op Y) (ULift.up m)) • s :=
            uliftPointsObj_smul tests hK d pG pC hG_mul hC_act x W
              (pG.hom.app (op Y) (ULift.up m)) s'
          refine h2.trans (congrArg (· ≫ vL) ?_)
          exact hsm.trans (congrArg (· • s) (hpG_hom_inv Y m))
        have hR : (show tests.obj Y ⟶ y.E from
            (gW • φ.toIso.hom.hom.hom.app (op W) sU).down.left) = m • (s ≫ vL) := by
          have h2 := uliftPointsObj_smul tests hK d pG pC hG_mul hC_act y W
            (pG.hom.app (op Y) (ULift.up m)) (a W s')
          refine h2.trans ?_
          change uliftGrpInv tests pG Y (pG.hom.app (op Y) (ULift.up m)) •
            (show tests.obj Y ⟶ y.E from (a W s').left) = m • (s ≫ vL)
          rw [hpG_hom_inv Y m, hv W s']
          rfl
        exact hL.symm.trans (h1'.trans hR)
      have h1 := hpts _ (e.hom ≫ fst G x.E) (e.hom ≫ snd G x.E)
      rw [← cancel_epi e.hom]
      simp only [Hom.smul_def] at h1
      have h2 : lift (e.hom ≫ fst G x.E) (e.hom ≫ snd G x.E) = e.hom := by ext1 <;> simp
      have h3 : lift (e.hom ≫ fst G x.E) ((e.hom ≫ snd G x.E) ≫ vL) = e.hom ≫ G ◁ vL := by
        ext1 <;> simp
      rw [h2, h3] at h1
      simpa using h1
    refine ⟨
      { u := vL
        overT := Over.w v
        isIso := ⟨⟨v'.left, congrArg CommaMorphism.left hvv', congrArg CommaMorphism.left hv'v⟩⟩
        equivariant := heq
        commutes := ?_ }, ?_⟩
    · let e := tests.objObjPreimageIso x.E
      let W : Over U := Over.mk (tests.preimage (e.hom ≫ x.π))
      let s' : (Over.post tests).obj W ⟶ Over.mk x.π := Over.homMk e.hom (tests.map_preimage _).symm
      have h1 := φ.compatible W (ULift.up s')
      have h2 : pC.hom.app (op W.left) (ULift.up ((a W s').left ≫ y.eps)) =
          pC.hom.app (op W.left) (ULift.up (e.hom ≫ x.eps)) := h1
      rw [hv] at h2
      have h3 := congrArg (fun b => (pC.inv.app (op W.left) b).down) h2
      have hpC_hom_inv : ∀ (c : tests.obj W.left ⟶ C),
          (pC.inv.app (op W.left) (pC.hom.app (op W.left) (ULift.up c))).down = c := fun c =>
        congrArg ULift.down (congrArg
          (fun k : (tests.op ⋙ yoneda.obj C ⋙ uliftFunctor.{1, 0}).obj (op W.left) ⟶ _ =>
            k (ULift.up c)) (NatTrans.congr_app pC.hom_inv_id (op W.left)))
      have h4 : (e.hom ≫ vL) ≫ y.eps = e.hom ≫ x.eps :=
        (hpC_hom_inv _).symm.trans (h3.trans (hpC_hom_inv _))
      rwa [Category.assoc, cancel_epi] at h4
    · apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.hom_ext; ext W s
      exact ULift.ext (hv W.unop s.down).symm⟩
  exact Functor.FullyFaithful.ofFullyFaithful _

/-- The restriction natural isomorphism for `uliftPointsFunctor`. -/
private noncomputable def uliftPointsPullbackIso
    (hG_mul : ∀ V (x y : tests.obj V ⟶ G),
      pG.hom.app (op V) (ULift.up (x * y)) =
        pG.hom.app (op V) (ULift.up x) + pG.hom.app (op V) (ULift.up y))
    (hC_act : ∀ V (v : tests.obj V ⟶ G) (c : tests.obj V ⟶ C),
      pC.hom.app (op V) (ULift.up (v • c)) =
        @HAdd.hAdd (B.obj.obj (op V)) (B.obj.obj (op V)) (B.obj.obj (op V)) _
          (d.hom.app (op V) (pG.hom.app (op V) (ULift.up v)))
          (pC.hom.app (op V) (ULift.up c)))
    {U U' : D} (g : U' ⟶ U) :
    QuotientStack.pullbackFunctor (G := G) (P := C) (tests.map g) ⋙
        uliftPointsFunctor tests hK d pG pC hG_mul hC_act U' ≅
      uliftPointsFunctor tests hK d pG pC hG_mul hC_act U ⋙
        QuotientObject.pullbackFunctor K A B d g := by
  let fstMap : ∀ (x : QuotientStackObj G C (tests.obj U)) (W : Over U'),
      ((Over.post tests).obj W ⟶ Over.mk (QuotientStack.pullbackObj (tests.map g) x).π) →
      ((Over.post tests).obj ((Over.map g).obj W) ⟶ Over.mk x.π) :=
    fun x W s => Over.homMk (s.left ≫ pullback.fst x.π (tests.map g)) (by
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (s.left ≫ ·) pullback.condition).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ tests.map g) (Over.w s)).trans ?_
      exact (tests.map_comp _ _).symm)
  have hsmul_fst : ∀ {T T' Z : Over S} (t : T' ⟶ T) (x : QuotientStackObj G C T) (m : Z ⟶ G)
      (s : Z ⟶ (QuotientStack.pullbackObj t x).E),
      (m • s) ≫ pullback.fst x.π t = m • (s ≫ pullback.fst x.π t) := by
    intro T T' Z t x m s
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (lift m s ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ γ[G, x.E]) (lift_whiskerLeft _ _ _)
  refine NatIso.ofComponents (fun x => asIso
    (X := uliftPointsObj tests hK d pG pC hG_mul hC_act (QuotientStack.pullbackObj (tests.map g) x))
    (Y := (QuotientObject.pullbackFunctor K A B d g).obj
      (uliftPointsObj tests hK d pG pC hG_mul hC_act x))
    { toIso := asIso
        (X := (uliftPointsObj tests hK d pG pC hG_mul hC_act
          (QuotientStack.pullbackObj (tests.map g) x)).torsor)
        (Y := ((QuotientObject.pullbackFunctor K A B d g).obj
          (uliftPointsObj tests hK d pG pC hG_mul hC_act x)).torsor)
        ⟨⟨{ app := fun W => ↾(fun s => ULift.up (fstMap x W.unop s.down))
            naturality := fun W W' f => by
              ext s
              exact ULift.ext (Over.OverMorphism.ext (Category.assoc _ _ _)) }⟩,
          fun W a s => by
            obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U') W).surjective a
            apply ULift.ext
            apply Over.OverMorphism.ext
            have hL := uliftPointsObj_smul tests hK d pG pC hG_mul hC_act
              (QuotientStack.pullbackObj (tests.map g) x) W.unop a.toAdd s.down
            have hR1 := Torsor.pullback_smul K A g
              (uliftPointsObj tests hK d pG pC hG_mul hC_act x).torsor W.unop a.toAdd
              (ULift.up (fstMap x W.unop s.down))
            have hR2 := uliftPointsObj_smul tests hK d pG pC hG_mul hC_act x
              ((Over.map g).obj W.unop) a.toAdd (fstMap x W.unop s.down)
            change ((show tests.obj W.unop.left ⟶ (QuotientStack.pullbackObj (tests.map g) x).E from
                (abelianSheafToGrpSheafObjEquiv (A.over U') W a • s).down.left) ≫
                pullback.fst x.π (tests.map g)) = _
            have hR := (congrArg (fun r : ULift.{1, 0} _ =>
              (show tests.obj W.unop.left ⟶ x.E from r.down.left)) hR1).trans hR2
            refine (congrArg (· ≫ pullback.fst x.π (tests.map g)) hL).trans ?_
            exact (hsmul_fst _ _ _ _).trans hR.symm⟩
      compatible := fun W s =>
        congrArg (fun k => pC.hom.app (op W.left) (ULift.up k)) (Category.assoc _ _ _) })
    (fun {x y} f => by
      apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.hom_ext; ext W s
      apply ULift.ext; apply Over.OverMorphism.ext
      change (s.down.left ≫ (QuotientStack.pullbackHom (tests.map g) f).u) ≫
          pullback.fst y.π (tests.map g) =
        (s.down.left ≫ pullback.fst x.π (tests.map g)) ≫ f.u
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (s.down.left ≫ ·) (pullback.lift_fst _ _ _))

/-- The universe-lifted strong transformation from the geometric quotient stack on `D` to the
abelian quotient stack on `D`. -/
private noncomputable def uliftPointsStrongTrans
    (hG_mul : ∀ V (x y : tests.obj V ⟶ G),
      pG.hom.app (op V) (ULift.up (x * y)) =
        pG.hom.app (op V) (ULift.up x) + pG.hom.app (op V) (ULift.up y))
    (hC_act : ∀ V (v : tests.obj V ⟶ G) (c : tests.obj V ⟶ C),
      pC.hom.app (op V) (ULift.up (v • c)) =
        @HAdd.hAdd (B.obj.obj (op V)) (B.obj.obj (op V)) (B.obj.obj (op V)) _
          (d.hom.app (op V) (pG.hom.app (op V) (ULift.up v)))
          (pC.hom.app (op V) (ULift.up c))) :
    (((tests.op.toPseudofunctor.comp (quotientSlice G C)).comp catObjectULift.{2, 0, 1}).comp
      catULift.{1, 0, 2}) ⟶ abelianQuotientStack K A B d where
  app a := (ULiftHom.down ⋙ ULift.downFunctor ⋙
    uliftPointsFunctor tests hK d pG pC hG_mul hC_act a.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (Functor.isoWhiskerLeft (ULiftHom.down ⋙ ULift.downFunctor)
    (uliftPointsPullbackIso tests hK d pG pC hG_mul hC_act f.as.unop))
  naturality_naturality {a b f g} θ := by
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    obtain rfl : θ = 𝟙 f := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    exact ((congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _)).trans (Category.id_comp _)).trans
      ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)).symm
  naturality_id a := by
    let P := tests.op.toPseudofunctor.comp (quotientSlice G C)
    apply Cat.Hom₂.ext
    ext x
    let x₀ : QuotientStackObj G C (tests.obj a.as.unop) := ULift.down (ULiftHom.objDown.{2, 1} x)
    apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.hom_ext; ext W s
    apply ULift.ext; apply Over.OverMorphism.ext
    have hcatId : ∀ {C' : Cat.{0, 2}} (y : ULiftHom.{1} C'),
        (catULift.{1, 0, 2}.mapId C').hom.toNatTrans.app y = 𝟙 y := by
      intro C' y
      have hinv := catULift_mapId_inv_app (C := C') y
      have hh := NatTrans.congr_app
        (congrArg Cat.Hom₂.toNatTrans (catULift.{1, 0, 2}.mapId C').hom_inv_id) y
      rw [Cat.Hom₂.comp_app, hinv] at hh
      exact (Category.comp_id _).symm.trans hh
    have hobjId : ∀ {C' : Cat.{0, 1}} (y : ULift.{2} C'),
        (catObjectULift.{2, 0, 1}.mapId C').hom.toNatTrans.app y = 𝟙 y := by
      intro C' y
      have hinv := catObjectULift_mapId_inv_app (C := C') y
      have hh := NatTrans.congr_app
        (congrArg Cat.Hom₂.toNatTrans (catObjectULift.{2, 0, 1}.mapId C').hom_inv_id) y
      rw [Cat.Hom₂.comp_app, hinv] at hh
      exact (Category.comp_id _).symm.trans hh
    have h1 : ULift.down ((((P.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2}).mapId a).hom.toNatTrans.app x) =
        (P.mapId a).hom.toNatTrans.app x₀ := by
      simp only [Pseudofunctor.comp_mapId, Iso.trans_hom, Cat.Hom₂.comp_app,
        Functor.mapIso_hom, PrelaxFunctor.mapFunctor_map, catULift_map₂_app,
        catObjectULift_map₂_app, hcatId, hobjId, ULiftHom.objDown]
      change (((P.mapId a).hom.toNatTrans.app x₀ ≫ 𝟙 _) ≫ 𝟙 _) = _
      rw [Category.comp_id, Category.comp_id]
    have hq : ∀ {f g : (⟨op (tests.obj a.as.unop)⟩ : LocallyDiscrete (Over S)ᵒᵖ) ⟶
          ⟨op (tests.obj a.as.unop)⟩} (c : f ⟶ g) (y : QuotientStackObj G C (tests.obj a.as.unop)),
        (((quotientSlice G C).map₂ c).toNatTrans.app y).u ≫ pullback.fst y.π g.as.unop =
          pullback.fst y.π f.as.unop := by
      intro f g c y
      obtain rfl : f = g := LocallyDiscrete.eq_of_hom c
      obtain rfl : c = 𝟙 f := Subsingleton.elim _ _
      rw [PrelaxFunctor.map₂_id]
      exact Category.id_comp _
    have hmapId_u :
        (show QuotientStack.pullbackObj (tests.map (𝟙 a.as.unop)) x₀ ⟶ x₀ from
          ULift.down ((((P.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2}).mapId a).hom.toNatTrans.app x)).u =
          pullback.fst x₀.π (tests.map (𝟙 a.as.unop)) := by
      rw [h1]
      exact hq (tests.op.toPseudofunctor.mapId a).hom x₀
    change tests.map (𝟙 W.unop.left) ≫ (s.down.left ≫ pullback.fst x₀.π (tests.map (𝟙 a.as.unop))) =
      s.down.left ≫
        (show QuotientStack.pullbackObj (tests.map (𝟙 a.as.unop)) x₀ ⟶ x₀ from
          ULift.down ((((P.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2}).mapId a).hom.toNatTrans.app x)).u
    rw [hmapId_u, tests.map_id, Category.id_comp]
  naturality_comp {a b c} f g := by
    let P := tests.op.toPseudofunctor.comp (quotientSlice G C)
    apply Cat.Hom₂.ext
    ext x
    let x₀ : QuotientStackObj G C (tests.obj a.as.unop) := ULift.down (ULiftHom.objDown.{2, 1} x)
    apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.hom_ext; ext W s
    apply ULift.ext; apply Over.OverMorphism.ext
    have hcatComp : ∀ {C' D' E' : Cat.{0, 2}} (F' : C' ⟶ D') (G' : D' ⟶ E') (y : ULiftHom.{1} C'),
        (catULift.{1, 0, 2}.mapComp F' G').hom.toNatTrans.app y = 𝟙 _ := by
      intro C' D' E' F' G' y
      exact catULift_mapComp_hom_app F' G' y
    have hobjComp : ∀ {C' D' E' : Cat.{0, 1}} (F' : C' ⟶ D') (G' : D' ⟶ E') (y : ULift.{2} C'),
        (catObjectULift.{2, 0, 1}.mapComp F' G').hom.toNatTrans.app y = 𝟙 _ := by
      intro C' D' E' F' G' y
      have hinv := catObjectULift_mapComp_inv_app F' G' y
      have hh := NatTrans.congr_app
        (congrArg Cat.Hom₂.toNatTrans (catObjectULift.{2, 0, 1}.mapComp F' G').hom_inv_id) y
      rw [Cat.Hom₂.comp_app, hinv, Category.comp_id] at hh
      exact hh
    have h1 : ULift.down ((((P.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2}).mapComp f g).hom.toNatTrans.app x) =
        (P.mapComp f g).hom.toNatTrans.app x₀ := by
      simp only [Pseudofunctor.comp_mapComp, Iso.trans_hom, Cat.Hom₂.comp_app,
        Functor.mapIso_hom, PrelaxFunctor.mapFunctor_map, catULift_map₂_app,
        catObjectULift_map₂_app, hcatComp, hobjComp, ULiftHom.objDown]
      change (((P.mapComp f g).hom.toNatTrans.app x₀ ≫ 𝟙 _) ≫ 𝟙 _) = _
      rw [Category.comp_id, Category.comp_id]
    have hq : ∀ {f' g' : (⟨op (tests.obj a.as.unop)⟩ : LocallyDiscrete (Over S)ᵒᵖ) ⟶
          ⟨op (tests.obj c.as.unop)⟩} (θ : f' ⟶ g') (y : QuotientStackObj G C (tests.obj a.as.unop)),
        (((quotientSlice G C).map₂ θ).toNatTrans.app y).u ≫ pullback.fst y.π g'.as.unop =
          pullback.fst y.π f'.as.unop := by
      intro f' g' θ y
      obtain rfl : f' = g' := LocallyDiscrete.eq_of_hom θ
      obtain rfl : θ = 𝟙 f' := Subsingleton.elim _ _
      rw [PrelaxFunctor.map₂_id]
      exact Category.id_comp _
    have hmapComp_u :
        ((show QuotientStack.pullbackObj (tests.map (g.as.unop ≫ f.as.unop)) x₀ ⟶
            QuotientStack.pullbackObj (tests.map g.as.unop)
              (QuotientStack.pullbackObj (tests.map f.as.unop) x₀) from
          ULift.down ((((P.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2}).mapComp f g).hom.toNatTrans.app x)).u ≫
          pullback.fst (QuotientStack.pullbackObj (tests.map f.as.unop) x₀).π
            (tests.map g.as.unop)) ≫ pullback.fst x₀.π (tests.map f.as.unop) =
          pullback.fst x₀.π (tests.map (g.as.unop ≫ f.as.unop)) := by
      rw [h1]
      have hc := hq (tests.op.toPseudofunctor.mapComp f g).hom x₀
      have hi : ((pullbackLeftPullbackSndIso x₀.π (tests.map f.as.unop) (tests.map g.as.unop)).inv ≫
          pullback.fst (pullback.snd x₀.π (tests.map f.as.unop)) (tests.map g.as.unop)) ≫
            pullback.fst x₀.π (tests.map f.as.unop) =
          pullback.fst x₀.π (tests.map g.as.unop ≫ tests.map f.as.unop) := by
        rw [Category.assoc, pullbackLeftPullbackSndIso_inv_fst]
      change (((((quotientSlice G C).map₂ (tests.op.toPseudofunctor.mapComp f g).hom).toNatTrans.app x₀).u ≫
          (pullbackLeftPullbackSndIso x₀.π (tests.map f.as.unop) (tests.map g.as.unop)).inv) ≫
            pullback.fst (pullback.snd x₀.π (tests.map f.as.unop)) (tests.map g.as.unop)) ≫
          pullback.fst x₀.π (tests.map f.as.unop) = _
      rw [Category.assoc, Category.assoc, ← Category.assoc (pullbackLeftPullbackSndIso _ _ _).inv, hi]
      exact hc
    change tests.map (𝟙 W.unop.left) ≫
        (s.down.left ≫ pullback.fst x₀.π (tests.map (g.as.unop ≫ f.as.unop))) =
      ((s.down.left ≫
        (show QuotientStack.pullbackObj (tests.map (g.as.unop ≫ f.as.unop)) x₀ ⟶
            QuotientStack.pullbackObj (tests.map g.as.unop)
              (QuotientStack.pullbackObj (tests.map f.as.unop) x₀) from
          ULift.down ((((P.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2}).mapComp f g).hom.toNatTrans.app x)).u) ≫
          pullback.fst (QuotientStack.pullbackObj (tests.map f.as.unop) x₀).π
            (tests.map g.as.unop)) ≫ pullback.fst x₀.π (tests.map f.as.unop)
    rw [tests.map_id, Category.id_comp, Category.assoc, Category.assoc,
      ← Category.assoc _ (pullback.fst _ (tests.map g.as.unop)), hmapComp_u]

private lemma uliftPointsStrongTrans_isLocallyEssSurj [Smooth G.hom]
    (hG_mul : ∀ V (x y : tests.obj V ⟶ G),
      pG.hom.app (op V) (ULift.up (x * y)) =
        pG.hom.app (op V) (ULift.up x) + pG.hom.app (op V) (ULift.up y))
    (hC_act : ∀ V (v : tests.obj V ⟶ G) (c : tests.obj V ⟶ C),
      pC.hom.app (op V) (ULift.up (v • c)) =
        @HAdd.hAdd (B.obj.obj (op V)) (B.obj.obj (op V)) (B.obj.obj (op V)) _
          (d.hom.app (op V) (pG.hom.app (op V) (ULift.up v)))
          (pC.hom.app (op V) (ULift.up c))) :
    (uliftPointsStrongTrans tests hK d pG pC hG_mul hC_act).IsLocallyEssSurj K := by
  refine ⟨fun {U} y => ?_⟩
  refine ⟨_, (GrothendieckTopology.mem_over_iff _ _).1 (y.torsor.coversTop (Over.mk (𝟙 U))),
    fun U' f hf => ?_⟩
  rw [Sieve.overEquiv_iff] at hf
  obtain ⟨⟨W, ⟨p⟩⟩, ⟨k⟩⟩ := hf
  let eW : (Over.map f).obj (Over.mk (𝟙 U')) ⟶ W :=
    Over.homMk (U := (Over.map f).obj (Over.mk (𝟙 U'))) (V := Over.mk (f ≫ (Over.mk (𝟙 U)).hom))
      (𝟙 U') (by simp) ≫ k
  let q : ((QuotientObject.pullbackFunctor K A B d f).obj y).torsor.sheaf.obj.obj
    (op (Over.mk (𝟙 U'))) := y.torsor.sheaf.obj.map eW.op p
  obtain ⟨h1, h2, h3, h4⟩ := trivialTorsor_isFppfGTorsor G C
  let x₀ : QuotientStackObj G C C :=
    { E := G ⊗ C, π := snd G C, act := TauCeti.freeModObj G C, isTorsor := h1, eps := γ[G, C],
      isEquivariant := h2 }
  let b : tests.obj U' ⟶ C :=
    (pC.inv.app (op U') (((QuotientObject.pullbackFunctor K A B d f).obj y).toB _ q)).down
  let x : QuotientStackObj G C (tests.obj U') := QuotientStack.pullbackObj b x₀
  let s : tests.obj U' ⟶ x.E :=
    pullback.lift (b ≫ lift (toUnit C ≫ η[G]) (𝟙 C)) (𝟙 (tests.obj U')) (by
      rw [Category.assoc, Category.id_comp]
      exact (congrArg (b ≫ ·) h3).trans (Category.comp_id b))
  have hsπ : s ≫ x.π = 𝟙 (tests.obj U') := pullback.lift_snd _ _ _
  have hseps : s ≫ x.eps = b := by
    refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
    rw [Category.assoc]
    exact (congrArg (b ≫ ·) h4).trans (Category.comp_id b)
  let s₀ : (uliftPointsObj tests hK d pG pC hG_mul hC_act x).torsor.sheaf.obj.obj
      (op (Over.mk (𝟙 U'))) :=
    ULift.up (Over.homMk s (hsπ.trans (tests.map_id U').symm))
  have htoB : (uliftPointsObj tests hK d pG pC hG_mul hC_act x).toB (Over.mk (𝟙 U')) s₀ =
      ((QuotientObject.pullbackFunctor K A B d f).obj y).toB (Over.mk (𝟙 U')) q := by
    change pC.hom.app (op U') (ULift.up (s ≫ x.eps)) = _
    rw [hseps]
    exact congrArg (fun m : (B.obj ⋙ forget AddCommGrpCat).obj (op U') ⟶ _ => m _)
      (NatTrans.congr_app pC.inv_hom_id (op U'))
  let hT : IsTerminal (Over.mk (𝟙 U')) := Over.mkIdTerminal
  let mkSec : ∀ (P' : Sheaf.Torsor ((abelianSheafToGrpSheaf (K.over U')).obj (A.over U')))
      (p' : P'.sheaf.obj.obj (op (Over.mk (𝟙 U')))), P'.sheaf.obj.sections := fun P' p' =>
    ⟨fun W' => P'.sheaf.obj.map (hT.from W'.unop).op p', fun {W₁ W₂} g' => by
      rw [← comp_apply, ← P'.sheaf.obj.map_comp]
      exact congrArg (fun m => P'.sheaf.obj.map m p') (Quiver.Hom.unop_inj (hT.hom_ext _ _))⟩
  let z₁ := uliftPointsObj tests hK d pG pC hG_mul hC_act x
  let z₂ := (QuotientObject.pullbackFunctor K A B d f).obj y
  let i₁ := (Sheaf.Torsor.trivialHomEquiv z₁.torsor).symm (mkSec _ s₀)
  let i₂ := (Sheaf.Torsor.trivialHomEquiv z₂.torsor).symm (mkSec _ q)
  have key : ∀ (z : sliceQuotientObjects K A B d U')
      (p' : z.torsor.sheaf.obj.obj (op (Over.mk (𝟙 U')))) (W' : Over U')
      (a : (A.over U').obj.obj (op W')),
      z.toB W' (((Sheaf.Torsor.trivialHomEquiv z.torsor).symm (mkSec _ p')).hom.hom.app (op W')
        (abelianSheafToGrpSheafObjEquiv (A.over U') (op W') (Multiplicative.ofAdd a))) =
        ((K.overPullback AddCommGrpCat U').map d).hom.app (op W') a +
          (B.over U').obj.map (hT.from W').op (z.toB _ p') :=
    fun z p' W' a => by
      rw [Sheaf.Torsor.trivialHomEquiv_symm_apply_hom_app, z.equivariant, z.toB_natural]
  refine ⟨ULiftHom.objUp.{2, 1} (ULift.up x), ⟨asIso (X := z₁) (Y := z₂)
    { toIso := (asIso i₁).symm ≪≫ asIso i₂
      compatible := fun W' r => by
        obtain ⟨g', rfl⟩ : ∃ g', i₁.hom.hom.app (op W') g' = r :=
          ⟨(inv i₁).hom.hom.app (op W') r,
            congrArg (fun t : z₁.torsor ⟶ z₁.torsor => t.hom.hom.app (op W') r)
              (IsIso.inv_hom_id i₁)⟩
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U') (op W')).surjective g'
        have hinv1 : (inv i₁).hom.hom.app (op W') (i₁.hom.hom.app (op W')
            (abelianSheafToGrpSheafObjEquiv (A.over U') (op W') a)) =
            abelianSheafToGrpSheafObjEquiv (A.over U') (op W') a :=
          congrArg (fun t : Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (K.over U')).obj
              (A.over U')) ⟶ _ =>
            t.hom.hom.app (op W') (abelianSheafToGrpSheafObjEquiv (A.over U') (op W') a))
            (IsIso.hom_inv_id i₁)
        refine (congrArg (fun t => z₂.toB W' (i₂.hom.hom.app (op W') t)) hinv1).trans ?_
        exact (key z₂ q W' a.toAdd).trans
          ((congrArg (fun b' => ((K.overPullback AddCommGrpCat U').map d).hom.app (op W') a.toAdd +
            (B.over U').obj.map (hT.from W').op b') htoB.symm).trans
              (key z₁ s₀ W' a.toAdd).symm) }⟩⟩

end PointsFunctor

/-- A groupoid-valued stack remains a stack after object- and hom-universe lifting. -/
private lemma isStack_comp_doubleULift
    (F : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0, 1}) [∀ U : D, IsGroupoid (F.obj ⟨op U⟩)]
    (hF : F.IsStack K) :
    ((F.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2}).IsStack K := by
  let F_lift := (F.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2}
  obtain ⟨hDoubleObj, hDoubleMap⟩ := coGrothendieckDoubleULift_obj_map F
  have : (coGrothendieckDoubleULift F).IsEquivalence := coGrothendieckDoubleULift_isEquivalence F
  have hq : (Stacks.CategoryTheory.Functor.IsStack (Pseudofunctor.CoGrothendieck.forget F)) K :=
    (pseudofunctor_isStack_iff_forget F K).1 hF
  let invObj : F_lift.CoGrothendieck → F.CoGrothendieck :=
    fun x => ⟨x.base, ULift.down (ULiftHom.objDown.{2, 1} x.fiber)⟩
  have hObj' : ∀ x : F_lift.CoGrothendieck, (coGrothendieckDoubleULift F).obj (invObj x) = x := by
    intro x
    refine (hDoubleObj (invObj x)).trans ?_
    cases x with
    | mk b fib =>
      change (⟨b, ULiftHom.objUp.{2, 1} (ULift.up (ULift.down (ULiftHom.objDown.{2, 1} fib)))⟩ :
        F_lift.CoGrothendieck) = ⟨b, fib⟩
      rfl
  let invF : F_lift.CoGrothendieck ⥤ F.CoGrothendieck :=
    { obj := invObj
      map := fun {x y} φ => ⟨φ.base, ULift.down φ.fiber⟩
      map_id := fun x => (coGrothendieckDoubleULift F).map_injective (by
        apply (cancel_mono (eqToHom (hObj' x))).1
        refine (hDoubleMap _).trans ?_
        rw [(coGrothendieckDoubleULift F).map_id, Category.id_comp]
        exact Category.comp_id _)
      map_comp := fun {x y z} φ ψ => (coGrothendieckDoubleULift F).map_injective (by
        apply (cancel_mono (eqToHom (hObj' z))).1
        refine (hDoubleMap _).trans ?_
        rw [(coGrothendieckDoubleULift F).map_comp, Category.assoc, hDoubleMap,
          ← Category.assoc _ (eqToHom (hObj' y)), hDoubleMap, Category.assoc]
        rfl) }
  have hInvObj : ∀ X : F.CoGrothendieck, invObj ((coGrothendieckDoubleULift F).obj X) = X := by
    intro X
    rw [hDoubleObj X]
    rfl
  let eLift : F_lift.CoGrothendieck ≌ F.CoGrothendieck :=
    CategoryTheory.Equivalence.mk invF (coGrothendieckDoubleULift F)
      (NatIso.ofComponents (fun x => eqToIso (hObj' x).symm) (fun {x y} φ => by
        have h := hDoubleMap (invF.map φ)
        change φ ≫ eqToHom (hObj' y).symm = eqToHom (hObj' x).symm ≫
          (coGrothendieckDoubleULift F).map (invF.map φ)
        rw [← cancel_mono (eqToHom (hObj' y)), Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id, Category.assoc, h, ← Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp]
        rfl))
      (NatIso.ofComponents (fun X => eqToIso (hInvObj X)) (fun {X Y} φ => by
        apply (coGrothendieckDoubleULift F).map_injective
        rw [(coGrothendieckDoubleULift F).map_comp, (coGrothendieckDoubleULift F).map_comp]
        have h1 : (coGrothendieckDoubleULift F).map
              (invF.map ((coGrothendieckDoubleULift F).map φ)) ≫
            eqToHom (hObj' ((coGrothendieckDoubleULift F).obj Y)) =
          eqToHom (hObj' ((coGrothendieckDoubleULift F).obj X)) ≫
            (coGrothendieckDoubleULift F).map φ :=
          hDoubleMap (invF.map ((coGrothendieckDoubleULift F).map φ))
        have h2 : eqToHom (hObj' ((coGrothendieckDoubleULift F).obj X)) =
            (coGrothendieckDoubleULift F).map (eqToHom (hInvObj X)) := by
          rw [eqToHom_map]
        have h3 : eqToHom (hObj' ((coGrothendieckDoubleULift F).obj Y)) =
            (coGrothendieckDoubleULift F).map (eqToHom (hInvObj Y)) := by
          rw [eqToHom_map]
        change (coGrothendieckDoubleULift F).map (invF.map ((coGrothendieckDoubleULift F).map φ)) ≫
            (coGrothendieckDoubleULift F).map (eqToHom (hInvObj Y)) =
          (coGrothendieckDoubleULift F).map (eqToHom (hInvObj X)) ≫
            (coGrothendieckDoubleULift F).map φ
        rw [← h2, ← h3]
        exact h1))
  have hgrp : ∀ U : D, IsGroupoid ((Pseudofunctor.CoGrothendieck.forget F).Fiber U) := by
    have : (Pseudofunctor.CoGrothendieck.forget F).IsFiberedInGroupoids := inferInstance
    exact ((Functor.isFiberedInGroupoids_iff _).mp inferInstance).2
  exact (transport_isStack_of_equivalence_forget_eq eLift rfl hgrp hq).2

/-- `normalQuotientCarrierMap` respects composition in `(quotientSlice G C).CoGrothendieck`. -/
private lemma normalQuotientCarrierMap_comp {G C : Over S} [GrpObj G] [ModObj G C]
    {x y z : (quotientSlice G C).CoGrothendieck} (α : x ⟶ y) (β : y ⟶ z) :
    normalQuotientCarrierMap (α ≫ β) =
      normalQuotientCarrierMap α ≫ normalQuotientCarrierMap β := by
  let fx : QuotientStackObj G C x.base := x.fiber
  let fy : QuotientStackObj G C y.base := y.fiber
  let fz : QuotientStackObj G C z.base := z.fiber
  let uα : fx.E ⟶ pullback fy.π α.base := α.fiber.u
  let uβ : fy.E ⟶ pullback fz.π β.base := β.fiber.u
  let pbβ : pullback fy.π α.base ⟶ pullback (pullback.snd fz.π β.base) α.base :=
    (QuotientStack.pullbackHom α.base (show fy ⟶ QuotientStack.pullbackObj β.base fz from β.fiber)).u
  have h1 : (pullbackLeftPullbackSndIso fz.π β.base α.base).hom ≫
      pullback.fst fz.π (α.base ≫ β.base) =
      pullback.fst (pullback.snd fz.π β.base) α.base ≫ pullback.fst fz.π β.base :=
    pullbackLeftPullbackSndIso_hom_fst fz.π β.base α.base
  have h2 : pbβ ≫ pullback.fst (pullback.snd fz.π β.base) α.base =
      pullback.fst fy.π α.base ≫ uβ :=
    pullback.lift_fst _ _ _
  change (uα ≫ pbβ ≫ (pullbackLeftPullbackSndIso fz.π β.base α.base).hom) ≫
      pullback.fst fz.π (α.base ≫ β.base) =
    (uα ≫ pullback.fst fy.π α.base) ≫ (uβ ≫ pullback.fst fz.π β.base)
  rw [Category.assoc, Category.assoc, h1, ← Category.assoc pbβ, h2, Category.assoc, Category.assoc]

/-- Comparison of the total category of the geometric quotient stack `[C/G]` over `S` with the
abelian quotient stack `[B/A]` on an equivalent site `(D, K)` for prescribed additive point
identifications. -/
@[blueprint "HodgeAtoms.Stack.geometricQuotient_points_comparison"]
theorem geometricQuotient_points_comparison
    (tests : D ⥤ Over S) [tests.IsEquivalence]
    (hK : tests.inducedTopology (GrothendieckTopology.over Scheme.fppfTopology S) = K)
    {G C : Over S} [GrpObj G] [ModObj G C] [Smooth G.hom] [IsAffineHom G.hom] (δ : G ⟶ C)
    {A B : Sheaf K AddCommGrpCat.{1}} (d : A ⟶ B)
    (pG : tests.op ⋙ yoneda.obj G ⋙ uliftFunctor.{1, 0} ≅ A.obj ⋙ forget AddCommGrpCat)
    (pC : tests.op ⋙ yoneda.obj C ⋙ uliftFunctor.{1, 0} ≅ B.obj ⋙ forget AddCommGrpCat)
    (hG_mul : ∀ V (x y : tests.obj V ⟶ G),
      pG.hom.app (op V) (ULift.up (x * y)) =
        pG.hom.app (op V) (ULift.up x) + pG.hom.app (op V) (ULift.up y))
    (hC_act : ∀ V (v : tests.obj V ⟶ G) (c : tests.obj V ⟶ C),
      pC.hom.app (op V) (ULift.up (v • c)) =
        @HAdd.hAdd (B.obj.obj (op V)) (B.obj.obj (op V)) (B.obj.obj (op V)) _
          (d.hom.app (op V) (pG.hom.app (op V) (ULift.up v)))
          (pC.hom.app (op V) (ULift.up c)))
    (hdiff : ∀ (V : D) (v : tests.obj V ⟶ G),
      d.hom.app (op V) (pG.hom.app (op V) (ULift.up v)) =
        pC.hom.app (op V) (ULift.up (v ≫ δ))) :
    ∃ (e : (quotientSlice G C).CoGrothendieck ≌
        (abelianQuotientStack K A B d).CoGrothendieck)
      (m : NormalQuotientPointModel δ d tests (𝟭 _) e.functor),
      m.groupPoints = pG ∧ m.conePoints = pC := by
  let P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0, 1} := tests.op.toPseudofunctor.comp (quotientSlice G C)
  let P_lift : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{1, 2} :=
    (P.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2}
  let trans : P_lift ⟶ abelianQuotientStack K A B d :=
    uliftPointsStrongTrans tests hK d pG pC hG_mul hC_act
  obtain ⟨hDoubleObj, hDoubleMap⟩ := coGrothendieckDoubleULift_obj_map P
  -- Step 1: P_lift is a stack for K, abelianQuotientStack is a prestack for K.
  have : (quotientSlice G C).IsStack (GrothendieckTopology.over Scheme.fppfTopology S) :=
    quotientSlice_isStack G C
  have hP_stack : P.IsStack K :=
    isStack_of_siteEquivalence tests.asEquivalence hK (quotientSlice G C)
  have : ∀ U : D, IsGroupoid (P.obj ⟨op U⟩) := fun U =>
    ⟨fun {a b} f => by
      let a' : QuotientStackObj G C (tests.obj U) := a
      let b' : QuotientStackObj G C (tests.obj U) := b
      let f' : a' ⟶ b' := f
      have : IsIso f'.u := f'.isIso
      have hsm : γ[G, a'.E] ≫ f'.u = (G ◁ f'.u) ≫ γ[G, b'.E] := f'.equivariant.smul_hom
      refine ⟨⟨{ u := inv f'.u
                 overT := by rw [IsIso.inv_comp_eq]; exact f'.overT.symm
                 isIso := inferInstance
                 equivariant := ⟨by
                   rw [IsIso.comp_inv_eq, Category.assoc, hsm]
                   change γ[G, b'.E] = (G ◁ inv f'.u) ≫ (G ◁ f'.u) ≫ γ[G, b'.E]
                   rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
                     MonoidalCategory.whiskerLeft_id, Category.id_comp]⟩
                 commutes := by rw [IsIso.inv_comp_eq]; exact f'.commutes.symm },
        QuotientStackHom.ext (IsIso.hom_inv_id f'.u),
        QuotientStackHom.ext (IsIso.inv_hom_id f'.u)⟩⟩⟩
  have : P_lift.IsStack K := isStack_comp_doubleULift P hP_stack
  have : (abelianQuotientStack K A B d).IsPrestack K :=
    (abelianQuotientStack_isStack K A B d).toIsPrestack
  -- Step 2: trans is locally essentially surjective and componentwise fully faithful.
  have htrans_ff : ∀ U : D, (trans.app (.mk (op U))).toFunctor.FullyFaithful := fun U => by
    have hff := uliftPointsFunctor_fullyFaithful tests hK d pG pC hG_mul hC_act U
    have : (trans.app (.mk (op U))).toFunctor.Faithful :=
      ⟨fun {a b} f g h => ULift.ext (hff.map_injective h)⟩
    have : (trans.app (.mk (op U))).toFunctor.Full :=
      ⟨fun {a b} f => ⟨ULift.up (hff.preimage f), hff.map_preimage f⟩⟩
    exact Functor.FullyFaithful.ofFullyFaithful _
  have : trans.IsLocallyEssSurj K :=
    uliftPointsStrongTrans_isLocallyEssSurj tests hK d pG pC hG_mul hC_act
  -- Step 3: Build totalPointsFunctor directly on P.CoGrothendieck, isomorphic to doubleULift ⋙ map trans.
  have htrans_equiv : ∀ a : LocallyDiscrete Dᵒᵖ, (trans.app a).toFunctor.IsEquivalence := fun a => by
    have := (htrans_ff a.as.unop).full
    have := (htrans_ff a.as.unop).faithful
    have := Pseudofunctor.StrongTrans.essSurj_of_isLocallyEssSurj (J := K) trans htrans_ff a.as.unop
    exact {}
  have : (coGrothendieckPrecomp tests (quotientSlice G C)).IsEquivalence :=
    coGrothendieckPrecomp_isEquivalence tests (quotientSlice G C)
  have : (coGrothendieckDoubleULift P).IsEquivalence := coGrothendieckDoubleULift_isEquivalence P
  have : (Pseudofunctor.CoGrothendieck.map trans).IsEquivalence :=
    coGrothendieckMap_isEquivalence trans htrans_equiv
  let totalObj : P.CoGrothendieck → (abelianQuotientStack K A B d).CoGrothendieck :=
    fun x => ⟨x.base, uliftPointsObj tests hK d pG pC hG_mul hC_act x.fiber⟩
  let totalMap : ∀ {x y : P.CoGrothendieck}, (x ⟶ y) → (totalObj x ⟶ totalObj y) :=
    fun {x y} φ =>
      ⟨φ.base, (uliftPointsFunctor tests hK d pG pC hG_mul hC_act x.base).map φ.fiber ≫
        (uliftPointsPullbackIso tests hK d pG pC hG_mul hC_act φ.base).hom.app y.fiber⟩
  have htotalMap_eq : ∀ {x y : P.CoGrothendieck} (φ : x ⟶ y),
      (Pseudofunctor.CoGrothendieck.map trans).map
        (⟨φ.base, ULift.up φ.fiber⟩ :
          (⟨x.base, ULift.up x.fiber⟩ : P_lift.CoGrothendieck) ⟶ ⟨y.base, ULift.up y.fiber⟩) =
        totalMap φ := fun _ => rfl
  let totalPointsFunctor : P.CoGrothendieck ⥤ (abelianQuotientStack K A B d).CoGrothendieck :=
    { obj := totalObj
      map := totalMap
      map_id := fun x => by
        have h := congrArg (Pseudofunctor.CoGrothendieck.map trans).map (hDoubleMap (𝟙 x))
        rw [(Pseudofunctor.CoGrothendieck.map trans).map_comp,
          (Pseudofunctor.CoGrothendieck.map trans).map_comp,
          (coGrothendieckDoubleULift P).map_id,
          (Pseudofunctor.CoGrothendieck.map trans).map_id, Category.id_comp, htotalMap_eq] at h
        have h' : eqToHom (congrArg (Pseudofunctor.CoGrothendieck.map trans).obj (hDoubleObj x)) ≫
            totalMap (𝟙 x) =
          eqToHom (congrArg (Pseudofunctor.CoGrothendieck.map trans).obj (hDoubleObj x)) ≫
            𝟙 (totalObj x) := by
          rw [eqToHom_map] at h
          exact h.symm.trans (Category.comp_id _).symm
        exact (cancel_epi (eqToHom (congrArg (Pseudofunctor.CoGrothendieck.map trans).obj
          (hDoubleObj x)))).1 h'
      map_comp := fun {x y z} φ ψ => by
        have h := congrArg (Pseudofunctor.CoGrothendieck.map trans).map (hDoubleMap (φ ≫ ψ))
        rw [(coGrothendieckDoubleULift P).map_comp, Category.assoc, hDoubleMap,
          ← Category.assoc _ (eqToHom (hDoubleObj y)), hDoubleMap, Category.assoc] at h
        simp only [(Pseudofunctor.CoGrothendieck.map trans).map_comp, eqToHom_map, htotalMap_eq] at h
        have h' : eqToHom (congrArg (Pseudofunctor.CoGrothendieck.map trans).obj (hDoubleObj x)) ≫
            totalMap (φ ≫ ψ) =
          eqToHom (congrArg (Pseudofunctor.CoGrothendieck.map trans).obj (hDoubleObj x)) ≫
            totalMap φ ≫ totalMap ψ := h.symm
        exact (cancel_epi (eqToHom (congrArg (Pseudofunctor.CoGrothendieck.map trans).obj
          (hDoubleObj x)))).1 h' }
  have htotalIso : coGrothendieckDoubleULift P ⋙ Pseudofunctor.CoGrothendieck.map trans ≅
      totalPointsFunctor :=
    NatIso.ofComponents
      (fun X => eqToIso (congrArg (Pseudofunctor.CoGrothendieck.map trans).obj (hDoubleObj X)))
      (fun {X Y} φ => by
        have h := congrArg (Pseudofunctor.CoGrothendieck.map trans).map (hDoubleMap φ)
        rw [(Pseudofunctor.CoGrothendieck.map trans).map_comp,
          (Pseudofunctor.CoGrothendieck.map trans).map_comp,
          eqToHom_map, eqToHom_map, htotalMap_eq] at h
        exact h)
  have : totalPointsFunctor.IsEquivalence := Functor.isEquivalence_of_iso htotalIso
  let preEquiv := (coGrothendieckPrecomp tests (quotientSlice G C)).asEquivalence
  let Φ : (quotientSlice G C).CoGrothendieck ⥤
      (abelianQuotientStack K A B d).CoGrothendieck :=
    preEquiv.inverse ⋙ totalPointsFunctor
  have : Φ.IsEquivalence := inferInstance
  -- Step 4: Build the NormalQuotientPointModel for (𝟭 _, Φ).
  let baseIso : 𝟭 _ ⋙ Pseudofunctor.CoGrothendieck.forget (quotientSlice G C) ≅
      Φ ⋙ Pseudofunctor.CoGrothendieck.forget (abelianQuotientStack K A B d) ⋙ tests :=
    Functor.isoWhiskerRight preEquiv.counitIso.symm
      (Pseudofunctor.CoGrothendieck.forget (quotientSlice G C))
  have hsmul_fst : ∀ {T T' Z : Over S} (t : T' ⟶ T) (x : QuotientStackObj G C T) (m : Z ⟶ G)
      (s : Z ⟶ (QuotientStack.pullbackObj t x).E),
      (m • s) ≫ pullback.fst x.π t = m • (s ≫ pullback.fst x.π t) := by
    intro T T' Z t x m s
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (lift m s ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ γ[G, x.E]) (lift_whiskerLeft _ _ _)
  let secIso : ∀ z : (quotientSlice G C).CoGrothendieck,
      (Over.post tests ⋙ Over.map (baseIso.inv.app z)).op ⋙
        yoneda.obj (Over.mk z.fiber.π) ⋙ uliftFunctor.{1, 0} ≅
      (Φ.obj z).fiber.torsor.sheaf.obj := fun z =>
    let p := preEquiv.inverse.obj z
    let ε := (preEquiv.counitIso.app z).hom
    let fz : QuotientStackObj G C z.base := z.fiber
    let fp : QuotientStackObj G C (tests.obj p.base) := p.fiber
    let bε : tests.obj p.base ⟶ z.base := ε.base
    let uε : fp.E ⟶ pullback fz.π bε := ε.fiber.u
    letI : IsIso uε := ε.fiber.isIso
    have hu_over : uε ≫ pullback.snd fz.π bε = fp.π := ε.fiber.overT
    NatIso.ofComponents (fun W =>
      { hom := ↾(fun e =>
          let eL : tests.obj W.unop.left ⟶ fz.E := e.down.left
          have hew : eL ≫ fz.π = tests.map W.unop.hom ≫ bε := Over.w e.down
          ULift.up (Over.homMk
            (pullback.lift eL (tests.map W.unop.hom) hew ≫ inv uε) (by
              have hinv : inv uε ≫ fp.π = pullback.snd fz.π bε := by
                rw [IsIso.inv_comp_eq]
                exact hu_over.symm
              change (pullback.lift eL (tests.map W.unop.hom) hew ≫ inv uε) ≫ fp.π =
                tests.map W.unop.hom
              rw [Category.assoc, hinv, pullback.lift_snd])))
        inv := ↾(fun s =>
          let sL : tests.obj W.unop.left ⟶ fp.E := s.down.left
          have hsw : sL ≫ fp.π = tests.map W.unop.hom := Over.w s.down
          ULift.up (Over.homMk (sL ≫ uε ≫ pullback.fst fz.π bε) (by
            change (sL ≫ uε ≫ pullback.fst fz.π bε) ≫ fz.π = tests.map W.unop.hom ≫ bε
            rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc uε,
              hu_over, ← Category.assoc, hsw])))
        hom_inv_id := by
          ext e
          apply ULift.ext; apply Over.OverMorphism.ext
          let eL : tests.obj W.unop.left ⟶ fz.E := e.down.left
          have hew : eL ≫ fz.π = tests.map W.unop.hom ≫ bε := Over.w e.down
          change (pullback.lift eL (tests.map W.unop.hom) hew ≫ inv uε) ≫
            uε ≫ pullback.fst fz.π bε = eL
          rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
        inv_hom_id := by
          ext s
          apply ULift.ext; apply Over.OverMorphism.ext
          let sL : tests.obj W.unop.left ⟶ fp.E := s.down.left
          have hsw : sL ≫ fp.π = tests.map W.unop.hom := Over.w s.down
          have hcond : (sL ≫ uε ≫ pullback.fst fz.π bε) ≫ fz.π = tests.map W.unop.hom ≫ bε := by
            rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc uε,
              hu_over, ← Category.assoc, hsw]
          change pullback.lift (sL ≫ uε ≫ pullback.fst fz.π bε)
            (tests.map W.unop.hom) hcond ≫ inv uε = sL
          have hlift : pullback.lift (sL ≫ uε ≫ pullback.fst fz.π bε)
              (tests.map W.unop.hom) hcond = sL ≫ uε := by
            apply pullback.hom_ext
            · rw [pullback.lift_fst, Category.assoc]
            · rw [pullback.lift_snd, Category.assoc, hu_over, hsw]
          rw [hlift, Category.assoc, IsIso.hom_inv_id, Category.comp_id] })
      (fun {W W'} f => by
        ext e
        apply ULift.ext; apply Over.OverMorphism.ext
        let eL : tests.obj W.unop.left ⟶ fz.E := e.down.left
        have hew : eL ≫ fz.π = tests.map W.unop.hom ≫ bε := Over.w e.down
        have hew' : (tests.map f.unop.left ≫ eL) ≫ fz.π = tests.map W'.unop.hom ≫ bε := by
          rw [Category.assoc, hew, ← Category.assoc, ← tests.map_comp, Over.w f.unop]
        change pullback.lift (tests.map f.unop.left ≫ eL) (tests.map W'.unop.hom) hew' ≫ inv uε =
          tests.map f.unop.left ≫ (pullback.lift eL (tests.map W.unop.hom) hew ≫ inv uε)
        rw [← Category.assoc]
        congr 1
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
        · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, ← tests.map_comp, Over.w f.unop])
  have hpG_hom_inv : ∀ V (v : tests.obj V ⟶ G),
      uliftGrpInv tests pG V (pG.hom.app (op V) (ULift.up v)) = v := fun V v =>
    congrArg ULift.down (congrArg
      (fun f : (tests.op ⋙ yoneda.obj G ⋙ uliftFunctor.{1, 0}).obj (op V) ⟶ _ => f (ULift.up v))
      (NatTrans.congr_app pG.hom_inv_id (op V)))
  refine ⟨Φ.asEquivalence,
    { base := baseIso
      groupPoints := pG
      conePoints := pC
      differential := hdiff
      sections := secIso
      overCone := fun z W e => by
        let p := preEquiv.inverse.obj z
        let ε := (preEquiv.counitIso.app z).hom
        let fz : QuotientStackObj G C z.base := z.fiber
        let fp : QuotientStackObj G C (tests.obj p.base) := p.fiber
        let bε : tests.obj p.base ⟶ z.base := ε.base
        let uε : fp.E ⟶ pullback fz.π bε := ε.fiber.u
        have : IsIso uε := ε.fiber.isIso
        let eL : tests.obj W.left ⟶ fz.E := e.left
        have hew : eL ≫ fz.π = tests.map W.hom ≫ bε := Over.w e
        change pC.hom.app (op W.left) (ULift.up
          ((pullback.lift eL (tests.map W.hom) hew ≫ inv uε) ≫ fp.eps)) =
          pC.hom.app (op W.left) (ULift.up (eL ≫ fz.eps))
        congr 2
        have heps : inv uε ≫ fp.eps = pullback.fst fz.π bε ≫ fz.eps := by
          rw [IsIso.inv_comp_eq]
          exact ε.fiber.commutes.symm
        rw [Category.assoc, heps, pullback.lift_fst_assoc]
      equivariant := fun z W v e => by
        let p := preEquiv.inverse.obj z
        let ε := (preEquiv.counitIso.app z).hom
        let fz : QuotientStackObj G C z.base := z.fiber
        let fp : QuotientStackObj G C (tests.obj p.base) := p.fiber
        let bε : tests.obj p.base ⟶ z.base := ε.base
        let uε : fp.E ⟶ (QuotientStack.pullbackObj bε fz).E := ε.fiber.u
        have : IsIso uε := ε.fiber.isIso
        let eL : tests.obj W.left ⟶ fz.E := e.left
        let ve : (Over.post tests ⋙ Over.map (baseIso.inv.app z)).obj W ⟶ Over.mk z.fiber.π :=
          Over.homMk (v • eL) (by
            change (v • eL) ≫ fz.π = tests.map W.hom ≫ bε
            rw [Hom.smul_def, Category.assoc, fz.isTorsor.actOver, lift_snd_assoc]
            exact Over.w e)
        refine ⟨ve, by change v • eL = lift v eL ≫ γ[G, fz.E]; rw [Hom.smul_def], ?_⟩
        let s := (secIso z).hom.app (op W) (ULift.up e)
        let rhs := @SMul.smul _ _ ((Φ.obj z).fiber.torsor.mulAction (op W)).toSMul
          (abelianSheafToGrpSheafObjEquiv (A.over (Φ.obj z).base) (op W)
            (Multiplicative.ofAdd (pG.hom.app (op W.left) (ULift.up v)))) s
        have he : eL = (show tests.obj W.left ⟶ fp.E from s.down.left) ≫ uε ≫
            pullback.fst fz.π bε := by
          have h := congrArg (fun k : ULift.{1, 0} _ ⟶ _ => k (ULift.up e))
            (NatTrans.congr_app (secIso z).hom_inv_id (op W))
          exact (congrArg (fun r => r.down.left) h).symm
        have hve : ULift.up ve = (secIso z).inv.app (op W) rhs := by
          apply ULift.ext; apply Over.OverMorphism.ext
          change v • eL = (show tests.obj W.left ⟶ fp.E from rhs.down.left) ≫
            uε ≫ pullback.fst fz.π bε
          have hrhs : (show tests.obj W.left ⟶ fp.E from rhs.down.left) =
              v • (show tests.obj W.left ⟶ fp.E from s.down.left) :=
            (uliftPointsObj_smul tests hK d pG pC hG_mul hC_act fp W
              (pG.hom.app (op W.left) (ULift.up v)) s.down).trans
              (congrArg (· • (show tests.obj W.left ⟶ fp.E from s.down.left))
                (hpG_hom_inv W.left v))
          have hmod : (v • (show tests.obj W.left ⟶ fp.E from s.down.left)) ≫ uε =
              v • ((show tests.obj W.left ⟶ fp.E from s.down.left) ≫ uε) := by
            have := ε.fiber.equivariant
            exact IsModHom.map_smul (M := G) (f := uε) v _
          rw [hrhs, ← Category.assoc, hmod, hsmul_fst bε fz v _, Category.assoc, he]
        rw [hve]
        exact congrArg (fun k : ULift.{1, 0} _ ⟶ _ => k rhs)
          (NatTrans.congr_app (secIso z).inv_hom_id (op W))
      naturality := fun {z w} f W e => by
        let fp := preEquiv.inverse.map f
        let εz := (preEquiv.counitIso.app z).hom
        let εw := (preEquiv.counitIso.app w).hom
        let s := (secIso z).hom.app (op W) (ULift.up e)
        let W' := (Over.map (Φ.map f).base).obj W
        let s' := (Φ.map f).fiber.toIso.hom.hom.hom.app (op W) s
        let e' := ((secIso w).inv.app (op W') s').down
        refine ⟨e', ?_, ?_⟩
        · have he : e.left = s.down.left ≫ normalQuotientCarrierMap εz := by
            have h := congrArg (fun k : ULift.{1, 0} _ ⟶ _ => k (ULift.up e))
              (NatTrans.congr_app (secIso z).hom_inv_id (op W))
            exact (congrArg (fun r => r.down.left) h).symm
          have hs' : s'.down.left =
              s.down.left ≫ normalQuotientCarrierMap (preEquiv.functor.map fp) := by
            change (s.down.left ≫ fp.fiber.u) ≫
              pullback.fst (preEquiv.inverse.obj w).fiber.π (tests.map fp.base) =
              s.down.left ≫ (fp.fiber.u ≫
                pullback.fst (preEquiv.inverse.obj w).fiber.π (tests.map fp.base))
            exact Category.assoc _ _ _
          have hnat : preEquiv.functor.map fp ≫ εw = εz ≫ f :=
            preEquiv.counitIso.hom.naturality f
          change s'.down.left ≫ normalQuotientCarrierMap εw =
            e.left ≫ normalQuotientCarrierMap f
          have hcomp : normalQuotientCarrierMap (preEquiv.functor.map fp) ≫
              normalQuotientCarrierMap εw =
            normalQuotientCarrierMap εz ≫ normalQuotientCarrierMap f :=
            (normalQuotientCarrierMap_comp _ _).symm.trans
              ((congrArg normalQuotientCarrierMap hnat).trans
                (normalQuotientCarrierMap_comp _ _))
          refine (congrArg (· ≫ normalQuotientCarrierMap εw) hs').trans ?_
          refine (Category.assoc _ _ _).trans ?_
          refine (congrArg (s.down.left ≫ ·) hcomp).trans ?_
          exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ normalQuotientCarrierMap f) he.symm)
        · exact congrArg (fun k : ULift.{1, 0} _ ⟶ _ => k s')
            (NatTrans.congr_app (secIso w).inv_hom_id (op W')) }, rfl, rfl⟩

end GeneralPointsComparison

end HodgeAtoms.Stack
