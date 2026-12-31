module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.Concepts.two_cartesian_square_cancellation
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.def.chow.eg_pair_pullbacks_bijective.common_open_bundle.scheme_fibre

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- Lift an evaluation to a pullback scheme over the base of a second mixed
space. Both projections are prescribed and the lifted evaluation square is Cartesian. -/
theorem mixedEvaluationLift {A X : StackOver S} {Pa B W R : Over S}
    (p : R ⟶ Pa) (πW : R ⟶ W) (qa : Pa ⟶ B) (d : W ⟶ B)
    (hsq : IsPullback p.left πW.left qa.left d.left)
    (k : StackOver.Hom A X) (eva : StackOver.Hom X (Rep Pa))
    (G : StackInGroupoids.Hom A.X (schemeStack W.left))
    (sA : StackInGroupoids.Hom X.X (schemeStack B.left))
    (hea' : eva.left.vcomp (schemeStackMap qa.left) = sA)
    (hcartA : IsTwoCartesian k.left G sA (schemeStackMap d.left)) :
    ∃ w : StackOver.Hom A (Rep R),
      w.left.vcomp (schemeStackMap πW.left) = G ∧
      w.left.vcomp (schemeStackMap p.left) = k.left.vcomp eva.left ∧
      IsTwoCartesian k.left w.left eva.left (schemeStackMap p.left) := by
  obtain ⟨cellA⟩ := hcartA.twoCell
  have hcellA : k.left.vcomp sA = G.vcomp (schemeStackMap d.left) :=
    HodgeAtoms.hom_schemeStack_eq_of_iso cellA
  have yoneda_obj_map_apply' {U : Scheme.{0}} {a b : Scheme.{0}ᵒᵖ} (f : a ⟶ b)
      (h : (yoneda.obj U).obj a) : (yoneda.obj U).map f h = f.unop ≫ h := rfl
  have pt_schemeStack_morphism_eq' {U : Scheme.{0}}
      (s : StackInGroupoids.Hom A.X (schemeStack U))
      {a : LocallyDiscrete Scheme.{0}ᵒᵖ} {x x' : A.X.toSchPseudofunctor.obj a} (u : x ⟶ x') :
      pt (yoneda.obj U) ((s.app a).toFunctor.obj x) =
        pt (yoneda.obj U) ((s.app a).toFunctor.obj x') :=
    Pseudofunctor.ofPresheaf.eq_of_hom ((s.app a).toFunctor.map u)
  let paPt : ∀ (V : Scheme.{0})
      (x : A.X.toSchPseudofunctor.obj (.mk (op V))), V ⟶ Pa.left :=
    fun V x => pt (yoneda.obj Pa.left) ((eva.left.app (.mk (op V))).toFunctor.obj
      ((k.left.app (.mk (op V))).toFunctor.obj x))
  let wPt : ∀ (V : Scheme.{0})
      (x : A.X.toSchPseudofunctor.obj (.mk (op V))), V ⟶ W.left :=
    fun V x => pt (yoneda.obj W.left) ((G.app (.mk (op V))).toFunctor.obj x)
  have hpoint : ∀ (V : Scheme.{0})
      (x : A.X.toSchPseudofunctor.obj (.mk (op V))),
      paPt V x ≫ qa.left = wPt V x ≫ d.left := by
    intro V x
    have h := congrArg (fun (s : A.X.toSchPseudofunctor ⟶
        (schemeStack B.left).toSchPseudofunctor) =>
        pt (yoneda.obj B.left)
          ((s.app (.mk (op V))).toFunctor.obj x)) hcellA
    have hL : paPt V x ≫ qa.left =
        pt (yoneda.obj B.left)
          (((k.left.vcomp sA).app (.mk (op V))).toFunctor.obj x) := by
      rw [← @HodgeAtoms.pt_schemeStackMap_apply Pa.left B.left qa.left V
        ((eva.left.app (.mk (op V))).toFunctor.obj
          ((k.left.app (.mk (op V))).toFunctor.obj x))]
      conv_rhs => rw [← hea']
      rfl
    have hR : wPt V x ≫ d.left =
        pt (yoneda.obj B.left)
          (((G.vcomp (schemeStackMap d.left)).app (.mk (op V))).toFunctor.obj x) := by
      rw [← @HodgeAtoms.pt_schemeStackMap_apply W.left B.left d.left V
        ((G.app (.mk (op V))).toFunctor.obj x)]
      rfl
    exact hL.trans (h.trans hR.symm)
  let g : ∀ (t : LocallyDiscrete Scheme.{0}ᵒᵖ),
      A.X.toSchPseudofunctor.obj t → (yoneda.obj R.left).obj t.as :=
    fun t x => hsq.lift (paPt t.as.unop x) (wPt t.as.unop x) (hpoint t.as.unop x)
  have hmap : ∀ (t : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x x' : A.X.toSchPseudofunctor.obj t), (x ⟶ x') → g t x = g t x' := by
    intro t x x' u
    apply hsq.hom_ext
    · simp only [g, hsq.lift_fst]
      exact pt_schemeStack_morphism_eq' (k.left.vcomp eva.left) u
    · simp only [g, hsq.lift_snd]
      exact pt_schemeStack_morphism_eq' G u
  have hnat : ∀ {t₁ t₂ : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : t₁ ⟶ t₂)
      (x : A.X.toSchPseudofunctor.obj t₁),
      g t₂ ((A.X.toSchPseudofunctor.map f).toFunctor.obj x) =
        (yoneda.obj R.left).map f.as (g t₁ x) := by
    intro t₁ t₂ f x
    apply hsq.hom_ext
    · simp only [g, hsq.lift_fst]
      have hpa : paPt t₂.as.unop
            ((A.X.toSchPseudofunctor.map f).toFunctor.obj x) =
          f.as.unop ≫ paPt t₁.as.unop x :=
        HodgeAtoms.Stack.schemeStackHom_pt_map (k.left.vcomp eva.left) f x
      rw [yoneda_obj_map_apply', Category.assoc, hsq.lift_fst]
      exact hpa
    · simp only [g, hsq.lift_snd]
      have hw : wPt t₂.as.unop
            ((A.X.toSchPseudofunctor.map f).toFunctor.obj x) =
          f.as.unop ≫ wPt t₁.as.unop x :=
        HodgeAtoms.Stack.schemeStackHom_pt_map G f x
      dsimp only [wPt]
      rw [yoneda_obj_map_apply', Category.assoc, hsq.lift_snd]
      exact hw
  let wLeft : StackInGroupoids.Hom A.X (schemeStack R.left) :=
    HodgeAtoms.Stack.strongTransToOfPresheaf g hmap hnat
  have hwPt : ∀ (V : Scheme.{0})
      (x : A.X.toSchPseudofunctor.obj (.mk (op V))),
      pt (yoneda.obj R.left) ((wLeft.app (.mk (op V))).toFunctor.obj x) = g (.mk (op V)) x := by
    intro V x
    exact HodgeAtoms.Stack.strongTransToOfPresheaf_obj g hmap hnat (.mk (op V)) x
  have hwπ : wLeft.vcomp (schemeStackMap πW.left) = G := by
    refine HodgeAtoms.Stack.strongTrans_eq_of_pt (P := yoneda.obj W.left) ?_
    intro V x
    calc
      pt (yoneda.obj W.left)
          (((wLeft.vcomp (schemeStackMap πW.left)).app (.mk (op V))).toFunctor.obj x)
          = pt (yoneda.obj W.left)
              (((schemeStackMap πW.left).app (.mk (op V))).toFunctor.obj
                ((wLeft.app (.mk (op V))).toFunctor.obj x)) := rfl
      _ = pt (yoneda.obj R.left) ((wLeft.app (.mk (op V))).toFunctor.obj x) ≫ πW.left :=
            @HodgeAtoms.pt_schemeStackMap_apply R.left W.left πW.left V _
      _ = g (.mk (op V)) x ≫ πW.left := by rw [hwPt]
      _ = wPt V x := by simp only [g, hsq.lift_snd]
      _ = pt (yoneda.obj W.left) ((G.app (.mk (op V))).toFunctor.obj x) := rfl
  have hwp : wLeft.vcomp (schemeStackMap p.left) =
      k.left.vcomp eva.left := by
    refine HodgeAtoms.Stack.strongTrans_eq_of_pt (P := yoneda.obj Pa.left) ?_
    intro V x
    calc
      pt (yoneda.obj Pa.left)
          (((wLeft.vcomp (schemeStackMap p.left)).app (.mk (op V))).toFunctor.obj x)
          = pt (yoneda.obj Pa.left)
              (((schemeStackMap p.left).app (.mk (op V))).toFunctor.obj
                ((wLeft.app (.mk (op V))).toFunctor.obj x)) := rfl
      _ = pt (yoneda.obj R.left) ((wLeft.app (.mk (op V))).toFunctor.obj x) ≫ p.left :=
            @HodgeAtoms.pt_schemeStackMap_apply R.left Pa.left p.left V _
      _ = g (.mk (op V)) x ≫ p.left := by rw [hwPt]
      _ = paPt V x := by simp only [g, hsq.lift_fst]
      _ = pt (yoneda.obj Pa.left)
            (((k.left.vcomp eva.left).app (.mk (op V))).toFunctor.obj x) := rfl
  have hwstr : ∀ (V : Scheme.{0})
      (x : A.X.toSchPseudofunctor.obj (.mk (op V))),
      (Rep R).str ((wLeft.app (.mk (op V))).toFunctor.obj x) = A.str x := by
    intro V x
    have hRtoBase : (Rep R).toBase = schemeStackMap R.hom := by
      change HodgeAtoms.Stack.ofPresheafHom (yoneda.map R.hom) = HodgeAtoms.schemeStackMap R.hom
      rw [schemeStackMap_def]
    have hrepR : (Rep R).str ((wLeft.app (.mk (op V))).toFunctor.obj x) =
        pt (yoneda.obj R.left) ((wLeft.app (.mk (op V))).toFunctor.obj x) ≫ R.hom := by
      unfold StackOver.str
      rw [hRtoBase]
      exact @HodgeAtoms.pt_schemeStackMap_apply R.left _ R.hom V ((wLeft.app (.mk (op V))).toFunctor.obj x)
    rw [hrepR, hwPt]
    have hRw : g (.mk (op V)) x ≫ R.hom = paPt V x ≫ Pa.hom := by
      rw [← Over.w p, ← Category.assoc]
      dsimp only [g]
      rw [hsq.lift_fst]
    rw [hRw]
    have hPaBase : (Rep Pa).toBase = schemeStackMap Pa.hom := by
      change HodgeAtoms.Stack.ofPresheafHom (yoneda.map Pa.hom) = HodgeAtoms.schemeStackMap Pa.hom
      rw [schemeStackMap_def]
    have hrepPa : paPt V x ≫ Pa.hom =
        (Rep Pa).str ((eva.left.app (.mk (op V))).toFunctor.obj
          ((k.left.app (.mk (op V))).toFunctor.obj x)) := by
      unfold StackOver.str
      rw [hPaBase]
      symm
      exact @HodgeAtoms.pt_schemeStackMap_apply Pa.left _ Pa.hom V _
    rw [hrepPa]
    rw [eva.str_app V ((k.left.app (.mk (op V))).toFunctor.obj x)]
    rw [k.str_app V x]
  let w : StackOver.Hom A (Rep R) := StackOver.Hom.mk' wLeft hwstr
  have hw_left : w.left = wLeft := rfl
  refine ⟨w, hwπ, hwp, ?_⟩
  · have hwπ' : w.left ≫ schemeStackMap πW.left = G := by
      rw [hw_left]
      exact hwπ
    have hwp' : w.left ≫ schemeStackMap p.left =
        k.left ≫ eva.left := by
      rw [hw_left]
      exact hwp
    have hcell := HodgeAtoms.Stack.schemePullbackIsTwoCartesian hsq
    have hsqAt : ∃ sqAt : TwoCartesianSquareAt eva.left (schemeStackMap p.left)
        k.left w.left, True := by
      obtain ⟨sqAt, _⟩ := HodgeAtoms.exists_squareAt_of_outer
        (A := A.X) (B := schemeStack R.left)
        (X := X.X) (Y := schemeStack Pa.left) (D := schemeStack W.left)
        k.left w.left eva.left (schemeStackMap p.left)
        (schemeStackMap πW.left) (schemeStackMap qa.left) (schemeStackMap d.left)
        hcell G hwπ' sA hea'
        hcartA
        (eqToIso hwp'.symm)
      exact ⟨sqAt, trivial⟩
    obtain ⟨sqAt, _⟩ := hsqAt
    exact ⟨sqAt.square, sqAt.apex_eq, sqAt.fst_heq, sqAt.snd_heq⟩

end HodgeAtoms.Stack
