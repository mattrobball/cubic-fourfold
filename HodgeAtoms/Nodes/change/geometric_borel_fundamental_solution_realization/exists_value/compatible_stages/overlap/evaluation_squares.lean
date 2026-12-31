module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.transfer
public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.cartesian
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.naturality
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

universe u

private lemma pt_schemeStack_morphism_eq' {X : StackInGroupoids.{u}} {U : Scheme.{u}}
    (s : StackInGroupoids.Hom X (schemeStack U))
    {a : LocallyDiscrete Scheme.{u}ᵒᵖ} {x x' : X.toSchPseudofunctor.obj a} (u : x ⟶ x') :
    pt (yoneda.obj U) ((s.app a).toFunctor.obj x) =
      pt (yoneda.obj U) ((s.app a).toFunctor.obj x') :=
  Pseudofunctor.ofPresheaf.eq_of_hom ((s.app a).toFunctor.map u)

private lemma iso_whisker_pt' {X Y : StackInGroupoids.{u}} {U : Scheme.{u}}
    (f g : StackInGroupoids.Hom X Y)
    (i : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) f g)
    (h : StackInGroupoids.Hom Y (schemeStack U))
    (a : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.toSchPseudofunctor.obj a) :
    pt (yoneda.obj U) ((h.app a).toFunctor.obj ((f.app a).toFunctor.obj x)) =
      pt (yoneda.obj U) ((h.app a).toFunctor.obj ((g.app a).toFunctor.obj x)) :=
  Pseudofunctor.ofPresheaf.eq_of_hom
    ((h.app a).toFunctor.map ((i.hom.as.app a).toNatTrans.app x))

private lemma yoneda_obj_map_apply' {U : Scheme.{u}} {a b : Scheme.{u}ᵒᵖ} (f : a ⟶ b)
    (h : (yoneda.obj U).obj a) :
    (yoneda.obj U).map f h = f.unop ≫ h := rfl

private lemma product_left_eq' {B : Scheme.{u}} {n : ℕ} (Y : Fin n → Over B)
    {V : Scheme.{u}} (f g : V ⟶ (∏ᶜ Y).left)
    (hb : f ≫ (∏ᶜ Y).hom = g ≫ (∏ᶜ Y).hom)
    (h : ∀ k : Fin n, f ≫ (Pi.π Y k).left = g ≫ (Pi.π Y k).left) : f = g := by
  let b := f ≫ (∏ᶜ Y).hom
  let F : Over.mk b ⟶ (∏ᶜ Y) := Over.homMk f rfl
  let G : Over.mk b ⟶ (∏ᶜ Y) := Over.homMk g (by
    change g ≫ (∏ᶜ Y).hom = f ≫ (∏ᶜ Y).hom
    exact hb.symm)
  have hFG : F = G := Pi.hom_ext F G (fun k => by
    ext
    exact h k)
  exact congrArg (fun m : Over.mk b ⟶ (∏ᶜ Y) => m.left) hFG



attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- On the common comparison space of the stable-map stack the evaluations of two stages agree on
the common scheme over the two fibre powers, and both evaluation squares are cartesian. -/
theorem exists_common_evaluation
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : GTor(r) ⟶ T) {v d : ℤ} (a c : EdidinGrahamStablePair (K := ℂ) r v d)
    (O : StablePairOverlap a c)
    (Ya : Over a.pair.quotient.left) (Yc : Over c.pair.quotient.left)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (yra : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)) (Rep ((Over.map a.pair.quotient.hom).obj Ya)))
    (yrc : StackOver.Hom (c.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)) (Rep ((Over.map c.pair.quotient.hom).obj Yc)))
    (hya : ∀ V, ((yra.left.app V).toFunctor).IsEquivalence)
    (hyc : ∀ V, ((yrc.left.app V).toFunctor).IsEquivalence)
    (hba : yra.left.vcomp (schemeStackMap Ya.hom) = (StackOver.twoFibreProductSnd (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action) a.classifying).left)
    (hbc : yrc.left.vcomp (schemeStackMap Yc.hom) = (StackOver.twoFibreProductSnd (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action) c.classifying).left)
    (ψ : pullback Ya.hom O.fst.left ≅ pullback Yc.hom O.snd.left)
    (hψ : IsOverlapBundleTransfer X T ρ a c O Ya Yc yra yrc ψ) :
    let Pa := (Over.map a.pair.quotient.hom).obj (∏ᶜ fun _ : Fin n => Ya)
    let Pc := (Over.map c.pair.quotient.hom).obj (∏ᶜ fun _ : Fin n => Yc)
    let N := stableMapEquivariantChowStack X T hT n β ρ
    let m := stackActionQuotientForget GTor(r) N.stack N.action
    ∀ (R : Over S) (p : R ⟶ Pa) (p' : R ⟶ Pc) (πW : R ⟶ O.W)
      (_ : IsPullback p πW (Over.homMk (∏ᶜ fun _ : Fin n => Ya).hom rfl : Pa ⟶ a.pair.quotient) O.fst)
      (_ : IsPullback p' πW (Over.homMk (∏ᶜ fun _ : Fin n => Yc).hom rfl : Pc ⟶ c.pair.quotient) O.snd)
      (_ : ∀ (k : Fin n) (h : R.left ⟶ pullback Ya.hom O.fst.left),
        h ≫ pullback.fst _ _ = p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left →
        h ≫ pullback.snd _ _ = πW.left →
        h ≫ ψ.hom ≫ pullback.fst _ _ = p'.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left)
      (eva : StackOver.Hom (a.mixed m) (Rep Pa)) (evc : StackOver.Hom (c.mixed m) (Rep Pc))
      (_ : eva.left.vcomp (schemeStackMap (∏ᶜ fun _ : Fin n => Ya).hom) =
        (StackOver.twoFibreProductSnd m a.classifying).left)
      (_ : evc.left.vcomp (schemeStackMap (∏ᶜ fun _ : Fin n => Yc).hom) =
        (StackOver.twoFibreProductSnd m c.classifying).left)
      (_ : ∀ k : Fin n, eva.left.vcomp (schemeStackMap (Pi.π (fun _ : Fin n => Ya) k).left) =
        (stackActionMixedQuotientMapAlong GTor(r) N.stack N.action a.classifying
          (schemeActionEquivariantChowStack T X.over ρ).stack (schemeActionEquivariantChowStack T X.over ρ).action (stableMapChowEvaluation X T hT n β ρ k)).left.vcomp yra.left)
      (_ : ∀ k : Fin n, evc.left.vcomp (schemeStackMap (Pi.π (fun _ : Fin n => Yc) k).left) =
        (stackActionMixedQuotientMapAlong GTor(r) N.stack N.action c.classifying
          (schemeActionEquivariantChowStack T X.over ρ).stack (schemeActionEquivariantChowStack T X.over ρ).action (stableMapChowEvaluation X T hT n β ρ k)).left.vcomp yrc.left),
      ∃ w : StackOver.Hom (a.common c m) (Rep R),
        IsTwoCartesian (a.commonFst c m).left w.left eva.left (schemeStackMap p.left) ∧
        IsTwoCartesian (a.commonSnd c m).left w.left evc.left (schemeStackMap p'.left) := by
  intro Pa Pc N m R p p' πW sq sq' hk eva evc hea hec hka hkc
  let qa : Pa ⟶ a.pair.quotient := Over.homMk (∏ᶜ fun _ : Fin n => Ya).hom rfl
  let qc : Pc ⟶ c.pair.quotient := Over.homMk (∏ᶜ fun _ : Fin n => Yc).hom rfl
  have hsq : IsPullback p.left πW.left qa.left O.fst.left := by
    simpa [qa] using sq.map (Over.forget S)
  have hsq' : IsPullback p'.left πW.left qc.left O.snd.left := by
    simpa [qc] using sq'.map (Over.forget S)
  let G := (a.commonToOverlap c m).left.vcomp O.chart.left
  let sA := (StackOver.twoFibreProductSnd m a.classifying).left
  let sC := (StackOver.twoFibreProductSnd m c.classifying).left
  have hcartA : IsTwoCartesian (a.commonFst c m).left G sA (schemeStackMap O.fst.left) := by
    simpa [G, sA] using commonFst_commonToOverlap_isTwoCartesian (K := ℂ) a c O m
  have hcartC : IsTwoCartesian (a.commonSnd c m).left G sC (schemeStackMap O.snd.left) := by
    simpa [G, sC] using commonSnd_commonToOverlap_isTwoCartesian (K := ℂ) a c O m
  obtain ⟨cellA⟩ := hcartA.twoCell
  have hcellA : (a.commonFst c m).left.vcomp sA =
      G.vcomp (schemeStackMap O.fst.left) :=
    HodgeAtoms.hom_schemeStack_eq_of_iso cellA
  have hG_snd : G.vcomp (schemeStackMap O.snd.left) =
      (a.commonSnd c m).left.vcomp sC := by
    rw [show G = (a.commonToOverlap c m).left.vcomp O.chart.left from rfl]
    rw [strongTrans_vcomp_assoc (f := (a.commonToOverlap c m).left)
      (g := O.chart.left) (h := schemeStackMap O.snd.left)]
    rw [O.chart_snd]
    rw [EdidinGrahamStablePair.commonToOverlap_left]
    exact HodgeAtoms.hom_schemeStack_eq_of_iso
      (HodgeAtoms.Stack.twoFibreProductLift_sndIso
        (f := a.classifying.left) (g := c.classifying.left)
        (A := (a.commonFst c m).left.vcomp
          (StackOver.twoFibreProductSnd m a.classifying).left)
        (B := (a.commonSnd c m).left.vcomp
          (StackOver.twoFibreProductSnd m c.classifying).left)
        (θ := overlapBaseCell m.left a.classifying.left c.classifying.left))
  have hea' : eva.left.vcomp (schemeStackMap qa.left) = sA := by
    simpa [qa] using hea
  have hec' : evc.left.vcomp (schemeStackMap qc.left) = sC := by
    simpa [qc] using hec
  let paPt : ∀ (V : Scheme.{0})
      (x : (a.common c m).X.toSchPseudofunctor.obj (.mk (op V))), V ⟶ Pa.left :=
    fun V x => pt (yoneda.obj Pa.left) ((eva.left.app (.mk (op V))).toFunctor.obj
      (((a.commonFst c m).left.app (.mk (op V))).toFunctor.obj x))
  let wPt : ∀ (V : Scheme.{0})
      (x : (a.common c m).X.toSchPseudofunctor.obj (.mk (op V))), V ⟶ O.W.left :=
    fun V x => pt (yoneda.obj O.W.left) ((G.app (.mk (op V))).toFunctor.obj x)
  have hpoint : ∀ (V : Scheme.{0})
      (x : (a.common c m).X.toSchPseudofunctor.obj (.mk (op V))),
      paPt V x ≫ qa.left = wPt V x ≫ O.fst.left := by
    intro V x
    have h := congrArg (fun (s : (a.common c m).X.toSchPseudofunctor ⟶
        (schemeStack a.pair.quotient.left).toSchPseudofunctor) =>
        pt (yoneda.obj a.pair.quotient.left)
          ((s.app (.mk (op V))).toFunctor.obj x)) hcellA
    have hL : paPt V x ≫ qa.left =
        pt (yoneda.obj a.pair.quotient.left)
          ((((a.commonFst c m).left.vcomp sA).app (.mk (op V))).toFunctor.obj x) := by
      rw [← @HodgeAtoms.pt_schemeStackMap_apply Pa.left a.pair.quotient.left qa.left V
        ((eva.left.app (.mk (op V))).toFunctor.obj
          (((a.commonFst c m).left.app (.mk (op V))).toFunctor.obj x))]
      conv_rhs => rw [← hea']
      rfl
    have hR : wPt V x ≫ O.fst.left =
        pt (yoneda.obj a.pair.quotient.left)
          (((G.vcomp (schemeStackMap O.fst.left)).app (.mk (op V))).toFunctor.obj x) := by
      rw [← @HodgeAtoms.pt_schemeStackMap_apply O.W.left a.pair.quotient.left O.fst.left V
        ((G.app (.mk (op V))).toFunctor.obj x)]
      rfl
    exact hL.trans (h.trans hR.symm)
  let g : ∀ (t : LocallyDiscrete Scheme.{0}ᵒᵖ),
      (a.common c m).X.toSchPseudofunctor.obj t → (yoneda.obj R.left).obj t.as :=
    fun t x => hsq.lift (paPt t.as.unop x) (wPt t.as.unop x) (hpoint t.as.unop x)
  have hmap : ∀ (t : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x x' : (a.common c m).X.toSchPseudofunctor.obj t), (x ⟶ x') → g t x = g t x' := by
    intro t x x' u
    apply hsq.hom_ext
    · simp only [g, hsq.lift_fst]
      exact pt_schemeStack_morphism_eq' ((a.commonFst c m).left.vcomp eva.left) u
    · simp only [g, hsq.lift_snd]
      exact pt_schemeStack_morphism_eq' G u
  have hnat : ∀ {t₁ t₂ : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : t₁ ⟶ t₂)
      (x : (a.common c m).X.toSchPseudofunctor.obj t₁),
      g t₂ (((a.common c m).X.toSchPseudofunctor.map f).toFunctor.obj x) =
        (yoneda.obj R.left).map f.as (g t₁ x) := by
    intro t₁ t₂ f x
    apply hsq.hom_ext
    · simp only [g, hsq.lift_fst]
      have hpa : paPt t₂.as.unop
            (((a.common c m).X.toSchPseudofunctor.map f).toFunctor.obj x) =
          f.as.unop ≫ paPt t₁.as.unop x :=
        HodgeAtoms.Stack.schemeStackHom_pt_map ((a.commonFst c m).left.vcomp eva.left) f x
      rw [yoneda_obj_map_apply', Category.assoc, hsq.lift_fst]
      exact hpa
    · simp only [g, hsq.lift_snd]
      have hw : wPt t₂.as.unop
            (((a.common c m).X.toSchPseudofunctor.map f).toFunctor.obj x) =
          f.as.unop ≫ wPt t₁.as.unop x :=
        HodgeAtoms.Stack.schemeStackHom_pt_map G f x
      dsimp only [wPt]
      rw [yoneda_obj_map_apply', Category.assoc, hsq.lift_snd]
      exact hw
  let wLeft : StackInGroupoids.Hom (a.common c m).X (schemeStack R.left) :=
    HodgeAtoms.Stack.strongTransToOfPresheaf g hmap hnat
  have hwPt : ∀ (V : Scheme.{0})
      (x : (a.common c m).X.toSchPseudofunctor.obj (.mk (op V))),
      pt (yoneda.obj R.left) ((wLeft.app (.mk (op V))).toFunctor.obj x) = g (.mk (op V)) x := by
    intro V x
    exact HodgeAtoms.Stack.strongTransToOfPresheaf_obj g hmap hnat (.mk (op V)) x
  have hwπ : wLeft.vcomp (schemeStackMap πW.left) = G := by
    refine HodgeAtoms.Stack.strongTrans_eq_of_pt (P := yoneda.obj O.W.left) ?_
    intro V x
    calc
      pt (yoneda.obj O.W.left)
          (((wLeft.vcomp (schemeStackMap πW.left)).app (.mk (op V))).toFunctor.obj x)
          = pt (yoneda.obj O.W.left)
              (((schemeStackMap πW.left).app (.mk (op V))).toFunctor.obj
                ((wLeft.app (.mk (op V))).toFunctor.obj x)) := rfl
      _ = pt (yoneda.obj R.left) ((wLeft.app (.mk (op V))).toFunctor.obj x) ≫ πW.left :=
            @HodgeAtoms.pt_schemeStackMap_apply R.left O.W.left πW.left V _
      _ = g (.mk (op V)) x ≫ πW.left := by rw [hwPt]
      _ = wPt V x := by simp only [g, hsq.lift_snd]
      _ = pt (yoneda.obj O.W.left) ((G.app (.mk (op V))).toFunctor.obj x) := rfl
  have hwp : wLeft.vcomp (schemeStackMap p.left) =
      (a.commonFst c m).left.vcomp eva.left := by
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
            ((((a.commonFst c m).left.vcomp eva.left).app (.mk (op V))).toFunctor.obj x) := rfl
  have hwstr : ∀ (V : Scheme.{0})
      (x : (a.common c m).X.toSchPseudofunctor.obj (.mk (op V))),
      (Rep R).str ((wLeft.app (.mk (op V))).toFunctor.obj x) = (a.common c m).str x := by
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
          (((a.commonFst c m).left.app (.mk (op V))).toFunctor.obj x)) := by
      unfold StackOver.str
      rw [hPaBase]
      symm
      exact @HodgeAtoms.pt_schemeStackMap_apply Pa.left _ Pa.hom V _
    rw [hrepPa]
    rw [eva.str_app V (((a.commonFst c m).left.app (.mk (op V))).toFunctor.obj x)]
    rw [(a.commonFst c m).str_app V x]
  let w : StackOver.Hom (a.common c m) (Rep R) := StackOver.Hom.mk' wLeft hwstr
  have hw_left : w.left = wLeft := rfl
  refine ⟨w, ?_, ?_⟩
  · have hwπ' : w.left ≫ schemeStackMap πW.left = G := by
      rw [hw_left]
      exact hwπ
    have hwp' : w.left ≫ schemeStackMap p.left =
        (a.commonFst c m).left ≫ eva.left := by
      rw [hw_left]
      exact hwp
    have hcell := HodgeAtoms.Stack.schemePullbackIsTwoCartesian hsq
    have hsqAt : ∃ sqAt : TwoCartesianSquareAt eva.left (schemeStackMap p.left)
        (a.commonFst c m).left w.left, True := by
      obtain ⟨sqAt, _⟩ := HodgeAtoms.exists_squareAt_of_outer
        (A := (a.common c m).X) (B := schemeStack R.left)
        (X := (a.mixed m).X) (Y := schemeStack Pa.left) (D := schemeStack O.W.left)
        (a.commonFst c m).left w.left eva.left (schemeStackMap p.left)
        (schemeStackMap πW.left) (schemeStackMap qa.left) (schemeStackMap O.fst.left)
        hcell G hwπ' sA hea'
        (by simpa [sA] using hcartA)
        (eqToIso hwp'.symm)
      exact ⟨sqAt, trivial⟩
    obtain ⟨sqAt, _⟩ := hsqAt
    exact ⟨sqAt.square, sqAt.apex_eq, sqAt.fst_heq, sqAt.snd_heq⟩
  · have hψC := (HodgeAtoms.Stack.isOverlapBundleTransfer_iff).mp hψ
    obtain ⟨_, hψ_transfer⟩ := hψC
    have hcmpC : (a.commonSnd c m).left.vcomp evc.left =
        w.left.vcomp (schemeStackMap p'.left) := by
      refine HodgeAtoms.Stack.strongTrans_eq_of_pt (P := yoneda.obj Pc.left) ?_
      intro V x
      let yc : (c.mixed m).X.toSchPseudofunctor.obj (.mk (op V)) :=
        ((a.commonSnd c m).left.app (.mk (op V))).toFunctor.obj x
      let pc : V ⟶ Pc.left := pt (yoneda.obj Pc.left)
        ((evc.left.app (.mk (op V))).toFunctor.obj yc)
      let rp : V ⟶ R.left := g (.mk (op V)) x
      have hRhs : pt (yoneda.obj Pc.left)
          (((w.left.vcomp (schemeStackMap p'.left)).app (.mk (op V))).toFunctor.obj x) =
          rp ≫ p'.left := by
        calc
          pt (yoneda.obj Pc.left)
              (((w.left.vcomp (schemeStackMap p'.left)).app (.mk (op V))).toFunctor.obj x)
              = pt (yoneda.obj Pc.left)
                  (((schemeStackMap p'.left).app (.mk (op V))).toFunctor.obj
                    ((w.left.app (.mk (op V))).toFunctor.obj x)) := rfl
          _ = pt (yoneda.obj R.left) ((w.left.app (.mk (op V))).toFunctor.obj x) ≫ p'.left :=
                @HodgeAtoms.pt_schemeStackMap_apply R.left Pc.left p'.left V _
          _ = g (.mk (op V)) x ≫ p'.left := by
                rw [hw_left]
                rw [hwPt]
          _ = rp ≫ p'.left := rfl
      change pc = pt (yoneda.obj Pc.left)
          (((w.left.vcomp (schemeStackMap p'.left)).app (.mk (op V))).toFunctor.obj x)
      rw [hRhs]
      have hLbase : pc ≫ qc.left = pt (yoneda.obj c.pair.quotient.left)
          ((sC.app (.mk (op V))).toFunctor.obj yc) := by
        calc
          pc ≫ qc.left = pt (yoneda.obj c.pair.quotient.left)
              (((schemeStackMap qc.left).app (.mk (op V))).toFunctor.obj
                ((evc.left.app (.mk (op V))).toFunctor.obj yc)) := by
            rw [← @HodgeAtoms.pt_schemeStackMap_apply Pc.left c.pair.quotient.left qc.left V
              ((evc.left.app (.mk (op V))).toFunctor.obj yc)]
          _ = pt (yoneda.obj c.pair.quotient.left)
                ((sC.app (.mk (op V))).toFunctor.obj yc) := by
            congr 1
            rw [← hec']
            rfl
      have hRbase : (rp ≫ p'.left) ≫ qc.left =
          pt (yoneda.obj c.pair.quotient.left)
            (((G.vcomp (schemeStackMap O.snd.left)).app (.mk (op V))).toFunctor.obj x) := by
        calc
          (rp ≫ p'.left) ≫ qc.left = rp ≫ (p'.left ≫ qc.left) := by rw [Category.assoc]
          _ = rp ≫ (πW.left ≫ O.snd.left) := by rw [hsq'.w]
          _ = (rp ≫ πW.left) ≫ O.snd.left := by rw [← Category.assoc]
          _ = wPt V x ≫ O.snd.left := by
                have hr : rp ≫ πW.left = wPt V x := by
                  change hsq.lift (paPt V x) (wPt V x) (hpoint V x) ≫ πW.left = _
                  rw [hsq.lift_snd]
                rw [hr]
          _ = pt (yoneda.obj c.pair.quotient.left)
                (((schemeStackMap O.snd.left).app (.mk (op V))).toFunctor.obj
                  ((G.app (.mk (op V))).toFunctor.obj x)) :=
                (@HodgeAtoms.pt_schemeStackMap_apply O.W.left c.pair.quotient.left O.snd.left V
                  ((G.app (.mk (op V))).toFunctor.obj x)).symm
          _ = pt (yoneda.obj c.pair.quotient.left)
                (((G.vcomp (schemeStackMap O.snd.left)).app (.mk (op V))).toFunctor.obj x) := rfl
      have hbase : pc ≫ qc.left = (rp ≫ p'.left) ≫ qc.left := by
        rw [hLbase, hRbase, hG_snd]
        rfl
      have hproj : ∀ k : Fin n,
          pc ≫ (Pi.π (fun _ : Fin n => Yc) k).left =
            (rp ≫ p'.left) ≫ (Pi.π (fun _ : Fin n => Yc) k).left := by
        intro k
        let Z := schemeActionEquivariantChowStack T X.over ρ
        let z := stackActionQuotientForget GTor(r) Z.stack Z.action
        let mixA := stackActionMixedQuotientMapAlong GTor(r) N.stack N.action a.classifying
          Z.stack Z.action (stableMapChowEvaluation X T hT n β ρ k)
        let mixC := stackActionMixedQuotientMapAlong GTor(r) N.stack N.action c.classifying
          Z.stack Z.action (stableMapChowEvaluation X T hT n β ρ k)
        obtain ⟨Fk, isoFst, isoSnd, isoOv⟩ := HodgeAtoms.Stack.exists_common_map_along
          (K := ℂ) a c N.stack Z.stack N.action Z.action
          (stableMapChowEvaluation X T hT n β ρ k)
        obtain ⟨iFst⟩ := isoFst
        obtain ⟨iSnd⟩ := isoSnd
        obtain ⟨iOv⟩ := isoOv
        let y_z : (a.common c z).X.toSchPseudofunctor.obj (.mk (op V)) :=
          (Fk.left.app (.mk (op V))).toFunctor.obj x
        let hkmap : R.left ⟶ pullback Ya.hom O.fst.left :=
          pullback.lift (p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left) πW.left (by
            rw [Category.assoc]
            rw [Over.w (Pi.π (fun _ : Fin n => Ya) k)]
            have hqa_left : qa.left = (∏ᶜ fun _ : Fin n => Ya).hom := rfl
            rw [← hqa_left]
            exact hsq.w)
        have hk_eq : hkmap ≫ ψ.hom ≫ pullback.fst Yc.hom O.snd.left =
            p'.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left :=
          hk k hkmap (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
        have hL1 : (rp ≫ hkmap) ≫ pullback.fst Ya.hom O.fst.left =
            paPt V x ≫ (Pi.π (fun _ : Fin n => Ya) k).left := by
          calc
            (rp ≫ hkmap) ≫ pullback.fst Ya.hom O.fst.left =
                rp ≫ (hkmap ≫ pullback.fst Ya.hom O.fst.left) := by rw [Category.assoc]
            _ = rp ≫ (p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left) := by
                  rw [pullback.lift_fst]
            _ = (rp ≫ p.left) ≫ (Pi.π (fun _ : Fin n => Ya) k).left := by
                  rw [← Category.assoc]
            _ = paPt V x ≫ (Pi.π (fun _ : Fin n => Ya) k).left := by
                  have hrp : rp ≫ p.left = paPt V x := by
                    change hsq.lift (paPt V x) (wPt V x) (hpoint V x) ≫ p.left = _
                    rw [hsq.lift_fst]
                  rw [hrp]
        have hisoFst := iso_whisker_pt'
          (Fk.left.vcomp (a.commonFst c z).left)
          ((a.commonFst c m).left.vcomp mixA.left)
          iFst yra.left (.mk (op V)) x
        have hka_pt := congrArg (fun (s : (a.mixed m).X.toSchPseudofunctor ⟶
            (schemeStack Ya.left).toSchPseudofunctor) =>
            pt (yoneda.obj Ya.left) ((s.app (.mk (op V))).toFunctor.obj
              (((a.commonFst c m).left.app (.mk (op V))).toFunctor.obj x))) (hka k)
        have hA1 := @HodgeAtoms.pt_schemeStackMap_apply Pa.left Ya.left
          (Pi.π (fun _ : Fin n => Ya) k).left V
          ((eva.left.app (.mk (op V))).toFunctor.obj
            (((a.commonFst c m).left.app (.mk (op V))).toFunctor.obj x))
        have hright1 : pt (yoneda.obj Ya.left)
            ((yra.left.app (.mk (op V))).toFunctor.obj
              ((mixA.left.app (.mk (op V))).toFunctor.obj
                (((a.commonFst c m).left.app (.mk (op V))).toFunctor.obj x))) =
            paPt V x ≫ (Pi.π (fun _ : Fin n => Ya) k).left :=
          hka_pt.symm.trans hA1
        have h1 : pt (yoneda.obj Ya.left)
            ((((a.commonFst c z).left.vcomp yra.left).app (.mk (op V))).toFunctor.obj y_z) =
            paPt V x ≫ (Pi.π (fun _ : Fin n => Ya) k).left :=
          hisoFst.trans hright1
        have hcond1 : (rp ≫ hkmap) ≫ pullback.fst Ya.hom O.fst.left =
            ((((a.commonFst c z).left.vcomp yra.left).app (.mk (op V))).toFunctor.obj y_z).down.as := by
          change (rp ≫ hkmap) ≫ pullback.fst Ya.hom O.fst.left =
            pt (yoneda.obj Ya.left)
              ((((a.commonFst c z).left.vcomp yra.left).app (.mk (op V))).toFunctor.obj y_z)
          rw [hL1]
          exact h1.symm
        have h2 : pt (yoneda.obj O.W.left)
            ((((a.commonToOverlap c z).left.vcomp O.chart.left).app (.mk (op V))).toFunctor.obj y_z) =
            wPt V x := by
          have hisoOv := iso_whisker_pt'
            (Fk.left.vcomp (a.commonToOverlap c z).left)
            (a.commonToOverlap c m).left
            iOv O.chart.left (.mk (op V)) x
          exact hisoOv.trans rfl
        have hL2 : (rp ≫ hkmap) ≫ pullback.snd Ya.hom O.fst.left = wPt V x := by
          calc
            (rp ≫ hkmap) ≫ pullback.snd Ya.hom O.fst.left =
                rp ≫ (hkmap ≫ pullback.snd Ya.hom O.fst.left) := by rw [Category.assoc]
            _ = rp ≫ πW.left := by rw [pullback.lift_snd]
            _ = wPt V x := by
                  change hsq.lift (paPt V x) (wPt V x) (hpoint V x) ≫ πW.left = _
                  rw [hsq.lift_snd]
        have hcond2 : (rp ≫ hkmap) ≫ pullback.snd Ya.hom O.fst.left =
            ((((a.commonToOverlap c z).left.vcomp O.chart.left).app (.mk (op V))).toFunctor.obj y_z).down.as := by
          change (rp ≫ hkmap) ≫ pullback.snd Ya.hom O.fst.left =
            pt (yoneda.obj O.W.left)
              ((((a.commonToOverlap c z).left.vcomp O.chart.left).app (.mk (op V))).toFunctor.obj y_z)
          rw [hL2]
          exact h2.symm
        have hψconc := hψ_transfer V y_z (rp ≫ hkmap) hcond1 hcond2
        have hisoSnd := iso_whisker_pt'
          (Fk.left.vcomp (a.commonSnd c z).left)
          ((a.commonSnd c m).left.vcomp mixC.left)
          iSnd yrc.left (.mk (op V)) x
        have hkc_pt := congrArg (fun (s : (c.mixed m).X.toSchPseudofunctor ⟶
            (schemeStack Yc.left).toSchPseudofunctor) =>
            pt (yoneda.obj Yc.left) ((s.app (.mk (op V))).toFunctor.obj yc)) (hkc k)
        have hA2 := @HodgeAtoms.pt_schemeStackMap_apply Pc.left Yc.left
          (Pi.π (fun _ : Fin n => Yc) k).left V
          ((evc.left.app (.mk (op V))).toFunctor.obj yc)
        have hright2 : pt (yoneda.obj Yc.left)
            ((yrc.left.app (.mk (op V))).toFunctor.obj
              ((mixC.left.app (.mk (op V))).toFunctor.obj yc)) =
            pc ≫ (Pi.π (fun _ : Fin n => Yc) k).left :=
          hkc_pt.symm.trans hA2
        have hconc_eq : ((((a.commonSnd c z).left.vcomp yrc.left).app (.mk (op V))).toFunctor.obj y_z).down.as =
            pc ≫ (Pi.π (fun _ : Fin n => Yc) k).left := by
          change pt (yoneda.obj Yc.left)
            ((((a.commonSnd c z).left.vcomp yrc.left).app (.mk (op V))).toFunctor.obj y_z) =
            pc ≫ (Pi.π (fun _ : Fin n => Yc) k).left
          exact hisoSnd.trans hright2
        have hr_proj : (rp ≫ p'.left) ≫ (Pi.π (fun _ : Fin n => Yc) k).left =
            (rp ≫ hkmap) ≫ ψ.hom ≫ pullback.fst Yc.hom O.snd.left := by
          calc
            (rp ≫ p'.left) ≫ (Pi.π (fun _ : Fin n => Yc) k).left =
                rp ≫ (p'.left ≫ (Pi.π (fun _ : Fin n => Yc) k).left) := by rw [Category.assoc]
            _ = rp ≫ (hkmap ≫ ψ.hom ≫ pullback.fst Yc.hom O.snd.left) := by rw [← hk_eq]
            _ = (rp ≫ hkmap) ≫ ψ.hom ≫ pullback.fst Yc.hom O.snd.left := by
                  simp only [Category.assoc]
        rw [hr_proj, hψconc, hconc_eq]
      exact product_left_eq' (fun _ : Fin n => Yc) pc (rp ≫ p'.left) hbase hproj
    have hwπ'' : w.left ≫ schemeStackMap πW.left = G := by
      rw [hw_left]
      exact hwπ
    have hcellC := HodgeAtoms.Stack.schemePullbackIsTwoCartesian hsq'
    obtain ⟨sqC, _⟩ := HodgeAtoms.exists_squareAt_of_outer
      (A := (a.common c m).X) (B := schemeStack R.left)
      (X := (c.mixed m).X) (Y := schemeStack Pc.left) (D := schemeStack O.W.left)
      (a.commonSnd c m).left w.left evc.left (schemeStackMap p'.left)
      (schemeStackMap πW.left) (schemeStackMap qc.left) (schemeStackMap O.snd.left)
      hcellC G hwπ'' sC hec'
      (by simpa [sC] using hcartC)
      (eqToIso hcmpC)
    exact ⟨sqC.square, sqC.apex_eq, sqC.fst_heq, sqC.snd_heq⟩


end HodgeAtoms.Stack
