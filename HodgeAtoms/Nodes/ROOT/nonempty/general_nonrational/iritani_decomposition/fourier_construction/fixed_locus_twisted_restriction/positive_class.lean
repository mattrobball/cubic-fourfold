module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_positive_witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_arm_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_holds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_block_of_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_cycles_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_end
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_fix
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_cap_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_middle
import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage.obj.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

open Finset
open scoped Classical

open AlgebraicTopology.Singular Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ

local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
open IsLocalRing

open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
open HodgeAtoms.BigJAssembly
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)

attribute [local instance] degreeStableMapProperty_isClosed
attribute [local irreducible] instCategoryDerivedCategory inducedEtaleRingedToposMorphism
local notation "MX(" Y "," k "," degA ")" =>
    (⟨(degreeStableMapProperty Y k degA).fullsubcategory,
        HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y k degA,
        HilbertGraph.homologicalDegreeComponent_isStack.{0} Y k degA⟩ : FppfSliceStack S)
local notation "H₂(" Y ")" => IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
local notation "Cell(" f "," g ")" => @Iso _ Pseudofunctor.StrongTrans.homCategory f g
local notation "assocₛ" => Bicategory.associator (B := SchPseudofunctor.{0})
local notation "wlₛ" => Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
local notation "wrₛ" => Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})

/-- On every selected ordered matching with `q + 1` arms, the split ordering cover of the chosen fixed
component carries the virtual class comparison for the fixed obstruction theory. -/
theorem BigJAssembly.positiveClass (q : ℕ) :
    PositiveWitness q (@Split.ClassInput) := by
  constructor
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  refine fun F i _ hfix {Wt} hw V hv {ν} _ _ φ deg hdeg => ?_
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro H heq N M
  let : Module (Polynomial ℂ) M := Module.compHom M
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom

  intro b δ bd hb hbd Γ D hinv E emb j res p hp c hcp m₀ d₀ hstable Centre coord
    s e σ d w k I C fin selected fixed hC good hd u free last hl slots ord stable Param pack m₁ J hT
  let := (torusReparametrizations_isFiltered hT).1
  intro ρ Z R K good ft inc nil H' goodInv X f hit num U idx Y₁ map endpt proper fac src dual leg P
    inv Tuple ev g₀ glue ok I₁ lift C₀ centre arm endpoint D₀ r refineBy frames hχ hm
  refine fun t a ee model => ?_
  have data := model.2.2.2
  refine data.elim fun cover data => ?_
  refine data.elim fun changeT data => ?_
  refine data.elim fun coeff data => ?_
  refine data.elim fun ζ data => ?_
  have hcT := data.2.1
  have hcR := data.2.2.1
  have data := data.2.2.2
  have common := data.1
  have hcover := data.2.1
  have hnz := data.2.2.1
  have hcoeff := data.2.2.2.1
  refine data.2.2.2.2.elim fun parts data => ?_
  refine data.elim fun L data => ?_
  refine data.elim fun gA data => ?_
  refine data.elim fun ar data => ?_
  refine data.elim fun ins data => ?_
  have arms := data.2
  have ready := bigJFixed_positive_data Y F i hw V hv cover ζ hnz hcover
  refine ready.elim fun z₀ ready => ready.elim fun hz ready => ready.elim fun AX ready =>
    ready.elim fun AF ready => ?_
  refine ready.2.2.elim fun cell ready' => ready'.elim fun hZ ready' =>
    ready'.elim fun actY ready' => ready'.elim fun αY ready' => ready'.elim fun aY ready' =>
    ready'.elim fun bY ready' => ?_
  let count := fun j => (Finset.univ.filter fun a => σ a = u j).card
  refine (Classical.axiomOfChoice fun j => (arms j).2).elim fun pc ha => ?_
  refine (Classical.axiomOfChoice ha).elim fun armDim armLaw => ?_
  let CY := AX.cotangentObject (schemeStack_isDeligneMumford Y.scheme)
    (schemeStack_isDeligneMumford S).isAlgebraicStack
  have families := fun (l : Fin (q+1)) => Stack.bigJFixed_series_arm_data Stack.bigJFixed_series_holds Y hT (count l) (t.2 l).1.val.2 z₀ hz
    cover (changeT l) (ρ (pack l) (t.2 l).1).val (hcT l) (hcR l) AX (K := CY)
    ready.1 (Iso.refl CY) hZ actY αY aY bY ready'.1 ready'.2.1
    (R (pack l) (t.2 l).1).toOriginalOver (arm t l) (parts l) (armLaw l).2.2.2.2.2.2.2
  refine (Classical.axiomOfChoice families).elim fun moving recovered => ?_
  refine fun ti tags ψ htotal glue' a₀ hg₀ part split => ?_
  refine positiveClassOfNormalization r u σ k F V t.1.val.2 ζ (fun l => (arm t l).stack)
    (fun l => (arm t l).isDM) coeff parts L gA ar ins (endpoint t) _ inv a ee data.1 model.1 split ?_
  intro Yf s' nmark embed B cenSlice mark C' Xt centre' branch proj r' v P' x y M' Yp B₀ l
    hX cyc hC' D' hD' k' G' r₁ r₀ cone cycles hk hG hdeg xy smooth hP hYp hB₀ j' hj reg c' β t' ec' eβ e₁ e₂
    Z' π' link equiv linkproj lC lA U' inc' w' hw' _open
  refine ready'.2.2.elim fun nodeOp hn => hn.2.elim fun edge he => ?_
  have hnodeOp := hn.1
  have hedge := he.1
  refine he.2.elim fun cotRet h => h.elim fun tanRet ht => ?_
  have hcot := ht.1
  have htanI := ht.2.1
  have htanR := ht.2.2.1
  have hL := ht.2.2.2.1
  have hRR := ht.2.2.2.2.1
  have htR := ht.2.2.2.2.2
  have fix := bigJFixed_lifted_fix hfix
  let modA := fun l => CategoryTheory.Mod.scalarRestriction (ρ (pack l) (t.2 l).1).val.hom.hom Y.over
  let hJ := fun j => (arm t j).isDM
  let jj := schemeStackMap i.left
  have blocks := fun (j : Fin (q+1)) =>
    Stack.bigJFixed_arm_block_of_data Y hT (count j) (t.2 j).1.val.2 z₀ cover (changeT j) (ρ (pack j) (t.2 j).1).val
      AX (K := CY) (Iso.refl CY) hZ actY αY (restricted := modA j)
      (R (pack j) (t.2 j).1).toOriginalOver (arm t j) (parts j) (moving j) (recovered j) ready.1
      F.over AF jj cell cotRet.i hL nodeOp hnodeOp tanRet hRR htR
  refine (Classical.axiomOfChoice blocks).elim fun curveB rest => ?_
  refine (Classical.axiomOfChoice rest).elim fun muB rest => ?_
  refine (Classical.axiomOfChoice rest).elim fun maps rest => ?_
  refine (Classical.axiomOfChoice rest).elim fun relB rest => ?_
  refine (Classical.axiomOfChoice rest).elim fun s₁B rest => ?_
  refine (Classical.axiomOfChoice rest).elim fun s₀B rest => ?_
  refine (Classical.axiomOfChoice rest).elim fun coneB rest => ?_
  refine (Classical.axiomOfChoice rest).elim fun degB rest => ?_
  have valB := fun j => (rest j).1
  have blockB := fun j => (rest j).2
  let bases := fun j => (⟨(curveB j).B,(curveB j).theory.b⟩ : StackOver S)
  let smoothB := fun j => (curveB j).theory.hB_dim
  refine (ArmCycles.product B _ cyc cycles hJ smoothB maps relB coneB degB valB hX).elim fun th hth => ?_
  refine ⟨bases,_,smoothB,maps,relB,s₁B,s₀B,th,?_⟩
  intro Dp dp hDp kp Gp La Rc hsum hproduct dim
  let actionY := (schemeTargetAction T' Y.over).choose
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (refineBy ti).val.hom.hom Y.over
  have mark_eq (W : SmoothProjectiveComplexVariety) (n : ℕ) (δ : H₂(W)) (b : Fin n) :
      (sliceStackMapToScheme (X := MX(W,n,δ)) (V := W.over)
        (stableMapSliceMarkedEvaluation W n δ b)).val.left = value(W,n,δ,b) := by
    apply strongTrans_eq_of_pt (P := yoneda.obj W.scheme)
    intro W₀ z
    obtain ⟨b₁,x₁,rfl⟩ := exists_inclFibre_obj_eq (F := MX(W,n,δ).val) z
    have hm₁ := (sliceStackMapToScheme (X := MX(W,n,δ)) (V := W.over)
      (stableMapSliceMarkedEvaluation W n δ b)).property (Over.mk b₁) x₁
    have h := evaluationProductMorphism_onFamily W n δ W₀ b₁ x₁
    have hh := schemePowerLift_proj W.over n
      (fun i => degreeEvaluationOver W n δ (Over.mk b₁) i x₁) b
    have hv := stableMapSliceMarkedEvaluation_obj W n δ b (Over.mk b₁) x₁
    symm
    refine (congrArg (fun v => v ≫ WidePullback.π (fun _ : Fin n => W.over.hom) b) h).trans ?_
    refine (congrArg Over.Hom.left hh).trans ?_
    exact (congrArg Over.Hom.left hv.symm).trans
      (congrArg (fun v : ULift.{1} (Discrete (W₀ ⟶ W.scheme)) => v.down.as) (eq_of_heq hm₁).symm)
  have paste {Q Z P M X A : StackOver S}
      (w : StackOver.Hom Q Z) (p : StackOver.Hom Z P)
      (h : StackOver.Hom Z M) (incQ : StackOver.Hom Q X) (e : StackOver.Hom X M)
      (r : StackOver.Hom M A) (v : StackInGroupoids.Hom P.X A.X)
      (hw : Nonempty Cell(w.left.vcomp h.left,incQ.left.vcomp e.left))
      (hr : Nonempty Cell(h.left.vcomp r.left,p.left.vcomp v)) :
      Nonempty Cell((w.left.vcomp p.left).vcomp v,incQ.left.vcomp (e.left.vcomp r.left)) := by
    exact ⟨assocₛ _ _ _ ≪≫ wlₛ w.left hr.some.symm ≪≫ (assocₛ _ _ _).symm ≪≫
      wrₛ hw.some r.left ≪≫ assocₛ _ _ _⟩
  let cn := cmp ee (D₀ t).2.1
  let qa := fun j => cmp ee ((D₀ t).2.2 j)
  let wa := fun j => cmp inc' (qa j)
  have cellC := paste w' π' link inc' ee (D₀ t).2.1 y.left hw' lC
  have cellA := fun j => paste w' π' link inc' ee ((D₀ t).2.2 j) (x.left.vcomp (proj j).left) hw' (lA j)
  have cellC' := bigJFixed_series_cell (F := a.X) (H := C₀ t) inc' cn cn.left ⟨Iso.refl _⟩
  let degA := fun j => (t.2 j).1.val.2
  let iA := fun j =>
    letI : ModObj (T').X Y.over := modA j
    let U := stableMapEquivariantChowStack Y T' hT (count j + 1) (degA j) (𝟙 T')
    coherentActionUnderlyingMap T' (arm t j).stack
      (trivialCoherentAction (yonedaGrp.obj T') (arm t j).stack.val) MX(Y,count j+1,degA j)
      U.action (arm t j).equivariant
  have mark_arm (W : SmoothProjectiveComplexVariety) [ModObj (T').X W.over]
      (n : ℕ) (β₁ : H₂(W)) (l : Fin n) :
      (stableMapMarkedEvaluationOver W T' hT n β₁ (𝟙 T') l).left = value(W,n,β₁,l) := by
    apply strongTrans_eq_of_pt (P := yoneda.obj W.scheme)
    intro W₀ z
    obtain ⟨s₁,q₁,rfl⟩ := exists_inclFibre_obj_eq (F := MX(W,n,β₁).val) z
    have h := evaluationProductMorphism_onFamily W n β₁ W₀ s₁ q₁
    have hh := schemePowerLift_proj W.over n (fun i => degreeEvaluationOver W n β₁ (Over.mk s₁) i q₁) l
    have hv := stableMapMarkedEvaluationOver_obj W T' hT n β₁ (𝟙 T') l (Over.mk s₁) q₁
    symm
    refine (congrArg (fun v => v ≫ WidePullback.π (fun _ : Fin n => W.over.hom) l) h).trans ?_
    refine (congrArg Over.Hom.left hh).trans ?_
    exact congrArg (fun v : ULift.{1} (Discrete (W₀ ⟶ W.scheme)) => v.down.as) (eq_of_heq hv).symm
  have evalGeneral (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
      {X D A : StackOver S}
      (g : StackOver.Hom X A) (r : StackOver.Hom X D) (f : StackOver.Hom D A)
      (e : StackOver.Hom A (schemeOverStack Y.over)) (m : StackInGroupoids.Hom A.X (schemeStack Y.scheme))
      (p : StackOver.Hom X Rep(F.over))
      (c : Cell(g.left,r.left.vcomp f.left)) (he : e.left = m)
      (hfac : ∀ V z, pt(StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map i),V).obj (pt(p,V).obj z) =
        pt(cmp r (cmp f e),V).obj z) :
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := X.X.toSchPseudofunctor) (G := (schemeStack Y.scheme).toSchPseudofunctor))
        (g.left.vcomp (m.vcomp (schemeStackMap (Over.Hom.left (𝟙 Y.over)))))
        (p.left.vcomp (schemeStackMap i.left))) := by
    subst m
    have h := wrₛ c e.left
    refine ⟨eqToIso ?_⟩
    have h₁ := hom_schemeStack_eq_of_iso (X := X.X) («S» := Y.scheme) h
    apply strongTrans_eq_of_pt (P := yoneda.obj Y.scheme)
    intro W z
    have h₂ := hfac ⟨op W⟩ z
    rw [StackOver.ofAlgSpaceMap_left] at h₂
    have h₃ := congrArg (fun v : StackInGroupoids.Hom X.X (schemeStack Y.scheme) =>
      ((v.app ⟨op W⟩).toFunctor.obj z).down.as) h₁
    refine (Category.comp_id _).trans (h₃.trans ?_)
    exact congrArg (fun v : ULift.{1} (Discrete (W ⟶ Y.scheme)) => v.down.as) h₂.symm

  have evalCell (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
      (n : ℕ) (d : H₂(Y)) [restricted : ModObj (T').X Y.over]
      {D : StackOver S}
      (ev₀ : StackOver.Hom D (stableMapEquivariantChowStack Y T' hT (n+1) d (𝟙 T')).toStackOver)
      {c : ConnectedComponents (StackPoints D.X)}
      (I : FixedComponentLocalizationInclusion (stableMapEquivariantChowStack Y T' hT (n+1) d (𝟙 T')) ev₀ c)
      (p : StackOver.Hom (OnBase I.stack) (schemeOverStack F.over))
      (incl : StackOver.Hom (OnBase I.stack) (stableMapDMRealization Y (n+1) d))
      (hi : incl = coherentActionUnderlyingMap T' I.stack
        (trivialCoherentAction (yonedaGrp.obj T') I.stack.val) MX(Y,n+1,d)
        (stableMapEquivariantChowStack Y T' hT (n+1) d (𝟙 T')).action I.equivariant)
      (hfac : ∀ V z, pt(StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map i),V).obj (pt(p,V).obj z) =
        pt(cmp I.component (cmp ev₀ (stableMapMarkedEvaluationOver Y T' hT (n+1) d (𝟙 T') (Fin.last n))),V).obj z) :
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (OnBase I.stack).X.toSchPseudofunctor) (G := (schemeStack Y.scheme).toSchPseudofunctor))
        (incl.left.vcomp (value(Y,n+1,d,Fin.last n).vcomp (schemeStackMap (Over.Hom.left (𝟙 Y.over)))))
        (p.left.vcomp (schemeStackMap i.left))) := by
    subst incl
    exact evalGeneral Y F i (A := stableMapDMRealization Y (n+1) d)
      _ I.component ev₀ (stableMapMarkedEvaluationOver Y T' hT (n+1) d (𝟙 T') (Fin.last n))
      _ p I.overEvaluation (mark_arm Y (n+1) d (Fin.last n)) hfac

  have evA := fun j => evalCell Y F i (Finset.univ.filter fun a => σ a = u j).card (degA j) (restricted := modA j)
    (R (pack j) (t.2 j).1).toOriginalOver (arm t j) (branch j) (iA j) rfl
    (fac (pack j) (t.2 j).1 (idx (pack j) (t.2 j)) (t.2 j).2.2.2)
  have gp := split.capPoint (𝟙 U'.toOver) (StackInGroupoids.Hom.isFiberwiseEquiv_id U'.X)
  refine glue'.elim fun gl glued => ?_
  refine (common ti).elim fun τ hτ => ?_
  let fr := (frames ti).f a₀ hg₀
  let := split.fin
  have properU := (frames ti).sourceProper _ _ _ _ (hm ti) a a₀ hg₀ split
  let isoT := splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
  let z₁ := fun j => z₀ ≫ ((isoT.hom.hom.hom ≫ (changeT j).hom.hom) ≫ isoT.inv.hom.hom)
  let pa := fun j => sliceMapOfStackOverHom (F := a.X) (H := MX(Y,count j+1,degA j))
    (cmp (cmp (qa j) (arm t j).component) (R (pack j) (t.2 j).1).toOriginalOver)
  have armCell (Y : SmoothProjectiveComplexVariety)
      (hT : IsSplitTorusOver T') (n : ℕ) (d : H₂(Y)) [restricted : ModObj (T').X Y.over]
      {D : StackOver S}
      (ev : StackOver.Hom D (stableMapEquivariantChowStack Y T' hT n d (𝟙 T')).toStackOver)
      {c : ConnectedComponents (StackPoints D.X)}
      (I : FixedComponentLocalizationInclusion (stableMapEquivariantChowStack Y T' hT n d (𝟙 T')) ev c)
      {A : FppfSliceStack S} {Q : StackOver S}
      (inc : StackOver.Hom Q (OnBase A)) (a : StackOver.Hom (OnBase A) (OnBase I.stack))
      (w : StackOver.Hom Q (OnBase I.stack))
      (j : StackOver.Hom (OnBase I.stack) (stableMapDMRealization Y n d))
      (p : A.val ⟶ (degreeStableMapProperty Y n d).fullsubcategory)
      (ew : w = cmp inc a)
      (ej : j = coherentActionUnderlyingMap T' I.stack
        (trivialCoherentAction (yonedaGrp.obj T') I.stack.val) MX(Y,n,d)
        (stableMapEquivariantChowStack Y T' hT n d (𝟙 T')).action I.equivariant)
      (ep : p = sliceMapOfStackOverHom (F := A) (H := MX(Y,n,d)) (cmp (cmp a I.component) ev)) :
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q.X.toSchPseudofunctor) (G := (stableMapDMRealization Y n d).X.toSchPseudofunctor))
        (w.left.vcomp j.left)
        (cmp inc (StackOver.ofSliceMap A.property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n d)
          A.property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n d) p)).left) := by
    subst w j p
    exact bigJFixed_series_arm_cell (F := A) I inc a
  have cellsA := fun j => armCell Y hT ((Finset.univ.filter fun a => σ a = u j).card + 1)
    (degA j) (restricted := modA j) (R (pack j) (t.2 j).1).toOriginalOver (arm t j)
    (A := a.X) inc' (qa j) (wa j) (iA j) (pa j) rfl rfl rfl
  refine bigJFixed_positive_end (Y := Y) (F := F) (q := q) i z₀ AX AF ready.1 ready.2.1
    cell cotRet hcot edge hedge tanRet htanI htanR
    cover hz actionY hZ actY αY nodeOp hnodeOp htR
    u σ t.1.val.2 degA ti.val.2 a.X (sliceMapOfStackOverHom (F := a.X) (H := C₀ t) cn)
    pa gl (fun l => tags _ (t.2 l)) (fun V l => lift V _ (t.2 l)) glued.2 htotal
    (fun j hj => ((free j).mp hj).1) fix (Ba := fun j => (arm t j).stack)
    hJ (fun j => bigJFixed_cap_connected (arm t j).isComponent)
    curveB muB maps relB branch iA z₁ (fun j => (parts j).weight) (fun j => (parts j).line)
    (fun j => (parts j).one) (fun j => (parts j).last) blockB evA th hth
    D' hC' (ic := k'.left) hk (Over.w k') (Ec := G') hG
    hP x y hDp kp Gp La Rc hsum hproduct dim
    c' β t' centre' ?mark (fun k V z => ec' V z k) ?last ?cast e₁ e₂ j' hj
    part.hB properU gp w' fr.hA fr.hZ (StackOver.Hom.mk' fr.Z.toBase (fun _ _ => rfl)) split.q
    fr.H split.I split.b split.et split.surj split.rep split.triv
    inc' wa ⟨cellC.some ≪≫ cellC'.some.symm⟩ cellA cellsA fr.ι ψ split.comm
    (Stack.bigJFixed_frame_total Y hT m₀ ti.val.2 z₀ hz cover τ (refineBy ti).val
      hτ.1 hτ.2 AX (K := CY) ready.1 (Iso.refl CY) hZ actY αY aY bY ready'.1 ready'.2.1
      (frames ti) (hm ti) a₀ hg₀ (X := a.X) ψ gl glued.1)
    (fun {Q} hQ gp u₀ _ _ sQ hsQ hq {k δ} g =>
      bigJFixed_series_middle hQ z₀ cover AX (Iso.refl CY) aY bY hZ actY αY gp ready.1
        ready'.1 ready'.2.1 sQ u₀ (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq) hsQ g)
  case last =>
    intro V z
    have e := eβ V z (Fin.last q)
    unfold proj at e
    rw [Fin.lastCases_last] at e
    exact e
  case cast =>
    intro j V z
    have e := eβ V z j.castSucc
    unfold proj at e
    rw [Fin.lastCases_castSucc] at e
    exact e
  case mark => exact fun j => mark_eq F nmark t.1.val.2 (embed j)
end HodgeAtoms
