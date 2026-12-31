module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_output
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_cell
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_ambient_relative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_ready
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_zero_lines
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_line_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_compare
import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_prestable
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_off
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_cap_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_inputs_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_marked_line
import HodgeAtoms.Nodes.def.stack_layer.stack_over.slice_of_stack_over_hom_lift.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_zero_witness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.degree_cap_dm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_zero_finish
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_zero_stages_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_zero_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_objects
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_eval_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_cap_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_elim
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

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

open HodgeAtoms.BigJAssembly
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
local notation "Tor" => splitTorusOver S (ULift.{0} (Fin 1))
attribute [local instance] dmStackDerivedPullback_additive

/-- Given the construction of the stages, the tower with no arms satisfies the complete cap
comparison. -/
theorem BigJAssembly.capZeroWitness (stages : StageConstruction) :
    ZeroWitness (@Split.CapData) := by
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
  refine data.elim fun coeff data => ?_
  refine data.elim fun ζ data => ?_
  have common := data.2.1
  have hcover := data.2.2.1
  have hnz := data.2.2.2.1
  have hcoeff := data.2.2.2.2.1
  let need : ∀ t' : Tower r, StackOver.Hom (OnBase t'.X) (D₀ t).1 → Prop := fun a ee =>
      let tup := t
      let tower := a
      let map₀ := ee
      let X := tower.X
      ∀ totalIdx : I,
      let total := totalIdx.val.2
      let δ₀ := refineBy totalIdx
      let h := m₀ + 1
      let P₀ := degreeStableMapProperty Y h total
      letI := degreeStableMapProperty_isClosed Y h total
      letI := CategoryTheory.Mod.scalarRestriction δ₀.val.hom.hom Y.over
      let ambient := stableMapEquivariantChowStack Y T' hT h total (𝟙 T')
      let fr := frames totalIdx
      let R₀ := fr.R
      let J₀ := fr.I
      let point := Over.mk (𝟙 S)
      let q₀ := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op point)
      let geom := fun c => ∃ w : (J₀ c).stack.val.obj ⟨op point⟩,
        IsBigJFixedShape Y F i (((J₀ c).equivariant.app ⟨q₀⟩).toFunctor.obj w).obj ⟨s,e,σ,d⟩
      let num₀ := fr.num
      let fixedData := fr.f
      ∀ (tags : ∀ l, U l → MarkedMapObject Y.over.hom (𝟙 S) (m₁ l+1) → Prop)
        (ψ : StackOver.Hom (OnBase X) R₀.stackOver), glue tup = total →
      (let X := tower.X
      let d := tup.1.val.2
      let β := fun j => (tup.2 j).1.val.2
      let p := sliceMapOfStackOverHom (F := X) (H := C₀ tup) (cmp map₀ (D₀ tup).2.1)
      let q := fun j => sliceMapOfStackOverHom (F := X)
        (H := (Z (pack j) (tup.2 j).1).stack)
        (cmp (cmp (cmp map₀ ((D₀ tup).2.2 j)) (arm tup j).component) (R (pack j) (tup.2 j).1).toOriginalOver)
      ∃ α : X.val ⟶ P₀.fullsubcategory,
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ψ.left.vcomp R₀.toOriginalOver.left)
        (StackOver.ofSliceMap X.property.1 ambient.stack.property.1 X.property.2 ambient.stack.property.2 α).left) ∧
      bigJFixed_isOrderedGluing i u σ d β total X p q α (fun j => tags _ (tup.2 j))
        (fun V j => lift V _ (tup.2 j))) →
      ∀ c (g : geom (num₀ c))
        (p : Part tower (fixedData c g) ψ) (endpoint : Split p),
        endpoint.CapData
  have ready := bigJFixed_node_ready Y F i hw V hv cover ζ hnz hcover
  refine ready.elim fun z₀ ready => ready.elim fun hz ready => ready.elim fun AX ready =>
    ready.elim fun AF ready => ?_
  refine ready.2.2.elim fun cell ready' => ready'.elim fun hZ ready' =>
    ready'.elim fun q ready' => ready'.elim fun αY ready' => ready'.elim fun aY ready' =>
    ready'.elim fun bY ready' => ?_
  refine ZeroGeometry.elim r F V t.1.val.2 _ inv ζ coeff (D₀ t).1 (D₀ t).2.1 a ee
    data.2.2.2.2.2 need ?_
  refine fun hfree UC RR hH hproper p₀ hp₀ Z₀ π₀ hc₀ desc₀ hd₀ EE GG B fev eM ep ha hB
    rb cot fe hs r₁ r₀ zQ testQ eu test => ?_
  intro tower e₀ e₀data
  refine fun ti tags ψ ht glue' a₀ hg₀ part split => ?_
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (refineBy ti).val.hom.hom Y.over
  let fr := frames ti
  refine fr.capDataDM (r := r) (fun l => b l) (∑ l, c l • b l) w
    (Fin.snoc (α := fun _ => ℕ) k j) (hm ti) tower (dQ := desc₀) hd₀ a₀ hg₀ ψ part split ?_
  refine fun ff eq actS hs2 m pot n₁ n₀ hn hr hv2 ev₀ heq₀ ii hi₀ pr A π hc he θ hθ desc hd qF hqF => ?_
  have card (l : Fin s) : (slots l).card = 1 :=
    ((free l).mp (fun ⟨k,_⟩ => k.elim0)).1
  have uniq (l : Fin s) (_ : l ∈ r.free) : ∃! a, σ a = l := by
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (card l)
    have mem (a : Fin m₀) : σ a = l ↔ a = x := by
      conv => rhs; rw [← Finset.mem_singleton, ← hx]
      simp only [slots, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x,(mem x).mpr rfl,fun a h => (mem a).mp h⟩
  let z := ∑ l, c l • b l
  have hi (t : ℂˣ) (x : ComplexPoint F.over) : t • Point.map i x = Point.map i x := (heq t x).symm
  let mark := fun l => (sliceStackMapToScheme (X := C₀ t) (V := F.over)
    (stableMapSliceMarkedEvaluation F (s+1) t.1.val.2 l)).val
  have key := bigJFixed_cap_zero_word F Y i hi hH π₀ hc₀ σ (fun a => b (w a))
    (fun a => δ (w a)) (fun a => hb (w a)) z fev mark fe card
  refine key.elim fun qY key => ?_
  refine key.2.2.elim fun hq test' => ?_
  refine (common ti).elim fun τ htau => ?_
  have htauχ : τ ≫ chr fr.χ = chr ζ := by
    have h := hχ ti
    rw [← show _ = chr fr.χ from h, ← Category.assoc, htau.2, hcover]
  refine (bigJFixed_weight_embedding τ htau.1).elim fun emb' hemb => ?_
  let X₀ := stableMapEquivariantChowStack Y T' hT (m₀+1) ti.val.2 (𝟙 T')
  let ZF := trivialEquivariantDMStack ii.stack ii.isDM 1
  let Lold := fun l => stackFiniteLocallyFree_pullback
    (stackActionQuotientMap T' ZF.stack X₀.stack ZF.action X₀.action ii.equivariant).left (fr.L l)
  let evY := stableMapMarkedEvaluationOver Y T' hT (m₀+1) ti.val.2 (𝟙 T')
  let pY := fun l => cmp ii.component (cmp ev₀ (evY l))
  let πQ := (trivialActionQuotientProjection T' (C₀ t) desc₀ hd₀).left
  let VQ := fun l => stackFiniteLocallyFree_pullback πQ (B l)
  let : ConnectedSpace (StackPoints (OnBase ii.stack).X) := bigJFixed_cap_connected ii.isComponent
  refine capZeroFinish tower _ part.hB (part.D.inclusionOver (OnBase tower.X)) ii.stack ii.isDM
      qF π hc fr.coeff _ _ _ desc hd₀ hfree VQ (fun _ => rfl)
      (fun l => stackFiniteLocallyFree_pullback_rank πQ _ _ (rb l)) m₀ σ uniq k
      (bigJFixed_free_input σ d u k k 0 free).1 coeff τ htau.1 fr.χ ζ htauχ fr.hcoeff hcoeff
      emb' hemb.1 hemb.2 Lold rfl hproper Z₀ π₀ hc₀ Y.over pY qY he hq (fun a => b (w a)) z rfl
      (fun x => (test x).trans (test' _).symm) ?_
  intro dπ hdπ corr hm' Dm hdM cov ce cp desc' hd' g inc pi pg si sg
    XD YD qD QD πD inc₀ hi' sq ZD TD πZ f₀ hf sf mapQ V₀ U₀
  let α := Classical.choose glue'
  have glued := Classical.choose_spec glue'
  have eh : ev₀.left = (frames ti).R.toOriginalOver.left := congrArg Over.Hom.left heq₀
  have gl := (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
    (congrArg (fun v => ψ.left.vcomp v) eh)) ≪≫ glued.1.some
  have square := split.capSquare ii.component hi₀ qF hqF cov g inc si sg
  have gp := (split.capPoint cov ce).some
  have heLine := bigJFixed_nocut_marked_line p₀ eM ep inc B
  let x₂ : StackOver.Hom (OnBase Dm) (stableMapDMRealization F (s+1) t.1.val.2) := cmp inc (eqToHom (congrArg StackOver.toOver eM.symm))
  have reindex := bigJFixed_central_miss τ fr.χ ζ htauχ emb' hemb.2
  have two := bigJFixed_centre_objects (n := s+1) UC (stableMapDMRealization_dm F (s+1) t.1.val.2).1
    hw ζ hnz V RR p₀ eM ep EE GG ha hB hdM inc x₂ rfl reindex
  refine two.elim fun QA two => ?_
  have st := capZeroStagesOfInclusion stages emb' ii _ desc Dm hdM hd' g tower.X tower.hX hd₀
    inc s r.free (fun _ => 0) tower.k zQ V₀ U₀ U₀ hemb.1 πZ corr hm' gp
    _ _ _ _ r₁ r₀ _ hs u rfl (fun y L nd h0 hsub => eu L nd h0 hsub y) QA two.2.1
    (fun l _ hl => two.2.2 l hl) _ two.1
  let cent := cmp e₀ (D₀ t).2.1
  let arms := fun l => sliceMapOfStackOverHom (F := tower.X) (H := (Z (pack l) (t.2 l).1).stack)
    (cmp (cmp (cmp e₀ ((D₀ t).2.2 l)) (arm t l).component) (R (pack l) (t.2 l).1).toOriginalOver)
  let βA := fun l => (t.2 l).1.val.2
  let tag := fun l => tags _ (t.2 l)
  let la := fun V l => lift V _ (t.2 l)
  have curves := bigJFixed_nocut_inputs_inclusion i u σ t.1.val.2 βA ti.val.2 cent e₀data eM arms α
    tag la glued.2 ht card inc ii g ψ ev₀ square.some gl x₂ rfl
  have ev := bigJFixed_nocut_eval i hT u σ t.1.val.2 βA ti.val.2 cent e₀data arms
    (cmp ψ ev₀) α tag la gl glued.2 qY key.2.1 key.1
  have transport := fun l => bigJFixed_cap_eval_comp g inc ii.component ψ
    ev₀ (evY l) (qY l) square.some (ev l)
  have cell₁ := (bigJFixed_nocut_cell Y hT (m₀+1) ti.val.2 ev₀ ii g).some
  refine ready'.2.2.elim fun l hl => ?_
  refine hl.2.elim fun iso sep => ?_
  let CY := AX.cotangentObject (schemeStack_isDeligneMumford Y.scheme)
    (schemeStack_isDeligneMumford S).isAlgebraicStack
  have hh := Stack.bigJFixed_nocut_output Y hT m₀ ti.val.2 z₀ hz cover τ (refineBy ti).val
      htau.1 htau.2 AX (K := AX.cotangentObject (schemeStack_isDeligneMumford Y.scheme) (schemeStack_isDeligneMumford S).isAlgebraicStack) ready.1 (Iso.refl CY) hZ q αY aY bY ready'.1 ready'.2.1
      (D := fr.R.stackOver) ev₀ (c := fr.num a₀) ii actS hs2 m pot hn θ hθ
  have step := hh desc
  have step₂ := step hd (Q := OnBase Dm) hdM g (cmp g (cmp ii.component ev₀)) cell₁ (C₀ := F) i (Stack.bigJFixed_lifted_fix hfix) (n := s) (β := t.1.val.2) x₂ σ
  have step₀ := step₂ (fun l => stackFiniteLocallyFree_pullback p₀.left (B l))
      cot UC hw V ζ hnz emb' hemb.1 hemb.2 l hl.1 sep.2.2.1 sep.2.2.2
  have step₃ := step₀ curves
  have withLines := step₃ gp (d := dπ) hdπ fr.L fr.hL
  have withMaps := withLines XD QD qD πD inc.left inc₀ f₀ sq sf
  have withB := withMaps B rb
  have comp := withB heLine
  let Lnew := comp.2.choose
  have data := comp.2.choose_spec
  refine ⟨Lnew,data.1,data.2.1,data.2.2.1,data.2.2.2,transport,?_⟩
  exact st comp.1
end HodgeAtoms
