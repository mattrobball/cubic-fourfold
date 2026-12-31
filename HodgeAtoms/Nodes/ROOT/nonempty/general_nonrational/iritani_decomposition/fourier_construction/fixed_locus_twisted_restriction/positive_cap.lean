module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_joint_marks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_glued_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_series_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_ordered_stages_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_ambient_relative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_arm_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_holds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_ready
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_positive_witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.degree_cap_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_positive_tower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_positive_stages
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_positive_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_positive_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_ordered_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_cap_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_elim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_equivariant_arm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_arm_lines
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_eval_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_two
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_cap_point
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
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

/-- The ordered weight comparison and the cotangent lines on the same cover
give the cap test for a positive number of moving branches. -/
theorem BigJAssembly.positiveCap (stages : StageConstruction) (joint : PositiveSeries) (q : ℕ) :
    PositiveWitness q (@Split.CapData) := by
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
    s e σ d w k I C fin selected fixed hC good hd u free last hl slots ord stable
    Param pack m₁ J hT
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
    ready'.elim fun actY ready' => ready'.elim fun αY ready' => ready'.elim fun aY ready' =>
    ready'.elim fun bY ready' => ?_
  refine PositiveGeometry.elim r u σ k F V t.1.val.2 ζ (fun l => (arm t l).stack)
    (fun l => (arm t l).isDM) coeff parts L gA ar ins (endpoint t) _ inv a ee data.1 need ?_
  refine fun prodSlice hProd leftB rightB leftRank rightRank saved projA ordered
    UC RR E₀ hH p₀ EE GG B fev eM ep ha hb' ea eb rb cot rankE isoE rn en
    Q₀ hQ prQ e₀ pK pD cellC cellA LL WW evH lQ rQ projections evC evA fe
    Z₀ π₀ hc₀ desc₀ hd₀ dim value scalar scalarEq hs r₁ r₀ nilQ units marks
    nodeEq unitEq markEq zQ eu => ?_
  -- Package the product while its arms still have the types supplied by the geometry.
  have product : ArmProduct (fun l => (arm t l).stack) (fun l => (arm t l).isDM)
      (fun l => (Finset.univ.filter fun j => σ j = u l).card) parts leftB rightB projA := ⟨ordered⟩
  let mods := fun l => CategoryTheory.Mod.scalarRestriction (ρ (pack l) (t.2 l).1).val.hom.hom Y.over
  intro marked testQ tower
  refine fun ti tags ψ ht glue' a₀ hg₀ part split => ?_
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (refineBy ti).val.hom.hom Y.over
  let fr := frames ti
  refine fr.capDataDM (r := r) (fun l => b l) (∑ l, c l • b l) w
    (Fin.snoc (α := fun _ => ℕ) k j) (hm ti) tower (dQ := desc₀) hd₀ a₀ hg₀ ψ part split ?_
  refine fun ff eq actS hs2 m pot n₁ n₀ hn hr hv2 ev₀ heq₀ ii hi₀ pr A π hc he θ hθ desc hd qF hqF => ?_
  have card (l : Fin s) (hl : l ∉ Set.range u) : (slots l).card = 1 := ((free l).mp hl).1
  have uniq (l : Fin s) (hl : l ∈ r.free) : ∃! a, σ a = l := by
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (card l (by simpa [r,Set.mem_range] using hl))
    have mem (a : Fin m₀) : σ a = l ↔ a = x := by
      conv => rhs; rw [← Finset.mem_singleton, ← hx]
      simp only [slots, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x,(mem x).mpr rfl,fun a h => (mem a).mp h⟩
  let z := ∑ l, c l • b l
  have hi (t : ℂˣ) (x : ComplexPoint F.over) : t • Point.map i x = Point.map i x := (heq t x).symm
  let mark := fun l => (sliceStackMapToScheme (X := C₀ t) (V := F.over)
    (stableMapSliceMarkedEvaluation F (s+1) t.1.val.2 l)).val
  let count := fun j => (slots (u j)).card
  choose pc armDim armLaw using (fun j => (arms j).2)
  let pm := fun j => (armLaw j).2.2.2.2.1
  let srcA := fun j => cmp e₀ ((D₀ t).2.2 j)
  let fA := fun j => f (pack j) (t.2 j).1 (idx (pack j) (t.2 j))
  let eA := fun j (a : Fin (count j)) => cmp (srcA j) (fA j a.castSucc)
  let eC := fun j => cmp (cmp e₀ (D₀ t).2.1) (mark j)
  let cproj : Fin (s+1) → (schemePower F.over (s+1) ⟶ F.over) := fun k =>
    Over.homMk (WidePullback.π (fun _ : Fin (r.s+1) => F.over.hom) k)
      (WidePullback.π_arrow (fun _ : Fin (r.s+1) => F.over.hom) k)
  have cen (V x j) : (pt(evH,V).obj x).down.as ≫ (rQ ≫ cproj j).left =
      (pt(eC j,V).obj x).down.as := by
    refine (Category.assoc _ rQ.left (cproj j).left).symm.trans ?_
    exact (congrArg (fun y => y ≫ (cproj j).left) (evC V x)).trans (fe V (pt((D₀ t).2.1,V).obj (pt(e₀,V).obj x)) j)
  have armEq (j a V x) : (pt(evH,V).obj x).down.as ≫ ((lQ ≫ projections j) ≫ pc j a).left =
      (pt(eA j a,V).obj x).down.as := by
    refine (Category.assoc _ (lQ ≫ projections j).left (pc j a).left).symm.trans ?_
    exact (congrArg (fun y => y ≫ (pc j a).left) (evA V x j)).trans ((pm j V (pt((D₀ t).2.2 j,V).obj (pt(e₀,V).obj x))).2 a)
  let πQ := (trivialActionQuotientProjection T' Q₀ desc₀ hd₀).left
  let Cq := fun j => stackFiniteLocallyFree_pullback pD (B j)
  let Dq := fun j (a : Fin (count j+1)) => stackFiniteLocallyFree_pullback pK
    (stackFiniteLocallyFree_pullback (projA j) ((parts j).line a))
  let wq := fun j => (parts j).weight
  have rc := fun j => stackFiniteLocallyFree_pullback_rank pD _ _ (rb j)
  have rd := fun j a => stackFiniteLocallyFree_pullback_rank pK _ _
    (stackFiniteLocallyFree_pullback_rank (projA j) _ _ ((parts j).one a))
  let Q := trivialEquivariantDMStack Q₀ hQ 1
  have markData := capArmLines Q πQ u σ Cq rc (fun j a => Dq j a.castSucc)
    (fun j a => wq j a.castSucc) (fun j a => rd j a.castSucc) marks markEq
  refine markData.elim fun Bq h => ?_
  refine h.elim fun χq h => ?_
  refine h.2.2.2.elim fun A₀ hA₀ => ?_
  have key := capPositiveInputs F Y i hi Q₀ hQ prQ coeff π₀ hc₀ u σ (fun a => b (w a))
    (fun a => δ (w a)) (fun a => hb (w a)) z evH lQ rQ (fun j => (L j).over)
    projections ins pc cproj eC eA cen armEq card
  refine (key ?equiv (fun j => (armLaw j).2.2.2.2.2.2.1 hQ π₀ hc₀) scalar scalarEq k marks A₀ hA₀.2.2).elim fun qY key => ?_
  case equiv =>
    intro j a
    refine (goodInv (pack j) (t.2 j).1).2.elim fun act aux => ?_
    refine aux.elim fun smul aux => ?_
    refine aux.elim fun muA aux => ?_
    refine aux.elim fun Earm aux => ?_
    refine aux.elim fun a₁ aux => ?_
    refine aux.elim fun a₀ aux => ?_
    have caps := aux.2.2.2
    refine caps.elim fun xa caps => ?_
    refine caps.elim fun La caps => ?_
    refine caps.elim fun coeffA caps => ?_
    refine caps.elim fun χA caps => ?_
    have all := caps.2.2.2.2.2
    refine (all (idx (pack j) (t.2 j)) (t.2 j).2.2.1).elim fun unitA ainfo => ?_
    refine ainfo.2.elim fun properA ainfo => ?_
    refine ainfo.elim fun UA ainfo => ?_
    refine ainfo.elim fun πa ainfo => ?_
    refine ainfo.elim fun hca ainfo => ?_
    refine ainfo.elim fun heqA ainfo => ?_
    exact bigJFixed_cap_equivariant_arm hQ (arm t j).isDM (srcA j) π₀ hc₀ (B := UA) πa hca Y.over
        (fA j a.castSucc) evH ((lQ ≫ projections j) ≫ pc j a) (armEq j a) (heqA a.castSucc)
  refine key.2.2.2.elim fun hq test' => ?_
  refine (common ti).elim fun τ htau => ?_
  have htauχ : τ ≫ chr fr.χ = chr ζ := by
    have h := hχ ti
    rw [← show _ = chr fr.χ from h, ← Category.assoc, htau.2, hcover]
  refine (bigJFixed_weight_embedding τ htau.1).elim fun emb' hemb => ?_
  let X₀ := stableMapEquivariantChowStack Y T' hT (m₀+1) ti.val.2 (𝟙 T')
  let ZF := trivialEquivariantDMStack ii.stack ii.isDM 1
  let Lold := fun l => stackFiniteLocallyFree_pullback
    (stackActionQuotientMap T' ii.stack X₀.stack ZF.action X₀.action ii.equivariant).left (fr.L l)
  let evY := stableMapMarkedEvaluationOver Y T' hT (m₀+1) ti.val.2 (𝟙 T')
  let pY := fun l => cmp ii.component (cmp ev₀ (evY l))
  let : ConnectedSpace (StackPoints (OnBase ii.stack).X) := bigJFixed_cap_connected ii.isComponent
  refine capPositiveTower (r := r) Q₀ hQ dim value _ part.hB (part.D.inclusionOver (OnBase tower.X)) ii.stack ii.isDM
    qF π hc fr.coeff _ _ _ desc hd₀ Cq rc tower.E units (fun j _ => nilQ j.castSucc) zQ testQ m₀ σ uniq k
    (bigJFixed_free_input σ d u k k 0 free).1 A₀ hA₀.2.1 coeff τ htau.1 fr.χ ζ htauχ fr.hcoeff hcoeff
    emb' hemb.1 hemb.2 Lold rfl prQ Z₀ π₀ hc₀ Y.over pY qY he hq (fun a => b (w a)) z rfl
    test' ?joint
  refine fun dπ hdπ corr hm' (Dm : FppfSliceStack (Spec (@CommRingCat.of ℂ Complex.commRing))) hdM cov ce cp desc' hd' g inc' pi pg si sg inc₀ hi' sq f₀ hf sf => ?_
  have square := split.capSquare ii.component hi₀ qF hqF cov g inc' si sg
  have gp := (split.capPoint cov ce).some
  refine glue'.elim fun α glued => ?_
  have gl := glued.1.some
  have eh : ev₀.left = (frames ti).R.toOriginalOver.left := congrArg Over.Hom.left heq₀
  rw [← eh] at gl
  let rA := fun l => cmp (cmp (srcA l) (arm t l).component)
    (R (pack l) (t.2 l).1).toOriginalOver
  have ev := bigJFixed_cap_ordered_eval i hT u σ t.1.val.2 (fun l => (t.2 l).1.val.2)
    ti.val.2 Q₀ mods (cmp e₀ (D₀ t).2.1) rA (cmp ψ ev₀) α
    (fun l => tags _ (t.2 l)) (fun V l => lift V _ (t.2 l)) gl glued.2 qY
    key.1 key.2.1 key.2.2.1
  have transport := fun l => bigJFixed_cap_eval_comp g inc' ii.component ψ
    ev₀ (evY l) (qY l) square.some (ev l)
  let CY := AX.cotangentObject (schemeStack_isDeligneMumford Y.scheme)
    (schemeStack_isDeligneMumford S).isAlgebraicStack
  refine eM.elim fun eM epM => ?_
  let πZ := (trivialActionQuotientProjection T' ii.stack dπ hdπ).left
  let nodeB := fun j a => stackFiniteLocallyFree_pullback pD (stackFiniteLocallyFree_pullback fev.left
    (stackFiniteLocallyFree_pullback (schemeStackMap
      (WidePullback.π (fun _ : Fin (r.s+1) => F.over.hom) (u j).castSucc)) (E₀ a)))
  let lb := fun j => wq j (Fin.last (count j))
  let κ := fun j => Finsupp.embDomain (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (lb j)
  have hk (j) : κ j ≠ 0 := by
    intro h0
    apply (parts j).last
    have eq : Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (κ j) = lb j :=
      bigJFixed_up_down (lb j)
    rw [h0] at eq
    exact eq.symm.trans (by simp)
  have families := fun (l : Fin (q+1)) => Stack.bigJFixed_series_arm_data Stack.bigJFixed_series_holds Y hT (count l) (t.2 l).1.val.2 z₀ hz
      cover (changeT l) (ρ (pack l) (t.2 l).1).val (hcT l) (hcR l) AX (K := CY)
      ready.1 (Iso.refl CY) hZ actY αY aY bY ready'.1 ready'.2.1
      (R (pack l) (t.2 l).1).toOriginalOver (arm t l) (parts l) (armLaw l).2.2.2.2.2.2.2
  choose sums armData using families
  let qG := (trivialActionQuotientProjection T' Dm desc' hd').left
  let XG := trivialEquivariantDMStack Dm hdM 1
  let normals := fun l a => stackFiniteLocallyFree_pullback fev.left
    (stackFiniteLocallyFree_pullback (schemeStackMap
      (WidePullback.π (fun _ : Fin (r.s+1) => F.over.hom) l)) (E₀ a))
  have cpaste := (bigJFixed_cap_glued_cell Y hT (m₀+1) ti.val.2 ev₀ ii g (X := Q₀)
    inc' ψ α square.some gl).some
  have bridge {X Y Z : StackOver S} (f : StackOver.Hom X Y) (g : StackOver.Hom Y Z)
      (p : StackInGroupoids.Hom X.X Z.X)
      (h : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (f.left.vcomp g.left) p)) :
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (Over.Hom.left (cmp f g)) p) := h
  have cC := bridge e₀ (D₀ t).2.1 pD cellC
  have cA := fun j => bridge e₀ ((D₀ t).2.2 j) (pK.vcomp (projA j)) (cellA j)
  obtain ⟨RA,TA,armsP,cenP,diag,marksP⟩ := joint.apply.pieces.out Y F i hw V hv cover ζ hnz hcover z₀ hz AX AF ready.1 ready.2.1
    cell hZ actY αY aY bY ready'.1 ready'.2.1 ready'.2.2 hT (m := r.s) u σ t.1.val.2
    (fun l => (t.2 l).1.val.2) ti.val.2 card ht changeT (fun l => (ρ (pack l) (t.2 l).1).val)
    hcT hcR (fun l => (R (pack l) (t.2 l).1).stackOver)
    (fun l => (R (pack l) (t.2 l).1).toOriginalOver) (fun l => idx (pack l) (t.2 l))
    (arm t) parts sums armData UC E₀ p₀ eM epM B cot isoE Q₀ hQ (cmp e₀ (D₀ t).2.1)
    (fun j => cmp e₀ ((D₀ t).2.2 j)) (ProdA := (OnBase prodSlice).X) pK projA pD cC cA normals en
    leftB rightB product RR EE GG ea eb α (fun l => tags (pack l) (t.2 l)) (fun V l => lift V (pack l) (t.2 l))
    glued.2 τ (refineBy ti).val htau.1 htau.2 emb' hemb.1 hemb.2 (D := fr.R.stackOver) ev₀ (c := fr.num a₀) ii
    actS hs2 m pot hn θ hθ desc hd (OnBase Dm) hdM gp g inc' cpaste (desc₀ := dπ) hdπ fr.L fr.hL
    XG Q qG πQ inc₀ f₀ sq sf Bq χq h.1 h.2.1 h.2.2.1 (rc _)
  refine ⟨capOrderedStagesOfInclusion stages emb' ii _ desc Dm hdM hd' g Q₀ hQ hd₀ inc' r.s r.free dim zQ
      hemb.1 πZ corr hm' gp pK pD leftB rightB _ _ _ _ r₁ r₀ _ hs (q+1) u rfl
      (fun x l nd nz sub => eu l nd nz sub x) inc₀ sq hw ζ hnz
      (Finset.univ.sort (· ≤ ·)) (Finset.sort_nodup _ _) (by simp)
      nodeB (fun a => (V a).rank (genericPoint F.scheme))
      (fun j a => stackFiniteLocallyFree_pullback_rank pD _ _ (rn (u j).castSucc a))
      Cq (fun j => Dq j (Fin.last (count j))) rc (fun j => rd j (Fin.last (count j)))
      lb κ hk (fun j => bigJFixed_up_down (lb j))
      RA TA diag tower.E units nodeEq unitEq (fun i hi => (armsP i hi).out) (fun i => (cenP i).out), ?_⟩
  exact capJointMarks XG Q ZF πQ πZ inc₀ f₀ σ r.free Cq Bq χq A₀ hA₀.1 τ Lold transport marksP

end HodgeAtoms
