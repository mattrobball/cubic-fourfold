module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.transfer
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.section_base_cell.api
import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart.api
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_functor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.object
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.category
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme_total
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_eval_comparison
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_chart_smul
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_smul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.torsor_hom

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
attribute [local irreducible] coherentEquivariantMap_at
attribute [local irreducible] actionQuotientUnderlyingTestMarking
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "hB" q => (StackOver.ofAlgSpace (Over.mk (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map q)))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- Two morphisms between the same pair of fppf `G`-torsors over a commutative group scheme `G`
that induce the same base morphism differ on total spaces by the action of a base morphism into
`G`. -/
theorem torsor_hom_pair_gauge_of_same_base {S₀ : Scheme.{0}}
    (G : Grp (Over S₀)) [IsCommMonObj G.X]
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {r t : (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck}
    (ρ₁ ρ₂ : r ⟶ t) (hbase : ρ₁.base = ρ₂.base) :
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S₀) G.X
    let U : Over S₀ := E.obj t
    let _ : ModObj G.X U := t.fiber.act
    ∃ g : r.base ⟶ G.X,
      (r.fiber.π ≫ g : E.obj r ⟶ G.X) • (E.map ρ₂ : E.obj r ⟶ U) =
        (E.map ρ₁ : E.obj r ⟶ U) := by
  intro E U
  let π : U ⟶ t.base := t.fiber.π
  let _ : ModObj G.X U := t.fiber.act
  have _ : IsFppfGTorsor (G := G.X) π := t.fiber.isTorsor
  let Pr : Over S₀ := E.obj r
  let πr : Pr ⟶ r.base := r.fiber.π
  let _ : ModObj G.X Pr := r.fiber.act
  have _ : IsFppfGTorsor (G := G.X) πr := r.fiber.isTorsor
  let ρ₁E : Pr ⟶ U := E.map ρ₁
  let ρ₂E : Pr ⟶ U := E.map ρ₂
  have hpi_eq : ρ₂E ≫ π = ρ₁E ≫ π := by
    have h1 := torsorTotalSpace_map_π ρ₁
    have h2 := torsorTotalSpace_map_π ρ₂
    change ρ₁E ≫ π = πr ≫ ρ₁.base at h1
    change ρ₂E ≫ π = πr ≫ ρ₂.base at h2
    rw [h1, h2, hbase]
  obtain ⟨gP, hgP, _⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G.X) π ρ₂E ρ₁E hpi_eq
  have hgP_inv : γ[G.X, Pr] ≫ gP = snd G.X Pr ≫ gP := by
    have hpi_act : (γ[G.X, Pr] ≫ ρ₂E) ≫ π = (γ[G.X, Pr] ≫ ρ₁E) ≫ π := by
      rw [Category.assoc, Category.assoc, hpi_eq]
    obtain ⟨_, _, hu_uniq⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G.X) π
      (γ[G.X, Pr] ≫ ρ₂E) (γ[G.X, Pr] ≫ ρ₁E) hpi_act
    have hL : (γ[G.X, Pr] ≫ gP) • (γ[G.X, Pr] ≫ ρ₂E) = γ[G.X, Pr] ≫ ρ₁E := by
      rw [← ModObj.comp_smul, hgP]
    have hR : (snd G.X Pr ≫ gP) • (γ[G.X, Pr] ≫ ρ₂E) = γ[G.X, Pr] ≫ ρ₁E := by
      have hγ : γ[G.X, Pr] = (fst G.X Pr) • (snd G.X Pr) := by
        change γ[G.X, Pr] = lift (fst G.X Pr) (snd G.X Pr) ≫ γ[G.X, Pr]
        rw [lift_fst_snd, Category.id_comp]
      have hmod₁ : γ[G.X, Pr] ≫ ρ₁E = (fst G.X Pr) • (snd G.X Pr ≫ ρ₁E) := by
        have _ : IsModHom G.X ρ₁E := ((torsorTotalSpace G).map ρ₁).isModHom
        rw [hγ, IsModHom.map_smul]
      have hmod₂ : γ[G.X, Pr] ≫ ρ₂E = (fst G.X Pr) • (snd G.X Pr ≫ ρ₂E) := by
        have _ : IsModHom G.X ρ₂E := ((torsorTotalSpace G).map ρ₂).isModHom
        rw [hγ, IsModHom.map_smul]
      rw [hmod₁, hmod₂, ← mul_smul, mul_comm, mul_smul, ← ModObj.comp_smul, hgP]
    exact (hu_uniq _ hL).trans (hu_uniq _ hR).symm
  obtain ⟨g, hg, _⟩ := IsFppfGTorsor.existsUnique_descend (G := G.X) πr gP hgP_inv
  exact ⟨g, by rw [hg]; exact hgP⟩

variable (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
  [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
  {r : ℕ} (ρ : GTor(r) ⟶ T) {v d : ℤ} (a c : EdidinGrahamStablePair (K := ℂ) r v d)
  (O : StablePairOverlap a c)
  (Ya : Over a.pair.quotient.left) (Yc : Over c.pair.quotient.left)

/-- Step (1) for `exists_overlap_section`: from an equivariant map `i : E_a ⟶ E_c` over
`j : B_a ⟶ B_c`, construct the torsor morphism into `j* E_c`, the classifying-stack isomorphism
`isoAB` over `B_a`, and the overlap section `τ : B_a ⟶ O.W` with `τ ≫ O.fst = 𝟙`, `τ ≫ O.snd = j`,
and `O.chart(id, j, isoAB) = τ`. -/
theorem overlap_section_base_point
    (i : a.pair.torsorObject.E ⟶ c.pair.torsorObject.E) (j : a.pair.quotient ⟶ c.pair.quotient)
    (hi : letI := a.pair.torsorObject.act
      letI := c.pair.torsorObject.act
      γ[(GTor(r)).X, a.pair.torsorObject.E] ≫ i =
        ((GTor(r)).X ◁ i) ≫ γ[(GTor(r)).X, c.pair.torsorObject.E])
    (hj : a.pair.torsorObject.π ≫ j = i ≫ c.pair.torsorObject.π) :
    let eaid : (hB a.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op a.pair.quotient.left⟩ :=
      ⟨⟨𝟙 a.pair.quotient.left⟩⟩
    let xb : (hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op a.pair.quotient.left⟩ :=
      ⟨⟨j.left⟩⟩
    ∃ (τ : a.pair.quotient ⟶ O.W)
      (torsorHom : a.pair.torsorObject ⟶ QuotientStack.pullbackObj j c.pair.torsorObject)
      (isoAB : (a.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj eaid ≅
        (c.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj xb),
      τ ≫ O.fst = 𝟙 _ ∧
      τ ≫ O.snd = j ∧
      torsorHom.u = pullback.lift i a.pair.torsorObject.π hj.symm ∧
      (((Over.Hom.left O.chart).app ⟨op a.pair.quotient.left⟩).toFunctor.obj
        ({ fst := eaid, snd := xb, iso := isoAB } :
          (StackOver.twoFibreProduct a.classifying c.classifying).X.toSchPseudofunctor.obj
            ⟨op a.pair.quotient.left⟩)).down.as = τ.left := by
  classical
  let G := GTor(r)
  let F := quotientSlice G.X (Over.mk (𝟙 S))
  let P : QuotientStackObj G.X (Over.mk (𝟙 S)) a.pair.quotient :=
    QuotientStack.pullbackObj j c.pair.torsorObject
  let uHom : a.pair.torsorObject.E ⟶ P.E :=
    pullback.lift i a.pair.torsorObject.π hj.symm
  have huHom_snd : uHom ≫ pullback.snd c.pair.torsorObject.π j = a.pair.torsorObject.π :=
    pullback.lift_snd i a.pair.torsorObject.π hj.symm
  let _ : ModObj G.X a.pair.torsorObject.E := a.pair.torsorObject.act
  let _ : ModObj G.X P.E := P.act
  let _ : IsFppfGTorsor (G := G.X) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
  have hPtors : IsFppfGTorsor (G := G.X) P.π :=
    (QuotientStack.pullback_isFppfGTorsor j c.pair.torsorObject).1
  let _ : IsFppfGTorsor (G := G.X) P.π := hPtors
  have hMod : IsModHom G.X uHom := by
    refine ⟨?_⟩
    apply pullback.hom_ext
    · have hiHom : IsModHom G.X i := ⟨hi⟩
      have hfst : γ[G.X, P.E] ≫ pullback.fst c.pair.torsorObject.π j =
          MonoidalCategory.MonoidalLeftActionStruct.actionHomRight G.X
              (pullback.fst c.pair.torsorObject.π j) ≫
            γ[G.X, c.pair.torsorObject.E] := by
        simpa only [MonoidalCategory.selfLeftAction_actionHomRight] using
          (torsorPullbackFst_isModHom (G := G) c.pair.torsorObject j).smul_hom
      rw [Category.assoc, Category.assoc, pullback.lift_fst]
      change γ[G.X, a.pair.torsorObject.E] ≫ i =
        MonoidalCategory.MonoidalLeftActionStruct.actionHomRight G.X uHom ≫
          γ[G.X, P.E] ≫ pullback.fst c.pair.torsorObject.π j
      rw [hfst]
      change γ[G.X, a.pair.torsorObject.E] ≫ i =
        MonoidalCategory.MonoidalLeftActionStruct.actionHomRight G.X uHom ≫
          (MonoidalCategory.MonoidalLeftActionStruct.actionHomRight G.X
              (pullback.fst c.pair.torsorObject.π j) ≫
            γ[G.X, c.pair.torsorObject.E])
      rw [← Category.assoc, ← MonoidalCategory.MonoidalLeftAction.actionHomRight_comp,
        pullback.lift_fst]
      exact hiHom.smul_hom
    · have hact := a.pair.torsorObject.isTorsor.actOver
      change γ[G.X, a.pair.torsorObject.E] ≫ a.pair.torsorObject.π =
        snd G.X a.pair.torsorObject.E ≫ a.pair.torsorObject.π at hact
      have hPsnd : γ[G.X, P.E] ≫ pullback.snd c.pair.torsorObject.π j =
          snd G.X P.E ≫ pullback.snd c.pair.torsorObject.π j :=
        pullback.lift_snd _ _ _
      have hR : MonoidalCategory.MonoidalLeftActionStruct.actionHomRight G.X uHom ≫
            γ[G.X, P.E] ≫ pullback.snd c.pair.torsorObject.π j =
          snd G.X a.pair.torsorObject.E ≫ a.pair.torsorObject.π := by
        rw [hPsnd]
        have hstep : (G.X ◁ uHom) ≫ snd G.X P.E ≫ pullback.snd c.pair.torsorObject.π j =
            snd G.X a.pair.torsorObject.E ≫ a.pair.torsorObject.π := by
          rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
            Category.assoc, huHom_snd]
        simpa only [MonoidalCategory.selfLeftAction_actionHomRight] using hstep
      rw [Category.assoc, Category.assoc, pullback.lift_snd]
      change γ[G.X, a.pair.torsorObject.E] ≫ a.pair.torsorObject.π =
        MonoidalCategory.MonoidalLeftActionStruct.actionHomRight G.X uHom ≫
          γ[G.X, P.E] ≫ pullback.snd c.pair.torsorObject.π j
      rw [hact]
      exact hR.symm
  have hIso : IsIso uHom := by
    have _ : IsModHom G.X uHom := hMod
    refine isIso_of_torsor_hom (G := G.X) (π := a.pair.torsorObject.π) (π' := P.π)
      (κ := uHom) huHom_snd ?_
    intro W0 g l
    exact IsModHom.map_smul uHom g l
  let torsorHom : a.pair.torsorObject ⟶ P :=
    { u := uHom
      overT := pullback.lift_snd i a.pair.torsorObject.π hj.symm
      isIso := hIso
      equivariant := hMod
      commutes := Over.mkIdTerminal.hom_ext _ _ }
  let torsorIso : a.pair.torsorObject ≅ P := asIso torsorHom
  let aSlice : (totalProj F).Fiber a.pair.quotient.left :=
    SliceExtension.mk (F := F) a.pair.quotient.hom a.pair.torsorObject
  let cSlice : (totalProj F).Fiber c.pair.quotient.left :=
    SliceExtension.mk (F := F) c.pair.quotient.hom c.pair.torsorObject
  have htorsorSlice : aSlice ≅ SliceExtension.mk (F := F) a.pair.quotient.hom P := by
    change (inclFibre (F := F) a.pair.quotient.left a.pair.quotient.hom).obj a.pair.torsorObject ≅
      (inclFibre (F := F) a.pair.quotient.left a.pair.quotient.hom).obj P
    exact (inclFibre (F := F) a.pair.quotient.left a.pair.quotient.hom).mapIso torsorIso
  have hisoP : SliceExtension.mk (F := F) a.pair.quotient.hom P ≅
      (SliceExtension.pull j.left).obj cSlice :=
    isoP (F := F) (Y := a.pair.quotient) (w₁ := c.pair.quotient.hom) j c.pair.torsorObject
  let Fa := (hB a.pair.quotient.hom).toOver.left.toSchPseudofunctor
  let Fc := (hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor
  let BTf := (quotientStackOver G.X (Over.mk (𝟙 S))).toOver.left.toSchPseudofunctor
  let eaid : Fa.obj ⟨op a.pair.quotient.left⟩ := ⟨⟨𝟙 a.pair.quotient.left⟩⟩
  let ecid : Fc.obj ⟨op c.pair.quotient.left⟩ := ⟨⟨𝟙 c.pair.quotient.left⟩⟩
  let xb : Fc.obj ⟨op a.pair.quotient.left⟩ := ⟨⟨j.left⟩⟩
  let ea : (a.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj eaid ≅
      SliceExtension.mk (F := F) a.pair.quotient.hom a.pair.torsorObject :=
    Classical.choice a.classifies
  let ec : (c.classifying.left.app ⟨op c.pair.quotient.left⟩).toFunctor.obj ecid ≅
      SliceExtension.mk (F := F) c.pair.quotient.hom c.pair.torsorObject :=
    Classical.choice c.classifies
  let fop : (⟨op c.pair.quotient.left⟩ : LocallyDiscrete Schemeᵒᵖ) ⟶ ⟨op a.pair.quotient.left⟩ :=
    j.left.op.toLoc
  let natc := c.classifying.left.naturality fop
  have hxb_eq : (Fc.map fop).toFunctor.obj ecid = xb := by
    change ((Pseudofunctor.ofPresheaf (yoneda.obj c.pair.quotient.left)).map fop).toFunctor.obj
      (show ULift (Discrete (c.pair.quotient.left ⟶ c.pair.quotient.left)) from
        ⟨⟨𝟙 c.pair.quotient.left⟩⟩) = xb
    rw [Pseudofunctor.ofPresheaf_map_obj]
    rfl
  let natcComp : (c.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj
        ((((hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor).map fop).toFunctor.obj ecid) ≅
      ((((quotientStackOver (GTor(r)).X (Over.mk (𝟙 S))).toOver.left.toSchPseudofunctor).map fop).toFunctor.obj
        ((c.classifying.left.app ⟨op c.pair.quotient.left⟩).toFunctor.obj ecid)) :=
    (Cat.Hom.toNatIso natc).app ecid
  let ecAtX : (c.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj xb ≅
      (BTf.map fop).toFunctor.obj
        ((c.classifying.left.app ⟨op c.pair.quotient.left⟩).toFunctor.obj ecid) :=
    eqToIso (congrArg (fun z => (c.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj z)
      hxb_eq.symm) ≪≫ natcComp
  let ecMapped : (BTf.map fop).toFunctor.obj
        ((c.classifying.left.app ⟨op c.pair.quotient.left⟩).toFunctor.obj ecid) ≅
      (BTf.map fop).toFunctor.obj
        (SliceExtension.mk (F := F) c.pair.quotient.hom c.pair.torsorObject) :=
    ((BTf.map fop).toFunctor).mapIso ec
  have hmap_obj : (BTf.map fop).toFunctor.obj
        (SliceExtension.mk (F := F) c.pair.quotient.hom c.pair.torsorObject) =
      (SliceExtension.pull j.left).obj cSlice :=
    sliceExtension_map_obj (F := F) j.left cSlice
  let ecToPull : (c.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj xb ≅
      (SliceExtension.pull j.left).obj cSlice :=
    ecAtX ≪≫ ecMapped ≪≫ eqToIso hmap_obj
  let isoAB : (a.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj eaid ≅
      (c.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj xb :=
    ea ≪≫ htorsorSlice ≪≫ hisoP ≪≫ ecToPull.symm
  let X0 : ((StackOver.twoFibreProduct a.classifying c.classifying).X.toSchPseudofunctor.obj
      ⟨op a.pair.quotient.left⟩) :=
    { fst := eaid, snd := xb, iso := isoAB }
  let yW : (schemeStack O.W.left).toSchPseudofunctor.obj ⟨op a.pair.quotient.left⟩ :=
    (((Over.Hom.left O.chart).app ⟨op a.pair.quotient.left⟩).toFunctor.obj X0)
  let tauL : a.pair.quotient.left ⟶ O.W.left := yW.down.as
  have htau_w : tauL ≫ O.W.hom = a.pair.quotient.hom := by
    have hstr := StackOver.Hom.str_app O.chart a.pair.quotient.left X0
    have hrep : (Rep O.W).str yW = tauL ≫ O.W.hom := rfl
    rw [← hrep, hstr]
    change (StackOver.ofAlgSpace (Over.mk
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map a.pair.quotient.hom))).str eaid =
        a.pair.quotient.hom
    rw [StackOver.ofAlgSpace_str]
    rfl
  let τ : a.pair.quotient ⟶ O.W := Over.homMk tauL htau_w
  have hτ : τ ≫ O.fst = 𝟙 a.pair.quotient := by
    apply Over.OverMorphism.ext
    change tauL ≫ O.fst.left = 𝟙 a.pair.quotient.left
    have hfst := congrArg (fun F =>
      ((F.app ⟨op a.pair.quotient.left⟩).toFunctor.obj X0)) O.chart_fst
    have hfst_as := congrArg (fun z : ULift (Discrete
      (a.pair.quotient.left ⟶ a.pair.quotient.left)) => z.down.as) hfst
    have hcomp_obj :
        ((Pseudofunctor.StrongTrans.vcomp (Over.Hom.left O.chart)
          (schemeStackMap (Over.Hom.left O.fst))).app
            ⟨op a.pair.quotient.left⟩).toFunctor.obj X0 =
          ((schemeStackMap (Over.Hom.left O.fst)).app
            ⟨op a.pair.quotient.left⟩).toFunctor.obj yW := by
      change ((((Over.Hom.left O.chart).app ⟨op a.pair.quotient.left⟩) ≫
        ((schemeStackMap (Over.Hom.left O.fst)).app
          ⟨op a.pair.quotient.left⟩)).toFunctor.obj X0) = _
      rw [Cat.Hom.comp_toFunctor, Functor.comp_obj]
    rw [hcomp_obj] at hfst_as
    have hyW_map : (((schemeStackMap (Over.Hom.left O.fst)).app
        ⟨op a.pair.quotient.left⟩).toFunctor.obj yW).down.as =
        tauL ≫ O.fst.left := by
      rcases yW with ⟨⟨u⟩⟩; rfl
    have hR_fst : (((Over.Hom.left (StackOver.twoFibreProductFst
        a.classifying c.classifying)).app ⟨op a.pair.quotient.left⟩).toFunctor.obj
          X0).down.as = 𝟙 a.pair.quotient.left := rfl
    rw [hyW_map, hR_fst] at hfst_as
    exact hfst_as
  have hτj : τ ≫ O.snd = j := by
    apply Over.OverMorphism.ext
    change tauL ≫ O.snd.left = j.left
    have hsnd := congrArg (fun F =>
      ((F.app ⟨op a.pair.quotient.left⟩).toFunctor.obj X0)) O.chart_snd
    have hsnd_as := congrArg (fun z : ULift (Discrete
      (a.pair.quotient.left ⟶ c.pair.quotient.left)) => z.down.as) hsnd
    have hcomp_obj :
        ((Pseudofunctor.StrongTrans.vcomp (Over.Hom.left O.chart)
          (schemeStackMap (Over.Hom.left O.snd))).app
            ⟨op a.pair.quotient.left⟩).toFunctor.obj X0 =
          ((schemeStackMap (Over.Hom.left O.snd)).app
            ⟨op a.pair.quotient.left⟩).toFunctor.obj yW := by
      change ((((Over.Hom.left O.chart).app ⟨op a.pair.quotient.left⟩) ≫
        ((schemeStackMap (Over.Hom.left O.snd)).app
          ⟨op a.pair.quotient.left⟩)).toFunctor.obj X0) = _
      rw [Cat.Hom.comp_toFunctor, Functor.comp_obj]
    rw [hcomp_obj] at hsnd_as
    have hyW_map : (((schemeStackMap (Over.Hom.left O.snd)).app
        ⟨op a.pair.quotient.left⟩).toFunctor.obj yW).down.as =
        tauL ≫ O.snd.left := by
      rcases yW with ⟨⟨u⟩⟩; rfl
    have hR_snd : (((Over.Hom.left (StackOver.twoFibreProductSnd
        a.classifying c.classifying)).app ⟨op a.pair.quotient.left⟩).toFunctor.obj
          X0).down.as = j.left := rfl
    rw [hyW_map, hR_snd] at hsnd_as
    exact hsnd_as
  exact ⟨τ, torsorHom, isoAB, hτ, hτj, rfl, rfl⟩

/-- Steps (2)–(3) for `exists_overlap_section`: given the overlap section `τ` and classifying-stack
isomorphism `isoAB` over `B_a`, construct the universal mixed-space point `y` over `Ya.left` and
the torsor isomorphism `yc_iso` turning `y` into `yc` such that the transfer `ψ` pulled back along
`τ` evaluates to `yrc(yc)`. -/
theorem overlap_section_transfer_point
    (yra : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)) (Rep ((Over.map a.pair.quotient.hom).obj Ya)))
    (yrc : StackOver.Hom (c.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)) (Rep ((Over.map c.pair.quotient.hom).obj Yc)))
    (hya : ∀ V, ((yra.left.app V).toFunctor).IsEquivalence)
    (hba : yra.left.vcomp (schemeStackMap Ya.hom) = (StackOver.twoFibreProductSnd (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action) a.classifying).left)
    (ψ : pullback Ya.hom O.fst.left ≅ pullback Yc.hom O.snd.left)
    (hψ : IsOverlapBundleTransfer X T ρ a c O Ya Yc yra yrc ψ)
    (j : a.pair.quotient ⟶ c.pair.quotient)
    (τ : a.pair.quotient ⟶ O.W) (hτ : τ ≫ O.fst = 𝟙 _)
    (isoAB : (a.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj
        (⟨⟨𝟙 a.pair.quotient.left⟩⟩ : (hB a.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op a.pair.quotient.left⟩) ≅
      (c.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj
        (⟨⟨j.left⟩⟩ : (hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op a.pair.quotient.left⟩))
    (hchart_X0 : (((Over.Hom.left O.chart).app ⟨op a.pair.quotient.left⟩).toFunctor.obj
      ({ fst := (⟨⟨𝟙 a.pair.quotient.left⟩⟩ : (hB a.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op a.pair.quotient.left⟩)
         snd := (⟨⟨j.left⟩⟩ : (hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op a.pair.quotient.left⟩)
         iso := isoAB } :
        (StackOver.twoFibreProduct a.classifying c.classifying).X.toSchPseudofunctor.obj
          ⟨op a.pair.quotient.left⟩)).down.as = τ.left) :
    let q := stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action
    ∃ (y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op Ya.left⟩)
      (yc_iso : ((Over.Hom.left q).app ⟨op Ya.left⟩).toFunctor.obj y.fst ≅
        ((Over.Hom.left c.classifying).app ⟨op Ya.left⟩).toFunctor.obj
          (⟨⟨Ya.hom ≫ j.left⟩⟩ : (hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op Ya.left⟩)),
      (((Over.Hom.left yra).app ⟨op Ya.left⟩).toFunctor.obj y).down.as = 𝟙 Ya.left ∧
      y.snd = (⟨⟨Ya.hom⟩⟩ : (hB a.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op Ya.left⟩) ∧
      pullback.lift (𝟙 Ya.left) (Ya.hom ≫ τ.left)
          (by rw [Category.assoc, ← Over.comp_left, hτ]; simp) ≫ ψ.hom ≫ pullback.fst _ _ =
        (((Over.Hom.left yrc).app ⟨op Ya.left⟩).toFunctor.obj
          ({ fst := y.fst
             snd := (⟨⟨Ya.hom ≫ j.left⟩⟩ : (hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op Ya.left⟩)
             iso := yc_iso } : (c.mixed q).X.toSchPseudofunctor.obj ⟨op Ya.left⟩)).down.as := by
  let G := GTor(r)
  let Z := schemeActionEquivariantChowStack T X.over ρ
  let q := stackActionQuotientForget G Z.stack Z.action
  let Fa := (hB a.pair.quotient.hom).toOver.left.toSchPseudofunctor
  let Fc := (hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor
  let eaid : Fa.obj ⟨op a.pair.quotient.left⟩ := ⟨⟨𝟙 a.pair.quotient.left⟩⟩
  let xb : Fc.obj ⟨op a.pair.quotient.left⟩ := ⟨⟨j.left⟩⟩
  let X0 : (StackOver.twoFibreProduct a.classifying c.classifying).X.toSchPseudofunctor.obj
      ⟨op a.pair.quotient.left⟩ :=
    { fst := eaid, snd := xb, iso := isoAB }
  have _ : ((Over.Hom.left yra).app ⟨op Ya.left⟩).toFunctor.IsEquivalence := hya ⟨op Ya.left⟩
  let y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op Ya.left⟩ :=
    ((Over.Hom.left yra).app ⟨op Ya.left⟩).toFunctor.objPreimage
      (⟨⟨𝟙 Ya.left⟩⟩ : (schemeStack Ya.left).toSchPseudofunctor.obj ⟨op Ya.left⟩)
  have hyra_y : (((Over.Hom.left yra).app ⟨op Ya.left⟩).toFunctor.obj y).down.as = 𝟙 Ya.left := by
    dsimp only [y]
    exact (((Over.Hom.left yra).app ⟨op Ya.left⟩).toFunctor.objObjPreimageIso
      (⟨⟨𝟙 Ya.left⟩⟩ : (schemeStack Ya.left).toSchPseudofunctor.obj ⟨op Ya.left⟩)).hom.eq
  have hyra_y_obj : ((Over.Hom.left yra).app ⟨op Ya.left⟩).toFunctor.obj y =
      (⟨⟨𝟙 Ya.left⟩⟩ : (schemeStack Ya.left).toSchPseudofunctor.obj ⟨op Ya.left⟩) := by
    cases hobj : ((Over.Hom.left yra).app ⟨op Ya.left⟩).toFunctor.obj y with
    | up d =>
      cases d with
      | mk u =>
        simp only [hobj] at hyra_y
        subst hyra_y
        rfl
  have hy_snd_obj : y.snd = (⟨⟨Ya.hom⟩⟩ : Fa.obj ⟨op Ya.left⟩) := by
    have hba_eval := congrArg (fun F =>
      ((F.app ⟨op Ya.left⟩).toFunctor.obj y)) hba
    have hcomp : ((Pseudofunctor.StrongTrans.vcomp (Over.Hom.left yra)
        (schemeStackMap Ya.hom)).app ⟨op Ya.left⟩).toFunctor.obj y =
        ((schemeStackMap Ya.hom).app ⟨op Ya.left⟩).toFunctor.obj
          (((Over.Hom.left yra).app ⟨op Ya.left⟩).toFunctor.obj y) := by
      change (((Over.Hom.left yra).app ⟨op Ya.left⟩) ≫
        (schemeStackMap Ya.hom).app ⟨op Ya.left⟩).toFunctor.obj y = _
      rw [Cat.Hom.comp_toFunctor, Functor.comp_obj]
    rw [hcomp, hyra_y_obj] at hba_eval
    have hL : ((schemeStackMap Ya.hom).app ⟨op Ya.left⟩).toFunctor.obj
        (⟨⟨𝟙 Ya.left⟩⟩ : (schemeStack Ya.left).toSchPseudofunctor.obj ⟨op Ya.left⟩) =
        (⟨⟨Ya.hom⟩⟩ : (schemeStack a.pair.quotient.left).toSchPseudofunctor.obj
          ⟨op Ya.left⟩) := by
      change ULift.up (Discrete.mk (𝟙 Ya.left ≫ Ya.hom)) = ULift.up (Discrete.mk Ya.hom)
      rw [Category.id_comp]
    have hR : ((Over.Hom.left (StackOver.twoFibreProductSnd q a.classifying)).app
        ⟨op Ya.left⟩).toFunctor.obj y = y.snd := rfl
    rw [hL, hR] at hba_eval
    exact hba_eval.symm
  let gop : (⟨op a.pair.quotient.left⟩ : LocallyDiscrete Schemeᵒᵖ) ⟶ ⟨op Ya.left⟩ :=
    Ya.hom.op.toLoc
  have hFa_map_eaid : (Fa.map gop).toFunctor.obj eaid =
      (⟨⟨Ya.hom⟩⟩ : Fa.obj ⟨op Ya.left⟩) := by
    change ((Pseudofunctor.ofPresheaf (yoneda.obj a.pair.quotient.left)).map gop).toFunctor.obj
      (show ULift (Discrete (a.pair.quotient.left ⟶ a.pair.quotient.left)) from
        ⟨⟨𝟙 a.pair.quotient.left⟩⟩) =
      (⟨⟨Ya.hom⟩⟩ : (schemeStack a.pair.quotient.left).toSchPseudofunctor.obj ⟨op Ya.left⟩)
    rw [Pseudofunctor.ofPresheaf_map_obj]
    rfl
  have hFc_map_xb : (Fc.map gop).toFunctor.obj xb =
      (⟨⟨Ya.hom ≫ j.left⟩⟩ : Fc.obj ⟨op Ya.left⟩) := by
    change ((Pseudofunctor.ofPresheaf (yoneda.obj c.pair.quotient.left)).map gop).toFunctor.obj
      (show ULift (Discrete (a.pair.quotient.left ⟶ c.pair.quotient.left)) from
        ⟨⟨j.left⟩⟩) =
      (⟨⟨Ya.hom ≫ j.left⟩⟩ : (schemeStack c.pair.quotient.left).toSchPseudofunctor.obj ⟨op Ya.left⟩)
    rw [Pseudofunctor.ofPresheaf_map_obj]
    rfl
  let nat_a_app : (a.classifying.left.app ⟨op Ya.left⟩).toFunctor.obj ((Fa.map gop).toFunctor.obj eaid) ≅
      ((((quotientStackOver G.X (Over.mk (𝟙 S))).toOver.left.toSchPseudofunctor).map gop).toFunctor.obj
        ((a.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj eaid)) :=
    (Cat.Hom.toNatIso (a.classifying.left.naturality gop)).app eaid
  let nat_c_app : (c.classifying.left.app ⟨op Ya.left⟩).toFunctor.obj ((Fc.map gop).toFunctor.obj xb) ≅
      ((((quotientStackOver G.X (Over.mk (𝟙 S))).toOver.left.toSchPseudofunctor).map gop).toFunctor.obj
        ((c.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj xb)) :=
    (Cat.Hom.toNatIso (c.classifying.left.naturality gop)).app xb
  let a_iso : (a.classifying.left.app ⟨op Ya.left⟩).toFunctor.obj (⟨⟨Ya.hom⟩⟩ : Fa.obj ⟨op Ya.left⟩) ≅
      ((((quotientStackOver G.X (Over.mk (𝟙 S))).toOver.left.toSchPseudofunctor).map gop).toFunctor.obj
        ((a.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj eaid)) :=
    eqToIso (congrArg (fun z => (a.classifying.left.app ⟨op Ya.left⟩).toFunctor.obj z)
      hFa_map_eaid.symm) ≪≫ nat_a_app
  let c_iso : (c.classifying.left.app ⟨op Ya.left⟩).toFunctor.obj (⟨⟨Ya.hom ≫ j.left⟩⟩ : Fc.obj ⟨op Ya.left⟩) ≅
      ((((quotientStackOver G.X (Over.mk (𝟙 S))).toOver.left.toSchPseudofunctor).map gop).toFunctor.obj
        ((c.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj xb)) :=
    eqToIso (congrArg (fun z => (c.classifying.left.app ⟨op Ya.left⟩).toFunctor.obj z)
      hFc_map_xb.symm) ≪≫ nat_c_app
  let isoAB_map :
      ((((quotientStackOver G.X (Over.mk (𝟙 S))).toOver.left.toSchPseudofunctor).map gop).toFunctor.obj
        ((a.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj eaid)) ≅
      ((((quotientStackOver G.X (Over.mk (𝟙 S))).toOver.left.toSchPseudofunctor).map gop).toFunctor.obj
        ((c.classifying.left.app ⟨op a.pair.quotient.left⟩).toFunctor.obj xb)) :=
    ((((quotientStackOver G.X (Over.mk (𝟙 S))).toOver.left.toSchPseudofunctor).map gop).toFunctor).mapIso isoAB
  let isoY : (a.classifying.left.app ⟨op Ya.left⟩).toFunctor.obj (⟨⟨Ya.hom⟩⟩ : Fa.obj ⟨op Ya.left⟩) ≅
      (c.classifying.left.app ⟨op Ya.left⟩).toFunctor.obj (⟨⟨Ya.hom ≫ j.left⟩⟩ : Fc.obj ⟨op Ya.left⟩) :=
    a_iso ≪≫ isoAB_map ≪≫ c_iso.symm
  let yc_iso : ((Over.Hom.left q).app ⟨op Ya.left⟩).toFunctor.obj y.fst ≅
      ((Over.Hom.left c.classifying).app ⟨op Ya.left⟩).toFunctor.obj
        (⟨⟨Ya.hom ≫ j.left⟩⟩ : Fc.obj ⟨op Ya.left⟩) :=
    y.iso ≪≫ eqToIso (congrArg (fun z =>
      (a.classifying.left.app ⟨op Ya.left⟩).toFunctor.obj z) hy_snd_obj) ≪≫ isoY
  let yc : (c.mixed q).X.toSchPseudofunctor.obj ⟨op Ya.left⟩ :=
    { fst := y.fst, snd := (⟨⟨Ya.hom ≫ j.left⟩⟩ : Fc.obj ⟨op Ya.left⟩), iso := yc_iso }
  let y_common : (a.common c q).X.toSchPseudofunctor.obj ⟨op Ya.left⟩ :=
    { fst := y, snd := yc, iso := Iso.refl y.fst }
  let p0 : Ya.left ⟶ pullback Ya.hom (Over.Hom.left O.fst) :=
    pullback.lift (𝟙 Ya.left) (Ya.hom ≫ τ.left) (by
      rw [Category.assoc, ← Over.comp_left, hτ]; simp)
  have hC1 : p0 ≫ pullback.fst Ya.hom (Over.Hom.left O.fst) =
      ((((Over.Hom.left (a.commonFst c q)).vcomp (Over.Hom.left yra)).app
        ⟨op Ya.left⟩).toFunctor.obj y_common).down.as := by
    rw [pullback.lift_fst]
    have hcomp : ((Pseudofunctor.StrongTrans.vcomp (Over.Hom.left (a.commonFst c q))
        (Over.Hom.left yra)).app ⟨op Ya.left⟩).toFunctor.obj y_common =
        ((Over.Hom.left yra).app ⟨op Ya.left⟩).toFunctor.obj y := by
      change (((Over.Hom.left (a.commonFst c q)).app ⟨op Ya.left⟩) ≫
        ((Over.Hom.left yra).app ⟨op Ya.left⟩)).toFunctor.obj y_common = _
      rw [Cat.Hom.comp_toFunctor, Functor.comp_obj]
      rfl
    rw [hcomp]
    exact hyra_y.symm
  have hcto_eq :
      ((Over.Hom.left (a.commonToOverlap c q)).app ⟨op Ya.left⟩).toFunctor.obj y_common =
        (((TauCeti.Stack.twoFiberProduct a.classifying.left c.classifying.left).map
          gop).toFunctor.obj X0) := by
    have hleft := congrArg (fun F =>
      ((F.app ⟨op Ya.left⟩).toFunctor.obj y_common)) (a.commonToOverlap_left c q)
    rw [hleft]
    let z1 : CategoricalPullback
        (((Over.Hom.left a.classifying).app ⟨op Ya.left⟩).toFunctor)
        (((Over.Hom.left c.classifying).app ⟨op Ya.left⟩).toFunctor) :=
      ((twoFibreProductLift (Over.Hom.left a.classifying) (Over.Hom.left c.classifying)
        ((Over.Hom.left (a.commonFst c q)).vcomp
          (Over.Hom.left (StackOver.twoFibreProductSnd q a.classifying)))
        ((Over.Hom.left (a.commonSnd c q)).vcomp
          (Over.Hom.left (StackOver.twoFibreProductSnd q c.classifying)))
        (overlapBaseCell (Over.Hom.left q) (Over.Hom.left a.classifying)
          (Over.Hom.left c.classifying))).app
            ⟨op Ya.left⟩).toFunctor.obj y_common
    let z2 : CategoricalPullback
        (((Over.Hom.left a.classifying).app ⟨op Ya.left⟩).toFunctor)
        (((Over.Hom.left c.classifying).app ⟨op Ya.left⟩).toFunctor) :=
      ((TauCeti.Stack.twoFiberProduct (Over.Hom.left a.classifying)
        (Over.Hom.left c.classifying)).map gop).toFunctor.obj X0
    change z1 = z2
    have h1 : z1.fst = z2.fst := by
      dsimp only [z1, z2]
      rw [twoFibreProductLift_app_obj_fst, TauCeti.Stack.twoFiberProduct.map_obj_fst',
        hFa_map_eaid]
      change ((((Over.Hom.left (a.commonFst c q)).app ⟨op Ya.left⟩) ≫
        ((Over.Hom.left (StackOver.twoFibreProductSnd q a.classifying)).app
          ⟨op Ya.left⟩)).toFunctor.obj y_common) =
        (⟨⟨Ya.hom⟩⟩ : Fa.obj ⟨op Ya.left⟩)
      rw [Cat.Hom.comp_toFunctor, Functor.comp_obj]
      exact hy_snd_obj
    have h2 : z1.snd = z2.snd := by
      dsimp only [z1, z2]
      rw [twoFibreProductLift_app_obj_snd, TauCeti.Stack.twoFiberProduct.map_obj_snd',
        hFc_map_xb]
      change ((((Over.Hom.left (a.commonSnd c q)).app ⟨op Ya.left⟩) ≫
        ((Over.Hom.left (StackOver.twoFibreProductSnd q c.classifying)).app
          ⟨op Ya.left⟩)).toFunctor.obj y_common) =
        (⟨⟨Ya.hom ≫ j.left⟩⟩ : Fc.obj ⟨op Ya.left⟩)
      rw [Cat.Hom.comp_toFunctor, Functor.comp_obj]
      rfl
    let exprA :=
      (((Over.Hom.left (a.commonFst c q)).vcomp
        (Over.Hom.left (StackOver.twoFibreProductSnd q a.classifying))).app
          ⟨op Ya.left⟩).toFunctor.obj y_common
    let exprB :=
      (((Over.Hom.left (a.commonSnd c q)).vcomp
        (Over.Hom.left (StackOver.twoFibreProductSnd q c.classifying))).app
          ⟨op Ya.left⟩).toFunctor.obj y_common
    let e1 := TauCeti.Stack.twoFiberProduct.liftIso (Over.Hom.left a.classifying)
      (Over.Hom.left c.classifying)
      ((Over.Hom.left (a.commonFst c q)).vcomp
        (Over.Hom.left (StackOver.twoFibreProductSnd q a.classifying)))
      ((Over.Hom.left (a.commonSnd c q)).vcomp
        (Over.Hom.left (StackOver.twoFibreProductSnd q c.classifying)))
      (overlapBaseCell (Over.Hom.left q) (Over.Hom.left a.classifying)
        (Over.Hom.left c.classifying))
      ⟨op Ya.left⟩ y_common
    let e2 := TauCeti.Stack.twoFiberProduct.mapIso (Over.Hom.left a.classifying)
      (Over.Hom.left c.classifying) Ya.hom.op X0
    have hz1 : z1 = CategoricalPullback.mk exprA exprB e1 := rfl
    have hz2 : z2 = CategoricalPullback.mk
        ((Fa.map gop).toFunctor.obj eaid) ((Fc.map gop).toFunctor.obj xb) e2 := rfl
    rw [hz1, hz2, CategoricalPullback.mk.injEq]
    refine ⟨h1, h2, ?_⟩
    have hF : ((Over.Hom.left a.classifying).app ⟨op Ya.left⟩).toFunctor.obj exprA =
        ((Over.Hom.left a.classifying).app ⟨op Ya.left⟩).toFunctor.obj
          ((Fa.map gop).toFunctor.obj eaid) :=
      congrArg (fun x => ((Over.Hom.left a.classifying).app ⟨op Ya.left⟩).toFunctor.obj x) h1
    have hG : ((Over.Hom.left c.classifying).app ⟨op Ya.left⟩).toFunctor.obj exprB =
        ((Over.Hom.left c.classifying).app ⟨op Ya.left⟩).toFunctor.obj
          ((Fc.map gop).toFunctor.obj xb) :=
      congrArg (fun x => ((Over.Hom.left c.classifying).app ⟨op Ya.left⟩).toFunctor.obj x) h2
    have iso_heq_of_hom_heq : ∀ {C : Type _} [Category C] {X1 X2 Y1 Y2 : C}
        (hX : X1 = X2) (hY : Y1 = Y2) (i1 : X1 ≅ Y1) (i2 : X2 ≅ Y2),
        HEq i1.hom i2.hom → HEq i1 i2 := by
      intro C _ X1 X2 Y1 Y2 hX hY i1 i2 hh
      subst hX; subst hY
      exact heq_of_eq (Iso.ext (eq_of_heq hh))
    have hom_heq_of_eq : ∀ {C : Type _} [Category C] {X1 X2 Y1 Y2 : C}
        (hX : X1 = X2) (hY : Y1 = Y2) (f1 : X1 ⟶ Y1) (f2 : X2 ⟶ Y2),
        (eqToHom hX.symm ≫ f1 ≫ eqToHom hY) = f2 → HEq f1 f2 := by
      intro C _ X1 X2 Y1 Y2 hX hY f1 f2 hh
      subst hX; subst hY
      simpa using heq_of_eq hh
    have hh : HEq e1.hom e2.hom := by
      have he1 : e1.hom =
          y.iso.inv ≫ (q.left.app ⟨op Ya.left⟩).toFunctor.map (𝟙 y.fst) ≫ yc.iso.hom := by
        dsimp only [e1]
        rw [TauCeti.Stack.twoFiberProduct.liftIso_hom]
        exact overlap_section_baseCell_hom_app q.left a.classifying.left c.classifying.left
          ⟨op Ya.left⟩ y_common
      apply hom_heq_of_eq hF hG
      rw [he1, CategoryTheory.Functor.map_id, Category.id_comp,
        TauCeti.Stack.twoFiberProduct.mapIso_hom]
      dsimp only [yc, yc_iso, isoY, a_iso, c_iso, nat_a_app, nat_c_app, isoAB_map, X0, gop, G]
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, eqToIso.hom, eqToIso.inv,
        Iso.app_hom, Iso.app_inv, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
        Functor.mapIso_hom, Category.assoc]
      rw [Iso.inv_hom_id_assoc, eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact iso_heq_of_hom_heq hF hG e1 e2 hh
  have hC2 : p0 ≫ pullback.snd Ya.hom (Over.Hom.left O.fst) =
      ((((Over.Hom.left (a.commonToOverlap c q)).vcomp (Over.Hom.left O.chart)).app
        ⟨op Ya.left⟩).toFunctor.obj y_common).down.as := by
    rw [pullback.lift_snd]
    have hcomp : ((Pseudofunctor.StrongTrans.vcomp (Over.Hom.left (a.commonToOverlap c q))
        (Over.Hom.left O.chart)).app ⟨op Ya.left⟩).toFunctor.obj y_common =
        ((Over.Hom.left O.chart).app ⟨op Ya.left⟩).toFunctor.obj
          (((Over.Hom.left (a.commonToOverlap c q)).app ⟨op Ya.left⟩).toFunctor.obj y_common) := by
      change (((Over.Hom.left (a.commonToOverlap c q)).app ⟨op Ya.left⟩) ≫
        ((Over.Hom.left O.chart).app ⟨op Ya.left⟩)).toFunctor.obj y_common = _
      rw [Cat.Hom.comp_toFunctor, Functor.comp_obj]
    rw [hcomp, hcto_eq]
    have hchart_nat := ((Over.Hom.left O.chart).naturality gop).hom.toNatTrans.app X0 |>.eq
    change (((Over.Hom.left O.chart).app ⟨op Ya.left⟩).toFunctor.obj
      (((TauCeti.Stack.twoFiberProduct a.classifying.left c.classifying.left).map gop).toFunctor.obj
        X0)).down.as = Ya.hom ≫ (((Over.Hom.left O.chart).app ⟨op a.pair.quotient.left⟩).toFunctor.obj X0).down.as at hchart_nat
    rw [hchart_X0] at hchart_nat
    exact hchart_nat.symm
  have hψ_at := (isOverlapBundleTransfer_iff.mp hψ).2 Ya.left y_common p0 hC1 hC2
  have hψ_y : p0 ≫ ψ.hom ≫ pullback.fst Yc.hom (Over.Hom.left O.snd) =
      (((Over.Hom.left yrc).app ⟨op Ya.left⟩).toFunctor.obj yc).down.as := by
    rw [hψ_at]
    have hcomp : ((Pseudofunctor.StrongTrans.vcomp (Over.Hom.left (a.commonSnd c q))
        (Over.Hom.left yrc)).app ⟨op Ya.left⟩).toFunctor.obj y_common =
        ((Over.Hom.left yrc).app ⟨op Ya.left⟩).toFunctor.obj yc := by
      change (((Over.Hom.left (a.commonSnd c q)).app ⟨op Ya.left⟩) ≫
        ((Over.Hom.left yrc).app ⟨op Ya.left⟩)).toFunctor.obj y_common = _
      rw [Cat.Hom.comp_toFunctor, Functor.comp_obj]
      rfl
    rw [hcomp]
  exact ⟨y, yc_iso, hyra_y, hy_snd_obj, hψ_y⟩

/-- Step (4a) for `exists_overlap_section`: extract the constant torus gauge `g : 1 ⟶ G`
comparing the two quotient-chart torsor maps on the integral proper scheme `Ya`. -/
theorem overlap_section_const_gauge
    (yra : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)) (Rep ((Over.map a.pair.quotient.hom).obj Ya)))
    [AlgebraicGeometry.IsIntegral Ya.left] [IsProper ((Over.map a.pair.quotient.hom).obj Ya).hom]
    (j : a.pair.quotient ⟶ c.pair.quotient)
    (torsorHom : a.pair.torsorObject ⟶ QuotientStack.pullbackObj j c.pair.torsorObject)
    (y : (a.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).X.toSchPseudofunctor.obj ⟨op Ya.left⟩)
    (hyra_y : (((Over.Hom.left yra).app ⟨op Ya.left⟩).toFunctor.obj y).down.as = 𝟙 Ya.left)
    (hy_snd_obj : y.snd = (⟨⟨Ya.hom⟩⟩ : (hB a.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op Ya.left⟩))
    (yc_iso : ((Over.Hom.left (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).app ⟨op Ya.left⟩).toFunctor.obj y.fst ≅
      ((Over.Hom.left c.classifying).app ⟨op Ya.left⟩).toFunctor.obj
        (⟨⟨Ya.hom ≫ j.left⟩⟩ : (hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op Ya.left⟩)) :
    let G := GTor(r)
    let Z := schemeActionEquivariantChowStack T X.over ρ
    let q := stackActionQuotientForget G Z.stack Z.action
    let P_pres := stackActionQuotientSlicePresentation G Z.stack Z.action
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let Ra := (map (a.toQuotient q).left ⋙ sliceExtensionTotalComparison P_pres.1 ⋙ P_pres.2.val.functor) ⋙
      Pseudofunctor.CoGrothendieck.forget _
    let Rc := (map (c.toQuotient q).left ⋙ sliceExtensionTotalComparison P_pres.1 ⋙ P_pres.2.val.functor) ⋙
      Pseudofunctor.CoGrothendieck.forget _
    let ta : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let tc : H.CoGrothendieck := ⟨c.pair.quotient, c.pair.torsorObject⟩
    let E_fun := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let y_obj : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck := ⟨Ya.left, y⟩
    let yc_obj : (c.mixed q).X.toSchPseudofunctor.CoGrothendieck :=
      ⟨Ya.left, { fst := y.fst
                  snd := (⟨⟨Ya.hom ≫ j.left⟩⟩ : (hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op Ya.left⟩)
                  iso := yc_iso }⟩
    let ij_hom : ta ⟶ tc := ⟨j, torsorHom⟩
    let Uc : Over S := E_fun.obj tc
    let _ : ModObj G.X Uc := tc.fiber.act
    ∀ (ρa : Ra ⟶ (Functor.const _).obj ta)
      (ρc : Rc ⟶ (Functor.const _).obj tc),
      (totalProj H).IsHomLift (show Ya.left ⟶ a.pair.quotient.left from y.snd.down.as) (ρa.app y_obj) →
      (totalProj H).IsHomLift (show Ya.left ⟶ c.pair.quotient.left from yc_obj.fiber.snd.down.as) (ρc.app yc_obj) →
      (ρa.app y_obj ≫ ij_hom).base = (ρc.app yc_obj).base ∧
      ∃ g : 𝟙_ (Over S) ⟶ G.X,
        ((Ra.obj y_obj).fiber.π ≫ toUnit (Ra.obj y_obj).base ≫ g : E_fun.obj (Ra.obj y_obj) ⟶ G.X) •
          (E_fun.map (ρc.app yc_obj) : E_fun.obj (Ra.obj y_obj) ⟶ Uc) =
        (E_fun.map (ρa.app y_obj ≫ ij_hom) : E_fun.obj (Ra.obj y_obj) ⟶ Uc) := by
  intro G Z q P_pres H Ra Rc ta tc E_fun y_obj yc_obj ij_hom Uc _ ρa ρc hlifta hliftc
  let cFa := map (a.toQuotient q).left
  let r_y : H.CoGrothendieck := Ra.obj y_obj
  let ρ₁ : r_y ⟶ tc := ρa.app y_obj ≫ ij_hom
  let ρ₂ : r_y ⟶ tc := ρc.app yc_obj
  have hρ_base_eq : ρ₁.base = ρ₂.base := by
    apply Over.OverMorphism.ext
    have h1 := @CategoryTheory.IsHomLift.fac' _ _ _ _ (totalProj H) _ _ _ _
      (show Ya.left ⟶ a.pair.quotient.left from y.snd.down.as) (ρa.app y_obj) hlifta
    have h2 := @CategoryTheory.IsHomLift.fac' _ _ _ _ (totalProj H) _ _ _ _
      (show Ya.left ⟶ c.pair.quotient.left from yc_obj.fiber.snd.down.as) (ρc.app yc_obj) hliftc
    change (ρa.app y_obj).base.left = _ at h1
    change (ρc.app yc_obj).base.left = _ at h2
    have hysnd : y.snd.down.as = Ya.hom := congrArg (fun z => z.down.as) hy_snd_obj
    change (ρa.app y_obj).base.left ≫ j.left = (ρc.app yc_obj).base.left
    rw [h1, h2]
    simp only [eqToHom_refl, Category.comp_id, Category.assoc]
    exact congrArg (eqToHom _ ≫ ·) (congrArg (· ≫ j.left) hysnd)
  obtain ⟨g_y, hg_y⟩ := torsor_hom_pair_gauge_of_same_base G ρ₁ ρ₂ hρ_base_eq
  let χ_y : r_y.base.left ≅ Ya.left :=
    (actionQuotientUnderlyingTestMarking G Z.stack Z.action).val.app (cFa.obj y_obj)
  have hr_y_hom : r_y.base.hom = χ_y.hom ≫ ((Over.map a.pair.quotient.hom).obj Ya).hom := by
    have hbase : r_y.base.hom =
        χ_y.hom ≫ (stackActionQuotient G Z.stack Z.action).str (cFa.obj y_obj).fiber := by
      let z := cFa.obj y_obj
      change r_y.base.hom =
        (actionQuotientUnderlyingTestMarking G Z.stack Z.action).val.hom.app z ≫
          (stackActionQuotient G Z.stack Z.action).str z.fiber
      rw [(actionQuotientUnderlyingTestMarking G Z.stack Z.action).property z]
      have hOV : r_y.base = ((sliceExtensionTotalComparison P_pres.1).obj z).base :=
        Functor.congr_obj P_pres.2.property ((sliceExtensionTotalComparison P_pres.1).obj z)
      have hOver : ∀ {A₁ A₂ : Over S} (h : A₁ = A₂),
          A₁.hom = eqToHom (congrArg Over.left h) ≫ A₂.hom := by
        rintro A₁ _ rfl; simp
      have h1 := hOver hOV
      have h2 : ((sliceExtensionTotalComparison P_pres.1).obj z).base.hom =
          eqToHom z.fiber.2 ≫ (stackActionQuotient G Z.stack Z.action).str z.fiber := by
        rcases z with ⟨T0, ⟨⟨B0, fib0⟩, hB0⟩⟩
        change B0.left = T0 at hB0
        subst hB0
        rw [eqToHom_refl, Category.id_comp]
        rfl
      rw [h1, h2, ← Category.assoc, eqToHom_trans]
    have hstr1 : (stackActionQuotient G Z.stack Z.action).str (cFa.obj y_obj).fiber =
        (a.mixed q).str y :=
      (a.toQuotient q).str_app Ya.left y
    have hstr2 : (a.mixed q).str y = ((Over.map a.pair.quotient.hom).obj Ya).hom := by
      have h := yra.str_app Ya.left y
      change ((yra.left.app ⟨op Ya.left⟩).toFunctor.obj y).down.as ≫
          ((Over.map a.pair.quotient.hom).obj Ya).hom = (a.mixed q).str y at h
      rw [hyra_y, Category.id_comp] at h
      exact h.symm
    exact hbase.trans (congrArg (χ_y.hom ≫ ·) (hstr1.trans hstr2))
  let gY : Ya.left ⟶ G.X.left := χ_y.inv ≫ g_y.left
  have hgY_w : gY ≫ G.X.hom = ((Over.map a.pair.quotient.hom).obj Ya).hom := by
    dsimp only [gY]
    rw [Category.assoc, g_y.w, hr_y_hom, ← Category.assoc, χ_y.inv_hom_id, Category.id_comp]
  have _ : AlgebraicGeometry.IsIntegral ((Over.map a.pair.quotient.hom).obj Ya).left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral Ya.left)
  have _ : IsAffine G.X.left :=
    inferInstanceAs (IsAffine (TauCeti.DiagonalizableGroup.groupScheme ℂ
      (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin r)))).X.left)
  obtain ⟨cSpec, hcSpec, _⟩ := hom_spec_factors_through_spec_complex
    ((Over.map a.pair.quotient.hom).obj Ya).hom (gY ≫ G.X.left.toSpecΓ)
  let gScheme : S ⟶ G.X.left := cSpec ≫ inv G.X.left.toSpecΓ
  have hg_const_scheme : ((Over.map a.pair.quotient.hom).obj Ya).hom ≫ gScheme = gY := by
    dsimp only [gScheme]
    rw [← Category.assoc, hcSpec, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hg_w : gScheme ≫ G.X.hom = 𝟙 S := by
    have hcomp : ((Over.map a.pair.quotient.hom).obj Ya).hom ≫ (gScheme ≫ G.X.hom) =
        ((Over.map a.pair.quotient.hom).obj Ya).hom := by
      rw [← Category.assoc, hg_const_scheme, hgY_w]
    obtain ⟨_, _, hu_uniq⟩ := hom_spec_factors_through_spec_complex
      ((Over.map a.pair.quotient.hom).obj Ya).hom ((Over.map a.pair.quotient.hom).obj Ya).hom
    exact (hu_uniq (gScheme ≫ G.X.hom) hcomp).trans (hu_uniq (𝟙 S) (Category.comp_id _)).symm
  let g : 𝟙_ (Over S) ⟶ G.X := Over.homMk gScheme hg_w
  have hg_y_const : g_y = toUnit r_y.base ≫ g := by
    apply Over.OverMorphism.ext
    change g_y.left = r_y.base.hom ≫ gScheme
    rw [hr_y_hom, Category.assoc, hg_const_scheme]
    dsimp only [gY]
    rw [← Category.assoc, χ_y.hom_inv_id, Category.id_comp]
  refine ⟨hρ_base_eq, g, ?_⟩
  rw [← hg_y_const]
  exact hg_y

/-- Step (4b) for `exists_overlap_section`: pull the constant torus gauge `g : 1 ⟶ G`
along `covera.left` from `Ya.left` to `(E_a ⊗ X).left`. -/
theorem overlap_section_pullback_gauge
    (covera : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Ya)
    (yra : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)) (Rep ((Over.map a.pair.quotient.hom).obj Ya)))
    [AlgebraicGeometry.IsIntegral Ya.left] [IsProper ((Over.map a.pair.quotient.hom).obj Ya).hom]
    (i : a.pair.torsorObject.E ⟶ c.pair.torsorObject.E) (j : a.pair.quotient ⟶ c.pair.quotient)
    (hj : a.pair.torsorObject.π ≫ j = i ≫ c.pair.torsorObject.π)
    (torsorHom : a.pair.torsorObject ⟶ QuotientStack.pullbackObj j c.pair.torsorObject)
    (htorsorHom_u : torsorHom.u = pullback.lift i a.pair.torsorObject.π hj.symm)
    (y : (a.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).X.toSchPseudofunctor.obj ⟨op Ya.left⟩)
    (hyra_y : (((Over.Hom.left yra).app ⟨op Ya.left⟩).toFunctor.obj y).down.as = 𝟙 Ya.left)
    (hy_snd_obj : y.snd = (⟨⟨Ya.hom⟩⟩ : (hB a.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op Ya.left⟩))
    (yc_iso : ((Over.Hom.left (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).app ⟨op Ya.left⟩).toFunctor.obj y.fst ≅
      ((Over.Hom.left c.classifying).app ⟨op Ya.left⟩).toFunctor.obj
        (⟨⟨Ya.hom ≫ j.left⟩⟩ : (hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op Ya.left⟩)) :
    let G := GTor(r)
    let Z := schemeActionEquivariantChowStack T X.over ρ
    let q := stackActionQuotientForget G Z.stack Z.action
    let P_pres := stackActionQuotientSlicePresentation G Z.stack Z.action
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let Ra := (map (a.toQuotient q).left ⋙ sliceExtensionTotalComparison P_pres.1 ⋙ P_pres.2.val.functor) ⋙
      Pseudofunctor.CoGrothendieck.forget _
    let Rc := (map (c.toQuotient q).left ⋙ sliceExtensionTotalComparison P_pres.1 ⋙ P_pres.2.val.functor) ⋙
      Pseudofunctor.CoGrothendieck.forget _
    let ta : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let tc : H.CoGrothendieck := ⟨c.pair.quotient, c.pair.torsorObject⟩
    let E_fun := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let V : Scheme.{0} := (a.pair.torsorObject.E ⊗ X.over).left
    let yc : (c.mixed q).X.toSchPseudofunctor.obj ⟨op Ya.left⟩ :=
      { fst := y.fst
        snd := (⟨⟨Ya.hom ≫ j.left⟩⟩ : (hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op Ya.left⟩)
        iso := yc_iso }
    let y_obj : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck := ⟨Ya.left, y⟩
    let yc_obj : (c.mixed q).X.toSchPseudofunctor.CoGrothendieck := ⟨Ya.left, yc⟩
    let y_cov_obj : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck :=
      ⟨V, ((a.mixed q).X.toSchPseudofunctor.map covera.left.op.toLoc).toFunctor.obj y⟩
    let yc_cov_obj : (c.mixed q).X.toSchPseudofunctor.CoGrothendieck :=
      ⟨V, ((c.mixed q).X.toSchPseudofunctor.map covera.left.op.toLoc).toFunctor.obj yc⟩
    let r_cov : H.CoGrothendieck := Ra.obj y_cov_obj
    let Uc : Over S := E_fun.obj tc
    let _ : ModObj G.X Uc := tc.fiber.act
    ∀ (ρa : Ra ⟶ (Functor.const _).obj ta)
      (ρc : Rc ⟶ (Functor.const _).obj tc),
      (totalProj H).IsHomLift (show Ya.left ⟶ a.pair.quotient.left from y.snd.down.as) (ρa.app y_obj) →
      (totalProj H).IsHomLift (show Ya.left ⟶ c.pair.quotient.left from yc.snd.down.as) (ρc.app yc_obj) →
      ∃ g : 𝟙_ (Over S) ⟶ G.X,
        (ρc.app yc_cov_obj).base = (ρa.app y_cov_obj).base ≫ j ∧
        (r_cov.fiber.π ≫ toUnit r_cov.base ≫ g : E_fun.obj r_cov ⟶ G.X) •
          (E_fun.map (ρc.app yc_cov_obj) : E_fun.obj r_cov ⟶ Uc) =
        (E_fun.map (ρa.app y_cov_obj) ≫ i : E_fun.obj r_cov ⟶ Uc) := by
  intro G Z q P_pres H Ra Rc ta tc E_fun V yc y_obj yc_obj y_cov_obj yc_cov_obj r_cov Uc _
    ρa ρc hlifta hliftc
  let cFa := map (a.toQuotient q).left
  let cFc := map (c.toQuotient q).left
  let ij_hom : ta ⟶ tc := ⟨j, torsorHom⟩
  have hE_ij : E_fun.map ij_hom = i := by
    change ((torsorTotalSpace G).map ij_hom).hom = i
    rw [torsorTotalSpace_map_hom]
    change torsorHom.u ≫ pullback.fst c.pair.torsorObject.π j = i
    rw [htorsorHom_u]
    exact pullback.lift_fst i a.pair.torsorObject.π hj.symm
  let α_a : y_cov_obj ⟶ y_obj := ⟨covera.left, 𝟙 y_cov_obj.fiber⟩
  let α_c : yc_cov_obj ⟶ yc_obj := ⟨covera.left, 𝟙 yc_cov_obj.fiber⟩
  have hcF_map_eq : cFa.map α_a = cFc.map α_c := rfl
  let r_y : H.CoGrothendieck := Ra.obj y_obj
  let ρ₁ : r_y ⟶ tc := ρa.app y_obj ≫ ij_hom
  let ρ₂ : r_y ⟶ tc := ρc.app yc_obj
  obtain ⟨hρ_base_eq, g, hg_y⟩ :=
    overlap_section_const_gauge X T ρ a c Ya yra j torsorHom y hyra_y hy_snd_obj yc_iso
      ρa ρc hlifta hliftc
  let m : r_cov ⟶ r_y := Ra.map α_a
  have hm_eq_c : Rc.map α_c = m := congrArg
    (sliceExtensionTotalComparison P_pres.1 ⋙ P_pres.2.val.functor ⋙
      Pseudofunctor.CoGrothendieck.forget _).map hcF_map_eq.symm
  have const_nat_of_eq : ∀ {C D : Type _} [Category C] [Category D]
      {R : C ⥤ D} {t : D} (f_nat : R ⟶ (Functor.const C).obj t)
      {x' x : C} (α : x' ⟶ x) (m' : R.obj x' ⟶ R.obj x),
      R.map α = m' → m' ≫ f_nat.app x = f_nat.app x' := by
    intro C D _ _ R t f_nat x' x α m' hm'
    rw [← hm', f_nat.naturality α]
    simp
  have hnat_a : m ≫ ρa.app y_obj = ρa.app y_cov_obj := const_nat_of_eq ρa α_a m rfl
  have hnat_c : m ≫ ρc.app yc_obj = ρc.app yc_cov_obj := const_nat_of_eq ρc α_c m hm_eq_c
  have hm₁ : E_fun.map m ≫ E_fun.map ρ₁ = E_fun.map (ρa.app y_cov_obj) ≫ i := by
    rw [← E_fun.map_comp, ← hE_ij, ← E_fun.map_comp]
    congr 1
    dsimp only [ρ₁]
    rw [← Category.assoc, hnat_a]
  have hm₂ : E_fun.map m ≫ E_fun.map ρ₂ = E_fun.map (ρc.app yc_cov_obj) := by
    rw [← E_fun.map_comp]
    exact congrArg E_fun.map hnat_c
  have hbase_cov : (ρc.app yc_cov_obj).base = (ρa.app y_cov_obj).base ≫ j := by
    have hbase_a : (ρa.app y_cov_obj).base = m.base ≫ (ρa.app y_obj).base :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base hnat_a.symm
    have hbase_c : (ρc.app yc_cov_obj).base = m.base ≫ (ρc.app yc_obj).base :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base hnat_c.symm
    rw [hbase_c, hbase_a, Category.assoc]
    exact congrArg (m.base ≫ ·) hρ_base_eq.symm
  refine ⟨g, hbase_cov, ?_⟩
  have hcomp := congrArg (E_fun.map m ≫ ·) hg_y
  change E_fun.map m ≫ ((r_y.fiber.π ≫ toUnit r_y.base ≫ g : E_fun.obj r_y ⟶ G.X) •
      (E_fun.map ρ₂ : E_fun.obj r_y ⟶ Uc)) =
    E_fun.map m ≫ (E_fun.map ρ₁ : E_fun.obj r_y ⟶ Uc) at hcomp
  rw [ModObj.comp_smul, hm₁, hm₂] at hcomp
  have hsq : E_fun.map m ≫ r_y.fiber.π = r_cov.fiber.π ≫ m.base :=
    torsorTotalSpace_map_π m
  rw [← Category.assoc, ← Category.assoc, hsq, Category.assoc, Category.assoc,
    ← Category.assoc m.base, toUnit_unique (m.base ≫ toUnit r_y.base) (toUnit r_cov.base)] at hcomp
  exact hcomp

omit [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom] in
/-- Abstract section-comparison step for `exists_overlap_section`: given two sections `sa`, `sc`
of an fppf `G`-torsor `rObj`, torsor arrows into `E_a` and `E_c` differing by a constant
`g : 1 ⟶ G`, fibre points `fa`, `fc` related by the group action, and orbit-map identities on
`E_a ⊗ X`, the pulled-back value `yrc_val` equals the `(i, g • -)`-twisted orbit map into `Y_c`. -/
theorem overlap_section_orbit_eq_of_sections
    (covera : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Ya)
    (coverc : c.pair.torsorObject.E ⊗ X.over ⟶ (Over.map c.pair.quotient.hom).obj Yc)
    (hAa : letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (GTor(r)).X) (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over)) a.pair.torsorObject.π Ya covera)
    (i : a.pair.torsorObject.E ⟶ c.pair.torsorObject.E) (j : a.pair.quotient ⟶ c.pair.quotient)
    (hj : a.pair.torsorObject.π ≫ j = i ≫ c.pair.torsorObject.π)
    (rObj : (quotientSlice (GTor(r)).X (Over.mk (𝟙 S))).CoGrothendieck)
    (ρa_cov : rObj ⟶ (⟨a.pair.quotient, a.pair.torsorObject⟩ :
      (quotientSlice (GTor(r)).X (Over.mk (𝟙 S))).CoGrothendieck))
    (ρc_cov : rObj ⟶ (⟨c.pair.quotient, c.pair.torsorObject⟩ :
      (quotientSlice (GTor(r)).X (Over.mk (𝟙 S))).CoGrothendieck))
    (sa sc : rObj.base ⟶
      (torsorTotalSpace GTor(r) ⋙ Mod.forget (D := Over S) (GTor(r)).X).obj rObj)
    (hsa : sa ≫ rObj.fiber.π = 𝟙 rObj.base)
    (hsc : sc ≫ rObj.fiber.π = 𝟙 rObj.base)
    (fa fc : rObj.base ⟶ X.over)
    (hfc_of_smul : ∀ m : rObj.base ⟶ (GTor(r)).X,
      let _ : ModObj (GTor(r)).X
        ((torsorTotalSpace GTor(r) ⋙ Mod.forget (D := Over S) (GTor(r)).X).obj rObj) :=
        rObj.fiber.act
      m • sa = sc → fc = (m ≫ ρ.hom.hom) • fa)
    (χ_hom : rObj.base.left ⟶ (a.pair.torsorObject.E ⊗ X.over).left) [Epi χ_hom]
    (hχ_w : χ_hom ≫ (a.pair.torsorObject.E ⊗ X.over).hom = rObj.base.hom)
    (g : 𝟙_ (Over S) ⟶ (GTor(r)).X)
    (hbase_cov : ρc_cov.base = ρa_cov.base ≫ j)
    (hgauge_cov :
      let E_fun := torsorTotalSpace GTor(r) ⋙ Mod.forget (D := Over S) (GTor(r)).X
      let Uc : Over S := E_fun.obj (⟨c.pair.quotient, c.pair.torsorObject⟩ :
        (quotientSlice (GTor(r)).X (Over.mk (𝟙 S))).CoGrothendieck)
      let _ : ModObj (GTor(r)).X Uc := c.pair.torsorObject.act
      (rObj.fiber.π ≫ toUnit rObj.base ≫ g : E_fun.obj rObj ⟶ (GTor(r)).X) •
        (E_fun.map ρc_cov : E_fun.obj rObj ⟶ Uc) =
      (E_fun.map ρa_cov ≫ i : E_fun.obj rObj ⟶ Uc))
    (hua_left :
      (sa ≫ (torsorTotalSpace GTor(r) ⋙ Mod.forget (D := Over S) (GTor(r)).X).map ρa_cov).left =
        χ_hom ≫ (fst a.pair.torsorObject.E X.over).left)
    (huc_left :
      (sc ≫ (torsorTotalSpace GTor(r) ⋙ Mod.forget (D := Over S) (GTor(r)).X).map ρc_cov).left =
        χ_hom ≫ (fst a.pair.torsorObject.E X.over).left ≫ i.left)
    (hcova_left :
      (lift (sa ≫ (torsorTotalSpace GTor(r) ⋙ Mod.forget (D := Over S) (GTor(r)).X).map ρa_cov)
        fa ≫ covera).left = χ_hom ≫ covera.left)
    (yrc_val : (a.pair.torsorObject.E ⊗ X.over).left ⟶ Yc.left)
    (hcovc_left :
      (lift (sc ≫ (torsorTotalSpace GTor(r) ⋙ Mod.forget (D := Over S) (GTor(r)).X).map ρc_cov :
        rObj.base ⟶ c.pair.torsorObject.E) fc ≫ coverc).left = χ_hom ≫ yrc_val) :
    yrc_val =
      (lift (fst a.pair.torsorObject.E X.over ≫ i)
        (lift (toUnit _ ≫ g ≫ ρ.hom.hom) (snd a.pair.torsorObject.E X.over) ≫
          ModObj.smul (M := T.X) (X := X.over)) ≫ coverc).left := by
  let G := GTor(r)
  let E_fun := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
  let U_cov : Over S := rObj.base
  let Uc : Over S := E_fun.obj (⟨c.pair.quotient, c.pair.torsorObject⟩ :
    (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
  let χ_over : U_cov ⟶ a.pair.torsorObject.E ⊗ X.over := Over.homMk χ_hom hχ_w
  let ua : U_cov ⟶ a.pair.torsorObject.E := sa ≫ E_fun.map ρa_cov
  let uc : U_cov ⟶ c.pair.torsorObject.E := sc ≫ E_fun.map ρc_cov
  have hua_over : ua = χ_over ≫ fst a.pair.torsorObject.E X.over :=
    Over.OverMorphism.ext hua_left
  have huc_over : uc = χ_over ≫ fst a.pair.torsorObject.E X.over ≫ i :=
    Over.OverMorphism.ext huc_left
  obtain ⟨hpb_a, _⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hAa
  have hlift_a_eq : lift ua fa = χ_over := by
    apply hpb_a.hom_ext
    · exact Over.OverMorphism.ext hcova_left
    · rw [lift_fst]
      exact hua_over
  have hfa_over : fa = χ_over ≫ snd a.pair.torsorObject.E X.over := by
    rw [← hlift_a_eq, lift_snd]
  have huc_eq_ua : uc = ua ≫ i := by
    rw [huc_over, hua_over, Category.assoc]
  let _ : ModObj G.X (E_fun.obj rObj) := rObj.fiber.act
  have _ : IsFppfGTorsor (G := G.X) rObj.fiber.π := rObj.fiber.isTorsor
  let _ : ModObj G.X Uc := c.pair.torsorObject.act
  have _ : IsFppfGTorsor (G := G.X) (c.pair.torsorObject.π : Uc ⟶ c.pair.quotient) :=
    c.pair.torsorObject.isTorsor
  obtain ⟨m_sec, hm_sec, _⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G.X)
    rObj.fiber.π sa sc (hsa.trans hsc.symm)
  have hm_sec_eq : m_sec = toUnit U_cov ≫ g := by
    have hmod_c : (m_sec • sa) ≫ (E_fun.map ρc_cov : E_fun.obj rObj ⟶ Uc) =
        m_sec • (sa ≫ (E_fun.map ρc_cov : E_fun.obj rObj ⟶ Uc)) := by
      have _ : IsModHom G.X (E_fun.map ρc_cov : E_fun.obj rObj ⟶ Uc) :=
        ((torsorTotalSpace G).map ρc_cov).isModHom
      exact IsModHom.map_smul (E_fun.map ρc_cov : E_fun.obj rObj ⟶ Uc) m_sec sa
    have h1 : m_sec • (sa ≫ (E_fun.map ρc_cov : E_fun.obj rObj ⟶ Uc)) = (ua ≫ i : U_cov ⟶ Uc) := by
      rw [← hmod_c, hm_sec]
      exact huc_eq_ua
    have h2 : (toUnit U_cov ≫ g : U_cov ⟶ G.X) •
        (sa ≫ (E_fun.map ρc_cov : E_fun.obj rObj ⟶ Uc)) = (ua ≫ i : U_cov ⟶ Uc) := by
      have hcomp := congrArg (sa ≫ ·) hgauge_cov
      change sa ≫ ((rObj.fiber.π ≫ toUnit U_cov ≫ g : E_fun.obj rObj ⟶ G.X) •
          (E_fun.map ρc_cov : E_fun.obj rObj ⟶ Uc)) =
        sa ≫ (E_fun.map ρa_cov ≫ i : E_fun.obj rObj ⟶ Uc) at hcomp
      rw [ModObj.comp_smul, ← Category.assoc, hsa, Category.id_comp, ← Category.assoc] at hcomp
      exact hcomp
    have hpi_cov : (sa ≫ (E_fun.map ρc_cov : E_fun.obj rObj ⟶ Uc)) ≫
          (c.pair.torsorObject.π : Uc ⟶ c.pair.quotient) =
        (ua ≫ i : U_cov ⟶ Uc) ≫ (c.pair.torsorObject.π : Uc ⟶ c.pair.quotient) := by
      change sa ≫ E_fun.map ρc_cov ≫ c.pair.torsorObject.π = (ua ≫ i) ≫ c.pair.torsorObject.π
      rw [Category.assoc, ← hj, ← Category.assoc ua]
      have h1' := torsorTotalSpace_map_π ρa_cov
      have h2' := torsorTotalSpace_map_π ρc_cov
      change E_fun.map ρa_cov ≫ a.pair.torsorObject.π = rObj.fiber.π ≫ ρa_cov.base at h1'
      change E_fun.map ρc_cov ≫ c.pair.torsorObject.π = rObj.fiber.π ≫ ρc_cov.base at h2'
      rw [h2', Category.assoc sa, h1', ← Category.assoc, ← Category.assoc, hsa,
        Category.id_comp, Category.id_comp]
      exact hbase_cov
    obtain ⟨_, _, hk_uniq⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G.X)
      (c.pair.torsorObject.π : Uc ⟶ c.pair.quotient)
      (sa ≫ (E_fun.map ρc_cov : E_fun.obj rObj ⟶ Uc)) (ua ≫ i : U_cov ⟶ Uc) hpi_cov
    exact (hk_uniq m_sec h1).trans (hk_uniq (toUnit U_cov ≫ g) h2).symm
  have hfc : fc = ((toUnit U_cov ≫ g) ≫ ρ.hom.hom) • fa := by
    rw [← hm_sec_eq]
    exact hfc_of_smul m_sec hm_sec
  have hlift_c_eq : lift uc fc =
      χ_over ≫
        lift (fst a.pair.torsorObject.E X.over ≫ i)
          (lift (toUnit _ ≫ g ≫ ρ.hom.hom) (snd a.pair.torsorObject.E X.over) ≫
            ModObj.smul (M := T.X) (X := X.over)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, lift_fst]
      exact huc_over
    · rw [lift_snd, Category.assoc, lift_snd, hfc, hfa_over]
      change lift ((toUnit U_cov ≫ g) ≫ ρ.hom.hom)
          (χ_over ≫ snd a.pair.torsorObject.E X.over) ≫ ModObj.smul (M := T.X) (X := X.over) =
        χ_over ≫ lift (toUnit _ ≫ g ≫ ρ.hom.hom) (snd a.pair.torsorObject.E X.over) ≫
          ModObj.smul (M := T.X) (X := X.over)
      rw [← Category.assoc, comp_lift, ← Category.assoc, ← Category.assoc,
        toUnit_unique (χ_over ≫ toUnit _) (toUnit U_cov), Category.assoc]
  have hfinal : χ_hom ≫ yrc_val =
      χ_hom ≫ (lift (fst a.pair.torsorObject.E X.over ≫ i)
        (lift (toUnit _ ≫ g ≫ ρ.hom.hom) (snd a.pair.torsorObject.E X.over) ≫
          ModObj.smul (M := T.X) (X := X.over)) ≫ coverc).left := by
    rw [← hcovc_left, show (lift uc fc ≫ coverc).left =
      (χ_over ≫ lift (fst a.pair.torsorObject.E X.over ≫ i)
        (lift (toUnit _ ≫ g ≫ ρ.hom.hom) (snd a.pair.torsorObject.E X.over) ≫
          ModObj.smul (M := T.X) (X := X.over)) ≫ coverc).left by
      rw [← Category.assoc, hlift_c_eq]]
    rfl
  exact (cancel_epi χ_hom).mp hfinal

/-- Principal-cover comparison isomorphisms lifting `y_cov` and `yc_cov` to `a.principalCover q`
and `c.principalCover q` over `(E_a ⊗ X).left`. -/
theorem overlap_section_principal_lifts
    (covera : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Ya)
    (hAa : letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (GTor(r)).X) (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over)) a.pair.torsorObject.π Ya covera)
    (i : a.pair.torsorObject.E ⟶ c.pair.torsorObject.E) (j : a.pair.quotient ⟶ c.pair.quotient)
    (hj : a.pair.torsorObject.π ≫ j = i ≫ c.pair.torsorObject.π)
    (y : (a.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).X.toSchPseudofunctor.obj ⟨op Ya.left⟩)
    (hy_snd_obj : y.snd = (⟨⟨Ya.hom⟩⟩ : (hB a.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op Ya.left⟩))
    (yc_iso : ((Over.Hom.left (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).app ⟨op Ya.left⟩).toFunctor.obj y.fst ≅
      ((Over.Hom.left c.classifying).app ⟨op Ya.left⟩).toFunctor.obj
        (⟨⟨Ya.hom ≫ j.left⟩⟩ : (hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op Ya.left⟩)) :
    let G := GTor(r)
    let Z := schemeActionEquivariantChowStack T X.over ρ
    let q := stackActionQuotientForget G Z.stack Z.action
    let V : Scheme.{0} := (a.pair.torsorObject.E ⊗ X.over).left
    let yc : (c.mixed q).X.toSchPseudofunctor.obj ⟨op Ya.left⟩ :=
      { fst := y.fst
        snd := (⟨⟨Ya.hom ≫ j.left⟩⟩ : (hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op Ya.left⟩)
        iso := yc_iso }
    let y_cov : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩ :=
      ((a.mixed q).X.toSchPseudofunctor.map covera.left.op.toLoc).toFunctor.obj y
    let yc_cov : (c.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩ :=
      ((c.mixed q).X.toSchPseudofunctor.map covera.left.op.toLoc).toFunctor.obj yc
    Nonempty
      ((((StackOver.twoFibreProductSnd q a.classifying).left.app ⟨op V⟩).toFunctor.obj y_cov ≅
        ((overStackMap a.pair.torsorObject.π).app ⟨op V⟩).toFunctor.obj
          (⟨⟨(fst a.pair.torsorObject.E X.over).left⟩⟩ :
            (hB a.pair.torsorObject.E.hom).toOver.left.toSchPseudofunctor.obj ⟨op V⟩)) ×
       (((StackOver.twoFibreProductSnd q c.classifying).left.app ⟨op V⟩).toFunctor.obj yc_cov ≅
        ((overStackMap c.pair.torsorObject.π).app ⟨op V⟩).toFunctor.obj
          (⟨⟨(fst a.pair.torsorObject.E X.over).left ≫ i.left⟩⟩ :
            (hB c.pair.torsorObject.E.hom).toOver.left.toSchPseudofunctor.obj ⟨op V⟩))) := by
  intro G Z q V yc y_cov yc_cov
  obtain ⟨hpb_a, _⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hAa
  have hcovY_a : covera.left ≫ Ya.hom = (fst a.pair.torsorObject.E X.over).left ≫ a.pair.torsorObject.π.left :=
    congrArg CommaMorphism.left hpb_a.w
  have hy_cov_snd : y_cov.snd.down.as = (fst a.pair.torsorObject.E X.over).left ≫ a.pair.torsorObject.π.left := by
    have hnat := (((StackOver.twoFibreProductSnd q a.classifying).left.naturality
      covera.left.op.toLoc).hom.toNatTrans.app y).eq
    change y_cov.snd.down.as = covera.left ≫ y.snd.down.as at hnat
    have hysnd : y.snd.down.as = Ya.hom := congrArg (fun z => z.down.as) hy_snd_obj
    rw [hnat, hysnd, hcovY_a]
  have hyc_cov_snd : yc_cov.snd.down.as =
      ((fst a.pair.torsorObject.E X.over).left ≫ i.left) ≫ c.pair.torsorObject.π.left := by
    have hnat := (((StackOver.twoFibreProductSnd q c.classifying).left.naturality
      covera.left.op.toLoc).hom.toNatTrans.app yc).eq
    change yc_cov.snd.down.as = covera.left ≫ (Ya.hom ≫ j.left) at hnat
    rw [hnat, ← Category.assoc, hcovY_a, Category.assoc, Category.assoc]
    have hjl : a.pair.torsorObject.π.left ≫ j.left = i.left ≫ c.pair.torsorObject.π.left :=
      congrArg CommaMorphism.left hj
    rw [hjl]
  refine ⟨⟨eqToIso ?_, eqToIso ?_⟩⟩
  · change ULift.up (Discrete.mk y_cov.snd.down.as) =
      ULift.up (Discrete.mk ((fst a.pair.torsorObject.E X.over).left ≫ a.pair.torsorObject.π.left))
    exact congrArg (fun f => ULift.up (Discrete.mk f)) hy_cov_snd
  · change ULift.up (Discrete.mk yc_cov.snd.down.as) =
      ULift.up (Discrete.mk (((fst a.pair.torsorObject.E X.over).left ≫ i.left) ≫
        c.pair.torsorObject.π.left))
    exact congrArg (fun f => ULift.up (Discrete.mk f)) hyc_cov_snd

/-- Structure-map compatibility of the test-scheme marking at the pullback of `y` along `covera`. -/
theorem overlap_section_cover_marking_hom
    (covera : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Ya)
    (yra : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action))
      (Rep ((Over.map a.pair.quotient.hom).obj Ya)))
    (y : (a.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).X.toSchPseudofunctor.obj ⟨op Ya.left⟩)
    (hyra_y : (((Over.Hom.left yra).app ⟨op Ya.left⟩).toFunctor.obj y).down.as = 𝟙 Ya.left) :
    let G := GTor(r)
    let Z := schemeActionEquivariantChowStack T X.over ρ
    let q := stackActionQuotientForget G Z.stack Z.action
    let P_pres := stackActionQuotientSlicePresentation G Z.stack Z.action
    let W_base := sliceExtensionTotalComparison P_pres.1 ⋙ P_pres.2.val.functor
    let V : Scheme.{0} := (a.pair.torsorObject.E ⊗ X.over).left
    let y_cov : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩ :=
      ((a.mixed q).X.toSchPseudofunctor.map covera.left.op.toLoc).toFunctor.obj y
    (((Over.Hom.left yra).app ⟨op V⟩).toFunctor.obj y_cov).down.as = covera.left ∧
    ∀ (fib : (stackActionQuotient G Z.stack Z.action).X.toSchPseudofunctor.obj ⟨op V⟩),
      fib = y_cov.fst →
      ((actionQuotientUnderlyingTestMarking G Z.stack Z.action).val.hom.app ⟨V, fib⟩ ≫
        (a.pair.torsorObject.E ⊗ X.over).hom :
          (W_base.obj ⟨V, fib⟩).base.base.left ⟶ S) = (W_base.obj ⟨V, fib⟩).base.base.hom := by
  intro G Z q P_pres W_base V y_cov
  have hyra_cov : (((Over.Hom.left yra).app ⟨op V⟩).toFunctor.obj y_cov).down.as = covera.left := by
    have hnat := ((Over.Hom.left yra).naturality covera.left.op.toLoc).hom.toNatTrans.app y |>.eq
    change (((Over.Hom.left yra).app ⟨op V⟩).toFunctor.obj y_cov).down.as =
      covera.left ≫ (((Over.Hom.left yra).app ⟨op Ya.left⟩).toFunctor.obj y).down.as at hnat
    rw [hnat, hyra_y]
    exact Category.comp_id (covera.left)
  refine ⟨hyra_cov, ?_⟩
  rintro fib rfl
  have hbase : (W_base.obj ⟨V, y_cov.fst⟩).base.base.hom =
      (actionQuotientUnderlyingTestMarking G Z.stack Z.action).val.hom.app ⟨V, y_cov.fst⟩ ≫
        (stackActionQuotient G Z.stack Z.action).str y_cov.fst := by
    let z0 : (stackActionQuotient G Z.stack Z.action).X.toSchPseudofunctor.CoGrothendieck :=
      ⟨V, y_cov.fst⟩
    rw [(actionQuotientUnderlyingTestMarking G Z.stack Z.action).property z0]
    have hOV : (W_base.obj z0).base.base = ((sliceExtensionTotalComparison P_pres.1).obj z0).base :=
      Functor.congr_obj P_pres.2.property ((sliceExtensionTotalComparison P_pres.1).obj z0)
    have hOver : ∀ {A₁ A₂ : Over S} (h : A₁ = A₂),
        A₁.hom = eqToHom (congrArg Over.left h) ≫ A₂.hom := by
      rintro A₁ _ rfl; simp
    have h1 := hOver hOV
    have h2 : ((sliceExtensionTotalComparison P_pres.1).obj z0).base.hom =
        eqToHom z0.fiber.2 ≫ (stackActionQuotient G Z.stack Z.action).str z0.fiber := by
      rcases z0 with ⟨T0, ⟨⟨B0, fib0⟩, hB0⟩⟩
      change B0.left = T0 at hB0
      subst hB0
      rw [eqToHom_refl, Category.id_comp]
      rfl
    rw [h1, h2, ← Category.assoc, eqToHom_trans]
  have hstr1 : (stackActionQuotient G Z.stack Z.action).str y_cov.fst = (a.mixed q).str y_cov :=
    (a.toQuotient q).str_app V y_cov
  have hstr2 : (a.mixed q).str y_cov = (a.pair.torsorObject.E ⊗ X.over).hom := by
    have h := yra.str_app V y_cov
    change ((yra.left.app ⟨op V⟩).toFunctor.obj y_cov).down.as ≫
        ((Over.map a.pair.quotient.hom).obj Ya).hom = (a.mixed q).str y_cov at h
    rw [hyra_cov, covera.w] at h
    exact h.symm
  exact (hbase.trans (congrArg
    ((actionQuotientUnderlyingTestMarking G Z.stack Z.action).val.hom.app ⟨V, y_cov.fst⟩ ≫ ·)
    (hstr1.trans hstr2))).symm

/-- Extract the pointwise section, torsor-map, and orbit-map chart identities at a single
principal-cover lift `⟨V, ⟨⟨fib, yb_snd, yb_iso⟩, ⟨⟨u_base⟩⟩, e_b⟩⟩` over `V`. -/
theorem overlap_section_chart_at_lift
    {vb db : ℤ} (b : EdidinGrahamStablePair (K := ℂ) r vb db)
    (Yb : Over b.pair.quotient.left)
    (coverb : b.pair.torsorObject.E ⊗ X.over ⟶ (Over.map b.pair.quotient.hom).obj Yb)
    (rep : (schemeActionEquivariantChowStack T X.over ρ).stack.val =
      CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
    (yrb : StackOver.Hom (b.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action))
      (Rep ((Over.map b.pair.quotient.hom).obj Yb)))
    (V : Scheme.{0})
    (fib : (stackActionQuotient GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action).X.toSchPseudofunctor.obj ⟨op V⟩)
    (yb_snd : (hB b.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op V⟩)
    (yb_iso : ((Over.Hom.left (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).app ⟨op V⟩).toFunctor.obj fib ≅
      ((Over.Hom.left b.classifying).app ⟨op V⟩).toFunctor.obj yb_snd)
    (u_base : V ⟶ b.pair.torsorObject.E.left)
    (e_b : (((StackOver.twoFibreProductSnd (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action) b.classifying).left.app ⟨op V⟩).toFunctor.obj
        (⟨fib, yb_snd, yb_iso⟩ : (b.mixed (stackActionQuotientForget GTor(r)
          (schemeActionEquivariantChowStack T X.over ρ).stack
          (schemeActionEquivariantChowStack T X.over ρ).action)).X.toSchPseudofunctor.obj ⟨op V⟩)) ≅
      ((overStackMap b.pair.torsorObject.π).app ⟨op V⟩).toFunctor.obj
        (⟨⟨u_base⟩⟩ : (hB b.pair.torsorObject.E.hom).toOver.left.toSchPseudofunctor.obj ⟨op V⟩))
    (y_val : V ⟶ Yb.left)
    (hy_val : (((Over.Hom.left yrb).app ⟨op V⟩).toFunctor.obj
      (⟨fib, yb_snd, yb_iso⟩ : (b.mixed (stackActionQuotientForget GTor(r)
        (schemeActionEquivariantChowStack T X.over ρ).stack
        (schemeActionEquivariantChowStack T X.over ρ).action)).X.toSchPseudofunctor.obj ⟨op V⟩)).down.as = y_val) :
    let G := GTor(r)
    let Z := schemeActionEquivariantChowStack T X.over ρ
    let q := stackActionQuotientForget G Z.stack Z.action
    let P_pres := stackActionQuotientSlicePresentation G Z.stack Z.action
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let cFb := map (b.toQuotient q).left
    let zFb := map (b.principalProjection q).left
    let W_base := sliceExtensionTotalComparison P_pres.1 ⋙ P_pres.2.val.functor
    let Wb := cFb ⋙ sliceExtensionTotalComparison P_pres.1 ⋙ P_pres.2.val.functor
    let Rb := Wb ⋙ Pseudofunctor.CoGrothendieck.forget _
    let tb : H.CoGrothendieck := ⟨b.pair.quotient, b.pair.torsorObject⟩
    let E_fun := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let χb := Functor.isoWhiskerLeft (zFb ⋙ cFb)
      (actionQuotientUnderlyingTestMarking G Z.stack Z.action).val
    let yb : (b.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩ := ⟨fib, yb_snd, yb_iso⟩
    let xb : (b.principalCover q).X.toSchPseudofunctor.CoGrothendieck :=
      ⟨V, ⟨yb, ⟨⟨u_base⟩⟩, e_b⟩⟩
    let w_b := W_base.obj ⟨V, fib⟩
    let r_b := w_b.base
    let hrep := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
      K.obj ⟨op r_b.base⟩) rep
    ∀ (ρb : Rb ⟶ (Functor.const _).obj tb)
      (secb : (zFb ⋙ Rb) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (zFb ⋙ Rb) ⋙ E_fun),
      secb ≫ Functor.whiskerLeft (zFb ⋙ Rb) (torsorTotalProjection G) = 𝟙 _ →
      (∀ x,
        let w := Wb.obj (zFb.obj x)
        let U := w.base.base
        let u := secb.app x ≫ E_fun.map (ρb.app (zFb.obj x))
        let y_eq := coherentEquivariantMap_at G Z.action ((torsorTotalSpace G).obj w.base) U
          (secb.app x) w.fiber
        let h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) => K.obj ⟨op U⟩) rep
        let f : U ⟶ X.over := ((eqToHom h).toFunctor.obj y_eq).down.as
        u.left = χb.hom.app x ≫ x.fiber.snd.down.as ∧
        (CartesianMonoidalCategory.lift u f ≫ coverb).left =
          χb.hom.app x ≫ ((zFb ⋙ map yrb.left).obj x).fiber.down.as) →
      let sb : r_b.base ⟶ E_fun.obj r_b := secb.app xb
      let ρb_pt : r_b ⟶ tb := ρb.app ⟨V, yb⟩
      let fb : r_b.base ⟶ X.over := ((eqToHom hrep).toFunctor.obj
        (coherentEquivariantMap_at G Z.action ((torsorTotalSpace G).obj r_b) r_b.base
          sb w_b.fiber)).down.as
      let χ_pt : r_b.base.left ⟶ V :=
        (actionQuotientUnderlyingTestMarking G Z.stack Z.action).val.hom.app ⟨V, fib⟩
      sb ≫ r_b.fiber.π = 𝟙 r_b.base ∧
      (sb ≫ E_fun.map ρb_pt).left = χ_pt ≫ u_base ∧
      (lift (sb ≫ E_fun.map ρb_pt) fb ≫ coverb).left = χ_pt ≫ y_val := by
  intro G Z q P_pres H cFb zFb W_base Wb Rb tb E_fun χb yb xb w_b r_b hrep ρb secb hsecb hptb
  refine ⟨congrArg (fun f_sec => f_sec.app xb) hsecb, (hptb xb).1, ?_⟩
  exact (hptb xb).2.trans (congrArg _ hy_val)

/-- Step (4c) for `exists_overlap_section`: given the compatible pair of mixed-space points
`(y, yc)` over the integral proper scheme `Ya` and the torsor comparison arrow `torsorHom`,
compare the two quotient charts on the principal cover to find a constant `g : 1 ⟶ G` such that
`covera ≫ yrc(yc)` equals the orbit map of `(i, g • -)`. -/
theorem overlap_section_cover_eq_of_point
    (covera : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Ya)
    (coverc : c.pair.torsorObject.E ⊗ X.over ⟶ (Over.map c.pair.quotient.hom).obj Yc)
    (rep : (schemeActionEquivariantChowStack T X.over ρ).stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
    (hAa : letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (GTor(r)).X) (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over)) a.pair.torsorObject.π Ya covera)
    (yra : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)) (Rep ((Over.map a.pair.quotient.hom).obj Ya)))
    (yrc : StackOver.Hom (c.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)) (Rep ((Over.map c.pair.quotient.hom).obj Yc)))
    (hCa : MixedAssociatedBundleQuotientChart a (schemeActionEquivariantChowStack T X.over ρ).stack (schemeActionEquivariantChowStack T X.over ρ).action X.over _ rep covera yra)
    (hCc : MixedAssociatedBundleQuotientChart c (schemeActionEquivariantChowStack T X.over ρ).stack (schemeActionEquivariantChowStack T X.over ρ).action X.over _ rep coverc yrc)
    [AlgebraicGeometry.IsIntegral Ya.left] [IsProper ((Over.map a.pair.quotient.hom).obj Ya).hom]
    (i : a.pair.torsorObject.E ⟶ c.pair.torsorObject.E) (j : a.pair.quotient ⟶ c.pair.quotient)
    (hj : a.pair.torsorObject.π ≫ j = i ≫ c.pair.torsorObject.π)
    (torsorHom : a.pair.torsorObject ⟶ QuotientStack.pullbackObj j c.pair.torsorObject)
    (htorsorHom_u : torsorHom.u = pullback.lift i a.pair.torsorObject.π hj.symm)
    (y : (a.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).X.toSchPseudofunctor.obj ⟨op Ya.left⟩)
    (hyra_y : (((Over.Hom.left yra).app ⟨op Ya.left⟩).toFunctor.obj y).down.as = 𝟙 Ya.left)
    (hy_snd_obj : y.snd = (⟨⟨Ya.hom⟩⟩ : (hB a.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op Ya.left⟩))
    (yc_iso : ((Over.Hom.left (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).app ⟨op Ya.left⟩).toFunctor.obj y.fst ≅
      ((Over.Hom.left c.classifying).app ⟨op Ya.left⟩).toFunctor.obj
        (⟨⟨Ya.hom ≫ j.left⟩⟩ : (hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op Ya.left⟩)) :
    let q := stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action
    let yc : (c.mixed q).X.toSchPseudofunctor.obj ⟨op Ya.left⟩ :=
      { fst := y.fst
        snd := (⟨⟨Ya.hom ≫ j.left⟩⟩ : (hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op Ya.left⟩)
        iso := yc_iso }
    ∃ g : 𝟙_ (Over S) ⟶ (GTor(r)).X,
      covera.left ≫ (((Over.Hom.left yrc).app ⟨op Ya.left⟩).toFunctor.obj yc).down.as =
        (lift (fst a.pair.torsorObject.E X.over ≫ i)
          (lift (toUnit _ ≫ g ≫ ρ.hom.hom) (snd a.pair.torsorObject.E X.over) ≫
            ModObj.smul (M := T.X) (X := X.over)) ≫ coverc).left := by
  let G := GTor(r)
  let Z := schemeActionEquivariantChowStack T X.over ρ
  let q := stackActionQuotientForget G Z.stack Z.action
  let yc : (c.mixed q).X.toSchPseudofunctor.obj ⟨op Ya.left⟩ :=
    { fst := y.fst
      snd := (⟨⟨Ya.hom ≫ j.left⟩⟩ : (hB c.pair.quotient.hom).toOver.left.toSchPseudofunctor.obj ⟨op Ya.left⟩)
      iso := yc_iso }
  let P_pres := stackActionQuotientSlicePresentation G Z.stack Z.action
  let W_base := sliceExtensionTotalComparison P_pres.1 ⋙ P_pres.2.val.functor
  let V : Scheme.{0} := (a.pair.torsorObject.E ⊗ X.over).left
  let y_cov : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩ :=
    ((a.mixed q).X.toSchPseudofunctor.map covera.left.op.toLoc).toFunctor.obj y
  let yc_cov : (c.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩ :=
    ((c.mixed q).X.toSchPseudofunctor.map covera.left.op.toLoc).toFunctor.obj yc
  obtain ⟨⟨e_a, e_c⟩⟩ := overlap_section_principal_lifts X T ρ a c Ya covera hAa i j hj
    y hy_snd_obj yc_iso
  obtain ⟨ρa, seca, hlifta, hseca, hpta⟩ :=
    MixedAssociatedBundleQuotientChart.unfold a Z.stack Z.action X.over _ rep covera yra hCa
  obtain ⟨ρc, secc, hliftc, hsecc, hptc⟩ :=
    MixedAssociatedBundleQuotientChart.unfold c Z.stack Z.action X.over _ rep coverc yrc hCc
  obtain ⟨g, hbase_cov, hgauge_cov⟩ :=
    overlap_section_pullback_gauge X T ρ a c Ya covera yra i j hj torsorHom htorsorHom_u
      y hyra_y hy_snd_obj yc_iso ρa ρc (hlifta ⟨Ya.left, y⟩) (hliftc ⟨Ya.left, yc⟩)
  obtain ⟨hyra_cov, hχ_w_of_fib⟩ :=
    overlap_section_cover_marking_hom X T ρ a Ya covera yra y hyra_y
  let ya_pt : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩ := ⟨y_cov.fst, y_cov.snd, y_cov.iso⟩
  let yc_pt : (c.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩ := ⟨y_cov.fst, yc_cov.snd, yc_cov.iso⟩
  have hya_eta : y_cov = ya_pt :=
    (fun (z : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩) =>
      (rfl : z = ⟨z.fst, z.snd, z.iso⟩)) y_cov
  have hyc_eta : yc_cov = yc_pt :=
    (fun (z : (c.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩) =>
      (rfl : z = ⟨z.fst, z.snd, z.iso⟩)) yc_cov
  have hyra_pt : (((Over.Hom.left yra).app ⟨op V⟩).toFunctor.obj ya_pt).down.as = covera.left := by
    rw [← hya_eta]
    exact hyra_cov
  let yrc_val : V ⟶ Yc.left := (((Over.Hom.left yrc).app ⟨op V⟩).toFunctor.obj yc_pt).down.as
  obtain ⟨hsa, hua', hcova'⟩ :=
    overlap_section_chart_at_lift X T ρ a Ya covera rep yra V
      y_cov.fst y_cov.snd y_cov.iso
      (fst a.pair.torsorObject.E X.over).left e_a covera.left hyra_pt ρa seca hseca hpta
  obtain ⟨hsc, huc', hcovc'⟩ :=
    overlap_section_chart_at_lift X T ρ c Yc coverc rep yrc V
      y_cov.fst yc_cov.snd yc_cov.iso
      ((fst a.pair.torsorObject.E X.over).left ≫ i.left) e_c yrc_val rfl ρc secc hsecc hptc
  let xa : (a.principalCover q).X.toSchPseudofunctor.CoGrothendieck :=
    ⟨V, ⟨ya_pt, ⟨⟨(fst a.pair.torsorObject.E X.over).left⟩⟩, e_a⟩⟩
  let xc : (c.principalCover q).X.toSchPseudofunctor.CoGrothendieck :=
    ⟨V, ⟨yc_pt, ⟨⟨(fst a.pair.torsorObject.E X.over).left ≫ i.left⟩⟩, e_c⟩⟩
  let w_cov := W_base.obj ⟨V, y_cov.fst⟩
  let r_cov := w_cov.base
  let χ_iso : r_cov.base.left ≅ V :=
    (actionQuotientUnderlyingTestMarking G Z.stack Z.action).val.app ⟨V, y_cov.fst⟩
  have hyrc_nat :
      yrc_val = covera.left ≫ (((Over.Hom.left yrc).app ⟨op Ya.left⟩).toFunctor.obj yc).down.as := by
    have hnat := ((Over.Hom.left yrc).naturality covera.left.op.toLoc).hom.toNatTrans.app yc |>.eq
    change (((Over.Hom.left yrc).app ⟨op V⟩).toFunctor.obj yc_cov).down.as =
      covera.left ≫ (((Over.Hom.left yrc).app ⟨op Ya.left⟩).toFunctor.obj yc).down.as at hnat
    rw [hyc_eta] at hnat
    exact hnat
  let E_fun := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
  let ρa_cov : r_cov ⟶ (⟨a.pair.quotient, a.pair.torsorObject⟩ :
      (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) := ρa.app ⟨V, ya_pt⟩
  let ρc_cov : r_cov ⟶ (⟨c.pair.quotient, c.pair.torsorObject⟩ :
      (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) := ρc.app ⟨V, yc_pt⟩
  have hρa_eq : (ρa.app ⟨V, y_cov⟩ : r_cov ⟶ (⟨a.pair.quotient, a.pair.torsorObject⟩ :
      (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)) = ρa_cov :=
    (fun (z : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩) =>
      (rfl : ρa.app ⟨V, z⟩ = ρa.app ⟨V, ⟨z.fst, z.snd, z.iso⟩⟩)) y_cov
  have hρc_eq : (ρc.app ⟨V, yc_cov⟩ : r_cov ⟶ (⟨c.pair.quotient, c.pair.torsorObject⟩ :
      (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)) = ρc_cov :=
    (fun (z : (c.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩) =>
      (rfl : ρc.app ⟨V, z⟩ = ρc.app ⟨V, ⟨z.fst, z.snd, z.iso⟩⟩)) yc_cov
  have hbase_pt : ρc_cov.base = ρa_cov.base ≫ j := by
    rw [← hρa_eq, ← hρc_eq]
    exact hbase_cov
  have hgauge_pt :
      let Uc : Over S := E_fun.obj (⟨c.pair.quotient, c.pair.torsorObject⟩ :
        (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
      let _ : ModObj G.X Uc := c.pair.torsorObject.act
      (r_cov.fiber.π ≫ toUnit r_cov.base ≫ g : E_fun.obj r_cov ⟶ G.X) •
        (E_fun.map ρc_cov : E_fun.obj r_cov ⟶ Uc) =
      (E_fun.map ρa_cov ≫ i : E_fun.obj r_cov ⟶ Uc) := by
    rw [← hρa_eq, ← hρc_eq]
    exact hgauge_cov
  let sa : r_cov.base ⟶ E_fun.obj r_cov := seca.app xa
  let sc : r_cov.base ⟶ E_fun.obj r_cov := secc.app xc
  let hrep := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}) =>
    K.obj ⟨op r_cov.base⟩) rep
  let fa : r_cov.base ⟶ X.over := ((eqToHom hrep).toFunctor.obj
    (coherentEquivariantMap_at G Z.action ((torsorTotalSpace G).obj r_cov) r_cov.base
      sa w_cov.fiber)).down.as
  let fc : r_cov.base ⟶ X.over := ((eqToHom hrep).toFunctor.obj
    (coherentEquivariantMap_at G Z.action ((torsorTotalSpace G).obj r_cov) r_cov.base
      sc w_cov.fiber)).down.as
  have hsmul : ∀ m : r_cov.base ⟶ G.X,
      let _ : ModObj G.X (E_fun.obj r_cov) := r_cov.fiber.act
      m • sa = sc → fc = (m ≫ ρ.hom.hom) • fa := fun m hm =>
    coherentEquivariantMap_at_smul_schemeAction T X.over ρ
      ((torsorTotalSpace G).obj r_cov) r_cov.base sa sc m hm rep w_cov.fiber
  refine ⟨g, ?_⟩
  rw [← hyrc_nat]
  exact overlap_section_orbit_eq_of_sections X T ρ a c Ya Yc covera coverc hAa i j hj
    r_cov ρa_cov ρc_cov sa sc hsa hsc fa fc hsmul
    χ_iso.hom (hχ_w_of_fib y_cov.fst rfl) g hbase_pt hgauge_pt
    hua' huc' hcova' yrc_val hcovc'

/-- An equivariant map of the two torsors gives a section of the overlap over the first quotient.
Along this section the comparison of the associated bundles is the map induced on orbits, up to one
constant element of the torus. -/
theorem exists_overlap_section
    (covera : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Ya)
    (coverc : c.pair.torsorObject.E ⊗ X.over ⟶ (Over.map c.pair.quotient.hom).obj Yc)
    (rep : (schemeActionEquivariantChowStack T X.over ρ).stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
    (hAa : letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (GTor(r)).X) (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over)) a.pair.torsorObject.π Ya covera)
    (hAc : letI := c.pair.torsorObject.act
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (GTor(r)).X) (X := c.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over)) c.pair.torsorObject.π Yc coverc)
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
    (hCa : MixedAssociatedBundleQuotientChart a (schemeActionEquivariantChowStack T X.over ρ).stack (schemeActionEquivariantChowStack T X.over ρ).action X.over _ rep covera yra)
    (hCc : MixedAssociatedBundleQuotientChart c (schemeActionEquivariantChowStack T X.over ρ).stack (schemeActionEquivariantChowStack T X.over ρ).action X.over _ rep coverc yrc)
    [AlgebraicGeometry.IsIntegral Ya.left] [IsProper ((Over.map a.pair.quotient.hom).obj Ya).hom]
    (ψ : pullback Ya.hom O.fst.left ≅ pullback Yc.hom O.snd.left)
    (hψ : IsOverlapBundleTransfer X T ρ a c O Ya Yc yra yrc ψ)
    (i : a.pair.torsorObject.E ⟶ c.pair.torsorObject.E) (j : a.pair.quotient ⟶ c.pair.quotient)
    (hi : letI := a.pair.torsorObject.act
      letI := c.pair.torsorObject.act
      γ[(GTor(r)).X, a.pair.torsorObject.E] ≫ i =
        ((GTor(r)).X ◁ i) ≫ γ[(GTor(r)).X, c.pair.torsorObject.E])
    (hj : a.pair.torsorObject.π ≫ j = i ≫ c.pair.torsorObject.π) :
    ∃ (τ : a.pair.quotient ⟶ O.W) (g : 𝟙_ (Over S) ⟶ (GTor(r)).X)
      (hτ : τ ≫ O.fst = 𝟙 _),
      τ ≫ O.snd = j ∧
      covera.left ≫ pullback.lift (𝟙 Ya.left) (Ya.hom ≫ τ.left)
          (by rw [Category.assoc, ← Over.comp_left, hτ]; simp) ≫ ψ.hom ≫ pullback.fst _ _ =
        (lift (fst a.pair.torsorObject.E X.over ≫ i)
          (lift (toUnit _ ≫ g ≫ ρ.hom.hom) (snd a.pair.torsorObject.E X.over) ≫
            ModObj.smul (M := T.X) (X := X.over)) ≫ coverc).left := by
  have _ := hAc
  let _ := hyc
  have _ := hbc
  obtain ⟨τ, torsorHom, isoAB, hτ, hτj, htorsorHom_u, hchart_X0⟩ :=
    overlap_section_base_point a c O i j hi hj
  obtain ⟨y, yc_iso, hyra_y, hy_snd_obj, hψ_y⟩ :=
    overlap_section_transfer_point X T ρ a c O Ya Yc yra yrc hya hba ψ hψ j τ hτ isoAB hchart_X0
  obtain ⟨g, hcov_eq⟩ :=
    overlap_section_cover_eq_of_point X T ρ a c Ya Yc covera coverc rep hAa yra yrc hCa hCc
      i j hj torsorHom htorsorHom_u y hyra_y hy_snd_obj yc_iso
  refine ⟨τ, g, hτ, hτj, ?_⟩
  rw [hψ_y]
  exact hcov_eq

end HodgeAtoms.Stack
