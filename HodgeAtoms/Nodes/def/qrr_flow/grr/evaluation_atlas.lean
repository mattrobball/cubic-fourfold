module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.evaluation_map
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_shear
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.evaluation_atlas_of_lifts
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_small_translation
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.curve_lift
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.marked_map_pull_iso
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.object_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.stable_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.degree_property
import StacksFrontier.Deformation.Artin.Obstruction.NaiveVersalityOpenRestriction
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.smooth_of_lifts
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.map_lift
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.stable_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.UnitTuple
public noncomputable section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))


local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)
open Opposite



open Stacks.ProjectiveSpaceModuli
set_option quotPrecheck false in
local notation "PP(" m ")" => Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{0} m

theorem qrrPointedProjectiveCorrection (A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hA : Nonempty (A.over ≅ Over.mk (ProjectiveSpace.toBase (Fin (m+1)) B₀)))
    {B' B : CommRingCat.{0}} (φ : B' ⟶ B) (hφ : Stacks.InfinitesimalLifting.IsSmallExtension φ)
    {X : Scheme.{0}} (f : X ⟶ Spec B') (s : Spec B' ⟶ X) (hs : s ≫ f = 𝟙 _)
    (ν : X ⟶ A.over.left) (v : Spec B' ⟶ A.over.left)
    (hb : ν ≫ A.structureMap = f ≫ v ≫ A.structureMap)
    (he : Spec.map φ ≫ s ≫ ν = Spec.map φ ≫ v) :
    ∃ μ : X ⟶ A.over.left, μ ≫ A.structureMap = f ≫ v ≫ A.structureMap ∧ s ≫ μ = v ∧
      ∀ (T : Scheme.{0}) (p : T ⟶ X) (t : T ⟶ Spec B), p ≫ f = t ≫ Spec.map φ →
        p ≫ μ = p ≫ ν := by
  obtain ⟨e⟩ := hA
  let r := terminal.from B₀
  let t := terminal.from PP(m)
  let π : A.over.left ⟶ PP(m) := e.hom.left ≫ pullback.snd r t
  obtain ⟨j, b, c, hgen, hnew, hu, hv, hc, hz⟩ :=
    qrrProjectiveSmallTranslation φ hφ (s ≫ ν ≫ π) (v ≫ π) (by
      simpa only [Category.assoc] using congrArg (· ≫ π) he)
  obtain ⟨g, hg, hg0⟩ := qrrProjectiveShear j (ν ≫ π) (fun i => f.appTop (c i)) (by
    simp [hc])
  have hsg : s ≫ g = v ≫ π := by
    obtain ⟨_, ht⟩ := hg _ s b hgen hu
    rw [ht, hv]
    have hw (i : Fin (m+1)) : s.appTop (f.appTop (c i)) = c i := by
      change (s ≫ f).appTop (c i) = c i
      rw [hs]
      rfl
    simp only [hw]
  let μ := pullback.lift (ν ≫ A.structureMap) g (terminal.hom_ext _ _ :
    (ν ≫ A.structureMap) ≫ r = g ≫ t) ≫ e.inv.left
  have hμ : μ ≫ A.structureMap = ν ≫ A.structureMap := by
    dsimp [μ]
    have ew : e.inv.left ≫ A.structureMap = pullback.fst r t := Over.w e.inv
    rw [Category.assoc, ew]
    exact pullback.lift_fst _ _ _
  have hπ : μ ≫ π = g := by
    unfold μ π
    rw [Category.assoc, ← Category.assoc e.inv.left, ← Over.comp_left, Iso.inv_hom_id]
    change _ ≫ 𝟙 _ ≫ pullback.snd r t = g
    rw [Category.id_comp, pullback.lift_snd]
  have ext {T : Scheme.{0}} {a b : T ⟶ A.over.left}
      (ha : a ≫ A.structureMap = b ≫ A.structureMap) (hp : a ≫ π = b ≫ π) : a = b := by
    have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
    apply (cancel_mono e.hom.left).mp
    apply pullback.hom_ext (f := r) (g := t)
    · have h₀ : e.hom.left ≫ pullback.fst r t = A.structureMap := Over.w e.hom
      rwa [Category.assoc, Category.assoc, h₀]
    · rw [Category.assoc, Category.assoc]
      exact hp
  refine ⟨μ, hμ.trans hb, ext ?_ ?_, fun T p u hu => ext ?_ ?_⟩
  · rw [Category.assoc, hμ, hb, ← Category.assoc, hs, Category.id_comp]
  · rw [Category.assoc, hπ, hsg]
  · rw [Category.assoc, hμ, Category.assoc]
  · rw [Category.assoc, hπ, Category.assoc]
    apply hg0
    intro i
    change (p ≫ f).appTop (c i) = 0
    rw [hu]
    change u.appTop ((Spec.map φ).appTop (c i)) = 0
    rw [hz, map_zero]

theorem qrrEvaluationAtlas (A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hA : Nonempty (A.over ≅ Over.mk (ProjectiveSpace.toBase (Fin (m+1)) B₀)))
    (n : ℕ) (i : Fin n) (d : H₂(A)) (sm : IsSmoothOver M(A,n,d)) :
    ∃ (P : Over B₀) (p : StackOver.Hom (schemeOverStack P) M(A,n,d)) (u : P ⟶ A.over),
      IsRepresentableWith (HoldsViaSome @Etale) p.left ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p.left ∧
      p.left.vcomp ev(A,n,d,i) = schemeStackMap u.left ∧ Smooth u.left := by
  let := degreeStableMapProperty_isClosed A n d
  refine qrrEvaluationAtlasOfLifts A m hA n i d sm ?_
  intro B' B φ hφ b v hv ξ hx
  subst b
  let b := v ≫ A.structureMap
  let Y := A
  let β := d
  let sY := A.structureMap
  let x := ξ.obj
  let g : Over.mk (Spec.map φ ≫ b) ⟶ Over.mk b := Over.homMk (Spec.map φ)
  have hsurj : Surjective g.left := by
    have h1 : IsLocalRing B' := hφ.1
    have h2 : IsLocalRing B := hφ.2.1
    have h3 : IsArtinianRing B' := hφ.2.2.1
    exact ⟨fun y => ⟨IsLocalRing.closedPoint B,
      Stacks.Deformation.Artin.subsingleton_spec_of_isArtinianRing B' _ _⟩⟩
  obtain ⟨P', p, hgen', hsq, hmark⟩ :=
    exists_pointedPrestableFamily_lift_of_smallExtension φ hφ x.of.obj.curve x.of.property
  have hμ : (x.of.obj.map ≫ pullback.fst sY (Spec.map φ ≫ b)) ≫ sY =
      x.of.obj.curve.toBase ≫ Spec.map φ ≫ b := by
    calc (x.of.obj.map ≫ pullback.fst sY (Spec.map φ ≫ b)) ≫ sY
        = x.of.obj.map ≫ (pullback.fst sY (Spec.map φ ≫ b) ≫ sY) :=
          Category.assoc _ _ _
      _ = x.of.obj.map ≫ (pullback.snd sY (Spec.map φ ≫ b) ≫ (Spec.map φ ≫ b)) := by
          rw [pullback.condition]
      _ = (x.of.obj.map ≫ pullback.snd sY (Spec.map φ ≫ b)) ≫ (Spec.map φ ≫ b) :=
          (Category.assoc _ _ _).symm
      _ = x.of.obj.curve.toBase ≫ Spec.map φ ≫ b :=
          congrArg (· ≫ (Spec.map φ ≫ b)) x.of.obj.w

  let μ := x.of.obj.map ≫ pullback.fst sY (Spec.map φ ≫ b)
  obtain ⟨a⟩ := hA
  let c : A.over ≅ (standardProjectiveO1 m).1 :=
    a ≪≫ (Over.isoMk (standardProjectiveComparison m)
      ((Iso.eq_inv_comp _).mp (standardProjectiveComparison_inv_toBase m).symm)).symm
  obtain ⟨ν, hν, hνb⟩ := exists_standardProjective_lift_of_smallExtension m φ hφ hgen' hsq b
    (μ ≫ c.hom.left) (by rw [Category.assoc, Over.w c.hom]; exact hμ)
  have hp : p ≫ ν ≫ c.inv.left = μ := by
    rw [reassoc_of% hν, ← Over.comp_left, Iso.hom_inv_id]
    exact Category.comp_id μ
  have hb : (ν ≫ c.inv.left) ≫ A.structureMap = P'.toBase ≫ b := by
    rw [Category.assoc]
    exact (congrArg (ν ≫ ·) (Over.w c.inv)).trans hνb
  obtain ⟨μ', hμ'sY, hm, he⟩ := qrrPointedProjectiveCorrection A m ⟨a⟩ φ hφ P'.toBase
    (P'.marking i) (P'.marking_comp_toBase i) (ν ≫ c.inv.left) v hb (by
      rw [← Category.assoc, ← hmark i, Category.assoc, hp]
      exact hx)
  have hpμ' := (he _ p _ hsq.w).trans hp
  let yobj : PrestableMap (pullback.snd sY b) n :=
    { curve := P'
      map := pullback.lift μ' P'.toBase hμ'sY
      w := pullback.lift_snd μ' P'.toBase hμ'sY }
  let y : MarkedMapObject sY b n := ⟨⟨yobj, hgen'⟩⟩
  obtain ⟨e, _, _⟩ := HodgeAtoms.HilbertGraph.exists_markedMapPull_iso sY n
    (Over.homMk (Spec.map φ) : Over.mk (Spec.map φ ≫ b) ⟶ Over.mk b) y x p (by exact hsq)
    (fun i => hmark i) (by
      show p ≫ (pullback.lift μ' P'.toBase hμ'sY ≫ pullback.fst sY b) =
        x.of.obj.map ≫ pullback.fst sY (Spec.map φ ≫ b)
      rw [pullback.lift_fst]
      exact hpμ')
  have := degreeStableMapProperty_closedUnderIso Y n β ⟨op (Over.mk (Spec.map φ ≫ b))⟩
  have hy : (degreeStableMapProperty Y n β).prop ⟨op (Over.mk b)⟩ y :=
    degreeStableMapProperty_of_surjective Y n β g y
      (((degreeStableMapProperty Y n β).prop _).prop_of_iso e.symm ξ.property)

  refine ⟨⟨y, hy⟩, ⟨ObjectProperty.isoMk _ e⟩, ?_⟩
  change P'.marking i ≫ pullback.lift μ' P'.toBase hμ'sY ≫ pullback.fst sY b = v
  rw [pullback.lift_fst]
  exact hm

end HodgeAtoms
