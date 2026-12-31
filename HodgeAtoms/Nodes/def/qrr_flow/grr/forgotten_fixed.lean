module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.iff.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.postcomp_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
import HodgeAtoms.Nodes.«def».qrr_flow.grr.stable_point_iso
import HodgeAtoms.Nodes.«def».qrr_flow.tautological_point.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.vertical_slice_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.section_pairing
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
import HodgeAtoms.Nodes.«def».qrr_flow.grr.section_postcomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model_transport
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.contract_pushout
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.contraction
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "D(" Y "," n "," β ")" => (degreeStableMapProperty Y n β).fullsubcategory


local notation "d(" F "," n "," β "," s ")" => (actualStabilizationStableRange F n β s).2.val
local notation "inc(" F "," n "," β ")" => Pseudofunctor.CoGrothendieck.map (degreeStableMapProperty F n β).ι
local notation "red(" F "," n "," β "," s ")" =>
  Pseudofunctor.CoGrothendieck.map d(F,n,β,s).1 ⋙ inc(F,n,β)
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
local notation "Fam(" Y "," n ")" => Pseudofunctor.CoGrothendieck
  (markedMapSlicePseudofunctor (SmoothProjectiveComplexVariety.structureMap Y) n)

/-- An isomorphism of test schemes over a base carried by transport along an equality identifies the test objects. -/
theorem qrrOverEq {S : Scheme.{0}} {A B : Over S} (e : A ≅ B)
    (h : ∃ v, e.hom.left = eqToHom v) : A = B := by
  rcases A with ⟨A,⟨⟨⟩⟩,a⟩
  rcases B with ⟨B,⟨⟨⟩⟩,b⟩
  obtain ⟨v,hv⟩ := h
  change A = B at v
  subst B
  have hw := Over.w e.hom
  rw [hv, eqToHom_refl, Category.id_comp] at hw
  change b = a at hw
  subst b
  rfl

/-- On one test scheme, contraction at a marking colliding with the clutching section yields a marked pushout with unchanged right piece. -/
theorem qrrForgottenFixed (Y : SmoothProjectiveComplexVariety)
    {n m k : ℕ} {i : Fin n} {j : Fin m} {e : OneNodeMarks i j ≃ Fin k}
    {p : OneNodeMarks i.succ j ≃ Fin (k+1)}
    (p0 : ∀ h, p (.inl ⟨0,h⟩) = 0)
    (pl : ∀ t : {t // t ≠ i}, ∀ h, p (.inl ⟨t.val.succ,h⟩) = (e (.inl t)).succ)
    (pr : ∀ t : {t // t ≠ j}, p (.inr t) = (e (.inr t)).succ)
    (S : Over B₀)
    (a : MarkedMapObject Y.structureMap S.hom (n+1))
    (b : MarkedMapObject Y.structureMap S.hom m)
    (g : MarkedMapObject Y.structureMap S.hom (k+1))
    (x : MarkedMapObject Y.structureMap S.hom n)
    (y : MarkedMapObject Y.structureMap S.hom k)
    (P : OneNodeGlued (sY := Y.structureMap) i.succ j p ⟨S,a⟩ ⟨S,b⟩ ⟨S,g⟩)
    (el : P.baseLeft = Iso.refl S) (er : P.baseRight = Iso.refl S)
    (ρ : a.of.obj.curve.total ⟶ x.of.obj.curve.total)
    (σ : g.of.obj.curve.total ⟶ y.of.obj.curve.total)
    (hr : ρ ≫ x.of.obj.curve.toBase = a.of.obj.curve.toBase)
    (hs : σ ≫ y.of.obj.curve.toBase = g.of.obj.curve.toBase)
    (vr : ρ ≫ x.of.obj.map = a.of.obj.map) (vs : σ ≫ y.of.obj.map = g.of.obj.map)
    (mr : ∀ t : Fin n, a.of.obj.curve.marking t.succ ≫ ρ = x.of.obj.curve.marking t)
    (ms : ∀ t : Fin k, g.of.obj.curve.marking t.succ ≫ σ = y.of.obj.curve.marking t)
    (hf : IsForgottenMarkFiberContraction a.of.obj x.of.obj 0 ρ hr)
    (hg : IsForgottenMarkFiberContraction g.of.obj y.of.obj 0 σ hs)
    (he : a.of.obj.curve.marking 0 ≫ ρ = a.of.obj.curve.marking i.succ ≫ ρ) :
    Epi ρ ∧ ∃ H : OneNodeGlued (sY := Y.structureMap) i j e ⟨S,x⟩ ⟨S,b⟩ ⟨S,y⟩,
      (∃ v, H.baseLeft.hom.left = eqToHom v) ∧ (∃ v, H.baseRight.hom.left = eqToHom v) ∧
      ρ ≫ H.left = P.left ≫ σ ∧ H.right = P.right ≫ σ := by
  have pp := P.isPushout
  have bl := P.left_base
  have br := P.right_base
  have ml := P.left_mark
  have mb := P.right_mark
  simp only [el, er, Iso.refl_inv, Iso.refl_hom, Over.id_left, Category.id_comp,
    Category.comp_id] at pp bl br ml mb
  have vl : P.left ≫ g.of.obj.map = a.of.obj.map := by
    apply pullback.hom_ext
    · rw [Category.assoc]; exact P.left_map
    · rw [Category.assoc, g.of.obj.w, a.of.obj.w]; exact bl
  have vb : P.right ≫ g.of.obj.map = b.of.obj.map := by
    apply pullback.hom_ext
    · rw [Category.assoc]; exact P.right_map
    · rw [Category.assoc, g.of.obj.w, b.of.obj.w]; exact br
  have hl := P.closed.2.1
  have hb := P.closed.2.2
  have ne : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  have h0 := ml ⟨0,ne⟩
  rw [p0] at h0
  obtain ⟨u,hu,hp⟩ := qrrContractPushout i.succ j p a.of.obj b.of.obj a.of.property
    b.of.property g.of.obj g.of.property P.left P.right pp vl vb ml mb h0 ne
    x.of.obj y.of.obj x.of.property y.of.property ρ σ hf hg he
  have : Epi ρ := mixedForgetEpi hf a.of.property x.of.property
  refine ⟨this, ⟨Iso.refl S, Iso.refl S, u, P.right ≫ σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, hu, rfl⟩
  · rw [mr] at hp
    simpa only [Iso.refl_inv, Over.id_left, Category.id_comp] using hp
  · change u ≫ y.of.obj.curve.toBase = x.of.obj.curve.toBase ≫ 𝟙 _
    rw [Category.comp_id, ← cancel_epi ρ, ← Category.assoc, hu, Category.assoc, hs, hr]
    exact bl
  · change (P.right ≫ σ) ≫ y.of.obj.curve.toBase = b.of.obj.curve.toBase ≫ 𝟙 _
    rw [Category.comp_id, Category.assoc, hs]
    exact br
  · change u ≫ y.of.obj.map ≫ pullback.fst Y.structureMap S.hom = x.of.obj.map ≫ _
    rw [← cancel_epi ρ, ← Category.assoc, hu, Category.assoc, ← Category.assoc σ, vs,
      ← Category.assoc, vl, ← Category.assoc, vr]
  · change (P.right ≫ σ) ≫ y.of.obj.map ≫ pullback.fst Y.structureMap S.hom = b.of.obj.map ≫ _
    rw [Category.assoc, ← Category.assoc σ, vs, ← Category.assoc, vb]
  · intro t
    have h := ml ⟨t.val.succ, fun h => t.property (Fin.succ_injective _ h)⟩
    rw [pl t] at h
    change x.of.obj.curve.marking t.val ≫ u = 𝟙 _ ≫ y.of.obj.curve.marking _
    rw [Category.id_comp, ← mr, Category.assoc, hu, ← Category.assoc, h, ms]
  · intro t
    have h := mb t
    rw [pr] at h
    change b.of.obj.curve.marking t.val ≫ P.right ≫ σ = 𝟙 _ ≫ y.of.obj.curve.marking _
    rw [Category.id_comp, ← Category.assoc, h, ms]

end HodgeAtoms
