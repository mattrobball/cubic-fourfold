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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stabilization_projection
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
import HodgeAtoms.Nodes.«def».qrr_flow.grr.section_postcomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model_transport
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

/-- Natural gluing of families transports to the stable-map stacks along vertical comparisons of the first and glued families. -/
theorem qrrForgetTransport {Y : SmoothProjectiveComplexVariety}
    {n m k : ℕ} {β γ δ : H₂(Y)} {i : Fin n} {j : Fin m} {e : OneNodeMarks i j ≃ Fin k}
    {Q : StackOver B₀} {x : StackOver.Hom Q M(Y,n,β)} {b : StackOver.Hom Q M(Y,m,γ)}
    {g : StackOver.Hom Q M(Y,k,δ)}
    (X : Q.X.toSchPseudofunctor.CoGrothendieck ⥤ Fam(Y,n))
    (G : Q.X.toSchPseudofunctor.CoGrothendieck ⥤ Fam(Y,k))
    (l : fam(x,Y,n,β) ≅ X) (r : fam(g,Y,k,δ) ≅ G)
    (hl : ∀ z, ∃ e, (l.hom.app z).base.left = eqToHom e)
    (hr : ∀ z, ∃ e, (r.hom.app z).base.left = eqToHom e)
    (H : ∀ z, OneNodeGlued i j e (X.obj z) (fam(b,Y,m,γ).obj z) (G.obj z))
    (hL : ∀ z, ∃ p, (H z).baseLeft.hom.left = eqToHom p)
    (hR : ∀ z, ∃ p, (H z).baseRight.hom.left = eqToHom p)
    (L : ∀ {z w} (f : z ⟶ w), (H z).left ≫ markedMapCurveMap (G.map f) =
      markedMapCurveMap (X.map f) ≫ (H w).left)
    (R : ∀ {z w} (f : z ⟶ w), (H z).right ≫ markedMapCurveMap (G.map f) =
      markedMapCurveMap (fam(b,Y,m,γ).map f) ≫ (H w).right) :
    Nonempty (OneNodeCutGluing Y i j e x b g) := by
  have ht := fun z => (H z).transport (l.app z) (Iso.refl _) (r.symm.app z)
  choose glue hbase hleft hright using ht
  have hinv : ∀ z, ∃ (er : (fam(g,Y,k,δ).obj z).base.left = (G.obj z).base.left),
      (r.inv.app z).base.left = eqToHom er.symm := by
    intro z
    obtain ⟨er, her⟩ := hr z
    refine ⟨er, ?_⟩
    have h2 : (r.hom.app z).base.left ≫ (r.inv.app z).base.left = 𝟙 _ :=
      congrArg (fun t => t.base.left) (r.app z).hom_inv_id
    have h3 : eqToHom er ≫ (r.inv.app z).base.left = 𝟙 _ := by
      rw [← her]; exact h2
    refine (cancel_epi (eqToHom er)).mp ?_
    rw [h3, eqToHom_trans, Subsingleton.elim (er.trans er.symm) rfl, eqToHom_refl]
  refine ⟨⟨glue, ?_, ?_, ?_, ?_⟩⟩
  · intro z
    obtain ⟨el, hel⟩ := hl z
    obtain ⟨p, hp⟩ := hL z
    obtain ⟨er, hrinv⟩ := hinv z
    have hlu : ((l.app z).hom).base.left = eqToHom el := hel
    have hru : ((r.symm.app z).hom).base.left = eqToHom er.symm := hrinv
    refine ⟨el.trans (p.trans er.symm), ?_⟩
    rw [congrArg (·.left) (hbase z).1]
    simp only [Over.comp_left, hlu, hp, hru, eqToHom_trans]
  · intro z
    obtain ⟨p, hp⟩ := hR z
    obtain ⟨er, hrinv⟩ := hinv z
    have hru : ((r.symm.app z).hom).base.left = eqToHom er.symm := hrinv
    have hid : ((Iso.refl (fam(b,Y,m,γ).obj z)).hom).base.left = 𝟙 _ := rfl
    refine ⟨p.trans er.symm, ?_⟩
    rw [congrArg (·.left) (hbase z).2]
    simp only [Over.comp_left, hid, hp, hru, eqToHom_trans, Category.id_comp]
  · intro z w f
    have ha := congrArg markedMapCurveMap (l.hom.naturality f)
    rw [markedMapCurveMap_comp, markedMapCurveMap_comp] at ha
    have hrinv := congrArg markedMapCurveMap (r.inv.naturality f)
    rw [markedMapCurveMap_comp, markedMapCurveMap_comp] at hrinv
    rw [hleft z, hleft w]
    simpa only [Category.assoc, Iso.app_hom, Iso.symm_hom] using
      cutGluingNaturality ha (L f) hrinv
  · intro z w f
    have hrinv := congrArg markedMapCurveMap (r.inv.naturality f)
    rw [markedMapCurveMap_comp, markedMapCurveMap_comp] at hrinv
    have ha : markedMapCurveMap (fam(b,Y,m,γ).map f) ≫
          markedMapCurveMap (𝟙 (fam(b,Y,m,γ).obj w)) =
        markedMapCurveMap (𝟙 (fam(b,Y,m,γ).obj z)) ≫
          markedMapCurveMap (fam(b,Y,m,γ).map f) := by
      rw [markedMapCurveMap_id, markedMapCurveMap_id, Category.comp_id, Category.id_comp]
    rw [hright z, hright w]
    simpa only [Category.assoc, Iso.refl_hom, Iso.app_hom, Iso.symm_hom] using
      cutGluingNaturality ha (R f) hrinv

end HodgeAtoms
