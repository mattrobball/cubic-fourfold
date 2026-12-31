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
import HodgeAtoms.Nodes.«def».qrr_flow.grr.forgotten_fixed
import HodgeAtoms.Nodes.«def».qrr_flow.grr.forget_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_fiber_contraction
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_point_arrow
import HodgeAtoms.Nodes.«def».qrr_flow.grr.forgotten_glued
import HodgeAtoms.Nodes.«def».qrr_flow.grr.forget_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_node_points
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

/-- Forgetting the extra marking of a section family gives a vertical arrow back to the starting family after arbitrary precomposition. -/
theorem qrrSectionReturn (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (h : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) (s : ForgettingMarkedSection Y n β h i)
    {Q : StackOver B₀} (x : StackOver.Hom Q M(Y,n,β)) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let w := show Q.toOver ⟶ M(Y,n+1,β).toOver from x ≫ s.hom
    let A := Pseudofunctor.CoGrothendieck.map w.left ⋙ sliceExtensionTotalComparison D(Y,n+1,β)
    ∀ z, ∃ f : (A ⋙ red(Y,n,β,h)).obj z ⟶ fam(x,Y,n,β).obj z,
      ∃ v, f.base.left = eqToHom v := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro w A z
  let u := d(Y,n,β,h).2.1
  obtain ⟨c⟩ := forgettingSection_retraction_iso Y n β h i s
  obtain ⟨a,ha⟩ := qrrStabilizedIso Y n β h w
  obtain ⟨b,hb⟩ := cutGluingFamilyIso (Q := Q) (Q' := Q) (𝟙 Q.toOver) x
    (show Q.toOver ⟶ M(Y,n,β).toOver from w ≫ u)
    ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) x.left) ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) x.left).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) x.left c.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) x.left s.hom.left u.left).symm)
  obtain ⟨p,hp⟩ := ha z
  obtain ⟨q,hq⟩ := (hb z).1
  have hi : (a.inv.app z).base.left = eqToHom p.symm := by
    apply (cancel_epi (eqToHom p)).mp
    rw [← hp]
    have eq : (a.hom.app z).base.left ≫ (a.inv.app z).base.left = 𝟙 _ :=
      congrArg (fun f => f.base.left) (a.hom_inv_id_app z)
    rw [eq,hp,eqToHom_trans,eqToHom_refl]
  exact ⟨a.inv.app z ≫ (b.app z).hom,p.symm.trans q,
    by rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, Over.comp_left,hi,hq,eqToHom_trans]⟩

/-- A glued extra mark on the contracting branch gives the chosen section of the original gluing over the same scheme. -/
theorem qrrMarkedGluePoint (Y : SmoothProjectiveComplexVariety)
    {n m k : ℕ} {i : Fin n} {j : Fin m} {e : OneNodeMarks i j ≃ Fin k}
    {p : OneNodeMarks i.succ j ≃ Fin (k+1)}
    (p0 : ∀ h, p (.inl ⟨0,h⟩) = 0)
    (pl : ∀ t : {t // t ≠ i}, ∀ h, p (.inl ⟨t.val.succ,h⟩) = (e (.inl t)).succ)
    (pr : ∀ t : {t // t ≠ j}, p (.inr t) = (e (.inr t)).succ)
    {β γ δ : H₂(Y)} (h : β ≠ 0 ∨ 3 ≤ n) (s : δ ≠ 0 ∨ 3 ≤ k) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    letI := degreeStableMapProperty_isClosed Y k δ
    letI := degreeStableMapProperty_isClosed Y (k+1) δ
    letI := degreeStableMapProperty_isClosed Y m γ
    ∀ (T : Scheme.{0}) (t : T ⟶ B₀)
      (a : D(Y,n+1,β).CoGrothendieck) (b : D(Y,m,γ).CoGrothendieck)
      (g : D(Y,k+1,δ).obj ⟨op (Over.mk t)⟩) (w : D(Y,k,δ).obj ⟨op (Over.mk t)⟩)
      (x : Fam(Y,n))
      (P : OneNodeGlued i.succ j p (inc(Y,n+1,β).obj a) (inc(Y,m,γ).obj b) ⟨Over.mk t,g.obj⟩)
      (H : OneNodeGlued i j e x (inc(Y,m,γ).obj b) ⟨Over.mk t,w.obj⟩),
      (∃ v, P.baseLeft.hom.left = eqToHom v) → (∃ v, P.baseRight.hom.left = eqToHom v) →
      (∃ v, H.baseLeft.hom.left = eqToHom v) → (∃ v, H.baseRight.hom.left = eqToHom v) →
      (∃ l : red(Y,n,β,h).obj a ⟶ x, ∃ v, l.base.left = eqToHom v) →
      let ρ := d(Y,n,β,h).2.2.2 a.base a.fiber
      let σ := d(Y,k,δ,s).2.2.2 (Over.mk t) g
      a.fiber.obj.of.obj.curve.marking 0 ≫ ρ = a.fiber.obj.of.obj.curve.marking i.succ ≫ ρ →
      ∀ v : T = x.base.left,
      ∃ ψ : (d(Y,k,δ,s).1.app ⟨op (Over.mk t)⟩).toFunctor.obj g ≅ w,
        g.obj.of.obj.curve.marking 0 ≫ σ ≫ ψ.hom.hom.iso.hom.hom.curve.hom =
          eqToHom v ≫ x.fiber.of.obj.curve.marking i ≫ H.left := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  have := degreeStableMapProperty_isClosed Y k δ
  have := degreeStableMapProperty_isClosed Y (k+1) δ
  have := degreeStableMapProperty_isClosed Y m γ
  intro T t a b g w x P H pa pb hx hy l ρ σ he v
  obtain ⟨l,r,hr⟩ := l
  obtain ⟨_,J,ja,jb,left,_⟩ := qrrForgottenGlued Y p0 pl pr h s a b ⟨Over.mk t,g⟩ P pa pb he
  obtain ⟨f,hf,hm⟩ := qrrMarkedGlueArrow J H l rfl ja jb hx hy ⟨r,hr⟩
  obtain ⟨ψ,hψ⟩ := qrrPointArrow Y k δ T t _ w f hf
  refine ⟨ψ,?_⟩
  obtain ⟨u,hu⟩ := pa
  have h0 := P.left_mark ⟨0,(Fin.succ_ne_zero i).symm⟩
  rw [p0,hu] at h0
  have m := (actualStabilizationStableRange_curve_and_fibers Y n β h).2.2.2 a.base a.fiber
  obtain ⟨_,_,mr,_⟩ := m
  have mi : a.fiber.obj.of.obj.curve.marking i.succ ≫ ρ =
      (red(Y,n,β,h).obj a).fiber.of.obj.curve.marking i := mr i
  rw [hψ]
  apply (cancel_epi (eqToHom u)).mp
  rw [← Category.assoc, ← h0,Category.assoc,← Category.assoc P.left,← left,
    Category.assoc ρ,← Category.assoc]
  change (a.fiber.obj.of.obj.curve.marking 0 ≫ ρ) ≫ _ = _
  rw [Category.assoc] at hm
  rw [he,mi,hm,hr,
    ← Category.assoc (eqToHom u),eqToHom_trans]

end HodgeAtoms
