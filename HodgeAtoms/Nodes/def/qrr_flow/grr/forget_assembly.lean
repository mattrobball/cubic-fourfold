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
import HodgeAtoms.Nodes.«def».qrr_flow.grr.forgotten_glued
import HodgeAtoms.Nodes.«def».qrr_flow.grr.forget_collision
import HodgeAtoms.Nodes.«def».qrr_flow.grr.forget_transport
import HodgeAtoms.Nodes.«def».qrr_flow.grr.slice_induced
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

/-- A comparison cell with a strict representative gives a vertical isomorphism to its specified family. -/
theorem qrrStrictIso {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {Q R : StackOver B₀} (x : StackOver.Hom Q R) (u v : StackOver.Hom R M(Y,n,β))
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := R.X.toSchPseudofunctor) (G := M(Y,n,β).X.toSchPseudofunctor)) u.left v.left)
    (Z : Q.X.toSchPseudofunctor.CoGrothendieck ⥤ Fam(Y,n))
    (h : fam((show Q.toOver ⟶ M(Y,n,β).toOver from x ≫ v),Y,n,β) = Z) :
    ∃ c : fam((show Q.toOver ⟶ M(Y,n,β).toOver from x ≫ u),Y,n,β) ≅ Z,
      ∀ z, ∃ a, (c.hom.app z).base.left = eqToHom a := by
  have hh : Pseudofunctor.CoGrothendieck.map x.left ⋙ fam(v,Y,n,β) = Z := by
    refine Eq.trans ?_ h
    exact (congrArg (fun t => t ⋙ stableMapFamily Y n β)
      (Pseudofunctor.CoGrothendieck.map_comp_eq x.left v.left)).symm
  rw [← hh]
  obtain ⟨c,hc⟩ := cutGluingFamilyIso (Q := R) (Q' := Q) x v
    (show Q.toOver ⟶ M(Y,n,β).toOver from x ≫ u)
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) x.left e.symm)
  exact ⟨c,fun z => (hc z).1⟩

/-- After any base map the actual stabilization acts on families by the slice contraction up to a vertical isomorphism. -/
theorem qrrStabilizedIso (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (h : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let u := d(Y,n,β,h)
    ∀ {Q : StackOver B₀} (x : StackOver.Hom Q M(Y,n+1,β)),
    ∃ c : fam((show Q.toOver ⟶ M(Y,n,β).toOver from x ≫ u.2.1),Y,n,β) ≅
      (Pseudofunctor.CoGrothendieck.map x.left ⋙ sliceExtensionTotalComparison D(Y,n+1,β)) ⋙ red(Y,n,β,h),
      ∀ z, ∃ e, (c.hom.app z).base.left = eqToHom e := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro u Q x
  let V := qrrForgetSliceMap Y n β h
  exact qrrStrictIso (Q := Q) (R := M(Y,n+1,β)) x u.2.1 V.choose
    (Classical.choice V.choose_spec.1) _ (V.choose_spec.2 x)

/-- Stabilizing a gluing whose first mark lies on the left clutching bubble gives the gluing of the stabilized left map with the original right map. -/
theorem qrrForgetAssembly (Y : SmoothProjectiveComplexVariety)
    {n m k : ℕ} {i : Fin n} {j : Fin m} {e : OneNodeMarks i j ≃ Fin k}
    {p : OneNodeMarks i.succ j ≃ Fin (k+1)}
    (p0 : ∀ h, p (.inl ⟨0,h⟩) = 0)
    (pl : ∀ t : {t // t ≠ i}, ∀ h, p (.inl ⟨t.val.succ,h⟩) = (e (.inl t)).succ)
    (pr : ∀ t : {t // t ≠ j}, p (.inr t) = (e (.inr t)).succ)
    {β γ δ : H₂(Y)} (h : β ≠ 0 ∨ 3 ≤ n) (s : δ ≠ 0 ∨ 3 ≤ k)
    {Q : StackOver B₀} (x : StackOver.Hom Q M(Y,n+1,β)) (b : StackOver.Hom Q M(Y,m,γ))
    (g : StackOver.Hom Q M(Y,k+1,δ))
    (sec : ForgettingMarkedSection Y n β h i)
    (hx : ∀ z, (sec.hom.left.app ⟨op z.base⟩).toFunctor.essImage
      ((Pseudofunctor.CoGrothendieck.map x.left).obj z).fiber)
    (G : OneNodeCutGluing Y i.succ j p x b g) :
    Nonempty (OneNodeCutGluing Y i j e
      (show Q.toOver ⟶ M(Y,n,β).toOver from x ≫ d(Y,n,β,h).2.1) b
      (show Q.toOver ⟶ M(Y,k,δ).toOver from g ≫ d(Y,k,δ,s).2.1)) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  have := degreeStableMapProperty_isClosed Y k δ
  have := degreeStableMapProperty_isClosed Y (k+1) δ
  have := degreeStableMapProperty_isClosed Y m γ
  let A := Pseudofunctor.CoGrothendieck.map x.left ⋙ sliceExtensionTotalComparison D(Y,n+1,β)
  let B := Pseudofunctor.CoGrothendieck.map b.left ⋙ sliceExtensionTotalComparison D(Y,m,γ)
  let C := Pseudofunctor.CoGrothendieck.map g.left ⋙ sliceExtensionTotalComparison D(Y,k+1,δ)
  have H := qrrForgetCommuting Y p0 pl pr h s A B C
    fam(x,Y,n+1,β) fam(b,Y,m,γ) fam(g,Y,k+1,δ) (qrrFamilyAssoc x) (qrrFamilyAssoc b)
    (qrrFamilyAssoc g) G.glue G.baseLeft G.baseRight
    G.left_comm
    G.right_comm (fun z =>
      qrrForgetCollision Y n β h i sec ((Pseudofunctor.CoGrothendieck.map x.left).obj z) (hx z))
  let l := (qrrStabilizedIso Y n β h x).choose
  have hl := (qrrStabilizedIso Y n β h x).choose_spec
  let r := (qrrStabilizedIso Y k δ s g).choose
  have hr := (qrrStabilizedIso Y k δ s g).choose_spec
  refine qrrForgetTransport (Q := Q) (b := b) (i := i) (j := j) (e := e) (x := show Q.toOver ⟶ M(Y,n,β).toOver from x ≫ d(Y,n,β,h).2.1) (g := show Q.toOver ⟶ M(Y,k,δ).toOver from g ≫ d(Y,k,δ,s).2.1) (A ⋙ red(Y,n,β,h)) (C ⋙ red(Y,k,δ,s))
    l r hl hr H.choose H.choose_spec.1 H.choose_spec.2.1 (fun f => H.choose_spec.2.2.1 f)
    (fun f => by exact H.choose_spec.2.2.2 f)



end HodgeAtoms
