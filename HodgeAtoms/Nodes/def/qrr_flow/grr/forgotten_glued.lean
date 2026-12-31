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

/-- Contracting the extra mark in a glued family gives gluing of the stabilized left branch and the unchanged right branch. -/
theorem qrrForgottenGlued (Y : SmoothProjectiveComplexVariety)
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
    ∀ (a : D(Y,n+1,β).CoGrothendieck) (b : D(Y,m,γ).CoGrothendieck)
      (g : D(Y,k+1,δ).CoGrothendieck)
      (P : OneNodeGlued i.succ j p (inc(Y,n+1,β).obj a) (inc(Y,m,γ).obj b) (inc(Y,k+1,δ).obj g)),
      (∃ v, P.baseLeft.hom.left = eqToHom v) → (∃ v, P.baseRight.hom.left = eqToHom v) →
      let ρ := d(Y,n,β,h).2.2.2 a.base a.fiber
      let σ := d(Y,k,δ,s).2.2.2 g.base g.fiber
      a.fiber.obj.of.obj.curve.marking 0 ≫ ρ = a.fiber.obj.of.obj.curve.marking i.succ ≫ ρ →
      Epi ρ ∧ ∃ H : OneNodeGlued i j e (red(Y,n,β,h).obj a) (inc(Y,m,γ).obj b) (red(Y,k,δ,s).obj g),
        (∃ v, H.baseLeft.hom.left = eqToHom v) ∧ (∃ v, H.baseRight.hom.left = eqToHom v) ∧
        ρ ≫ H.left = P.left ≫ σ ∧ H.right = P.right ≫ σ := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  have := degreeStableMapProperty_isClosed Y k δ
  have := degreeStableMapProperty_isClosed Y (k+1) δ
  have := degreeStableMapProperty_isClosed Y m γ
  rintro ⟨A,a⟩ ⟨B,b⟩ ⟨S,g⟩ P el er
  have l : A = S := qrrOverEq P.baseLeft el
  have r : B = S := qrrOverEq P.baseRight er
  subst A B
  obtain ⟨v,hv⟩ := el
  obtain ⟨w,hw⟩ := er
  have hl : P.baseLeft = Iso.refl S := Iso.ext (Over.OverMorphism.ext hv)
  have hr : P.baseRight = Iso.refl S := Iso.ext (Over.OverMorphism.ext hw)
  obtain ⟨br,vr,mr,fr⟩ := (actualStabilizationStableRange_curve_and_fibers Y n β h).2.2.2 S a
  obtain ⟨bs,vs,ms,fs⟩ := (actualStabilizationStableRange_curve_and_fibers Y k δ s).2.2.2 S g
  let x := (d(Y,n,β,h).1.app ⟨op S⟩).toFunctor.obj a
  let y := (d(Y,k,δ,s).1.app ⟨op S⟩).toFunctor.obj g
  have cf := isForgottenMarkFiberContraction_of_extraMarkFiberDescription
    a.obj.of.obj x.obj.of.obj a.obj.of.property x.obj.of.property
    (degreeStableMapProperty_stable x.property) _ br _ _ fr
  have cg := isForgottenMarkFiberContraction_of_extraMarkFiberDescription
    g.obj.of.obj y.obj.of.obj g.obj.of.property y.obj.of.property
    (degreeStableMapProperty_stable y.property) _ bs _ _ fs
  exact qrrForgottenFixed Y p0 pl pr S a.obj b.obj g.obj x.obj y.obj P hl hr
    _ _ br bs vr vs mr ms cf cg

/-- Naturality of two contraction squares and an epimorphic left contraction imply naturality of the descended inclusions. -/
theorem qrrForgetStep {X X' A A' G G' C C' B B' : Scheme.{0}}
    (r : X ⟶ A) (r' : X' ⟶ A') (s : G ⟶ C) (s' : G' ⟶ C') [Epi r]
    (x : X ⟶ G) (x' : X' ⟶ G') (a : A ⟶ C) (a' : A' ⟶ C')
    (u : B ⟶ G) (u' : B' ⟶ G') (v : B ⟶ C) (v' : B' ⟶ C')
    (m : A ⟶ A') (n : X ⟶ X') (p : C ⟶ C') (q : G ⟶ G') (b : B ⟶ B')
    (h : r ≫ a = x ≫ s) (h' : r' ≫ a' = x' ≫ s')
    (k : v = u ≫ s) (k' : v' = u' ≫ s')
    (hm : r ≫ m = n ≫ r') (hp : s ≫ p = q ≫ s')
    (hl : x ≫ q = n ≫ x') (hr : u ≫ q = b ≫ u') :
    a ≫ p = m ≫ a' ∧ v ≫ p = b ≫ v' := by
  constructor
  · apply (cancel_epi r).mp
    rw [← Category.assoc,h,Category.assoc,hp,← Category.assoc,hl,
      Category.assoc,← h',← Category.assoc,← hm,Category.assoc]
  · rw [k,k',Category.assoc,hp,← Category.assoc,hr,Category.assoc]

/-- Objectwise contraction of a glued family is compatible with all arrows of the parameter category. -/
theorem qrrForgetCommuting (Y : SmoothProjectiveComplexVariety)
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
    ∀ {W : Type 1} [Category.{0} W]
      (A : W ⥤ D(Y,n+1,β).CoGrothendieck) (B : W ⥤ D(Y,m,γ).CoGrothendieck)
      (C : W ⥤ D(Y,k+1,δ).CoGrothendieck)
      (U : W ⥤ Fam(Y,n+1)) (V : W ⥤ Fam(Y,m)) (R : W ⥤ Fam(Y,k+1)),
      U = (A ⋙ inc(Y,n+1,β)) → V = (B ⋙ inc(Y,m,γ)) → R = (C ⋙ inc(Y,k+1,δ)) →
      ∀ (P : ∀ z, OneNodeGlued i.succ j p (U.obj z) (V.obj z)
        (R.obj z)),
      (∀ z, ∃ v, (P z).baseLeft.hom.left = eqToHom v) →
      (∀ z, ∃ v, (P z).baseRight.hom.left = eqToHom v) →
      (∀ {z w} (f : z ⟶ w), (P z).left ≫ markedMapCurveMap (R.map f) =
        markedMapCurveMap (U.map f) ≫ (P w).left) →
      (∀ {z w} (f : z ⟶ w), (P z).right ≫ markedMapCurveMap (R.map f) =
        markedMapCurveMap (V.map f) ≫ (P w).right) →
      (∀ z, let a := A.obj z
            let ρ := d(Y,n,β,h).2.2.2 a.base a.fiber
            a.fiber.obj.of.obj.curve.marking 0 ≫ ρ = a.fiber.obj.of.obj.curve.marking i.succ ≫ ρ) →
      ∃ H : ∀ z, OneNodeGlued i j e ((A ⋙ red(Y,n,β,h)).obj z)
          (V.obj z) ((C ⋙ red(Y,k,δ,s)).obj z),
        (∀ z, ∃ v, (H z).baseLeft.hom.left = eqToHom v) ∧
        (∀ z, ∃ v, (H z).baseRight.hom.left = eqToHom v) ∧
        (∀ {z w} (f : z ⟶ w), (H z).left ≫ markedMapCurveMap ((C ⋙ red(Y,k,δ,s)).map f) =
          markedMapCurveMap ((A ⋙ red(Y,n,β,h)).map f) ≫ (H w).left) ∧
        (∀ {z w} (f : z ⟶ w), (H z).right ≫ markedMapCurveMap ((C ⋙ red(Y,k,δ,s)).map f) =
          markedMapCurveMap (V.map f) ≫ (H w).right) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  have := degreeStableMapProperty_isClosed Y k δ
  have := degreeStableMapProperty_isClosed Y (k+1) δ
  have := degreeStableMapProperty_isClosed Y m γ
  intro W _ A B C U V R hU hV hR
  subst U V R
  intro P plb prb left right he
  have H := fun z => qrrForgottenGlued Y p0 pl pr h s (A.obj z) (B.obj z) (C.obj z)
    (P z) (plb z) (prb z) (he z)
  let J := fun z => (H z).2.choose
  refine ⟨J,fun z => (H z).2.choose_spec.1,fun z => (H z).2.choose_spec.2.1,?_⟩
  have both := fun {z w} (f : z ⟶ w) => @qrrForgetStep _ _ _ _ _ _ _ _ _ _
    _ _ _ _ (H z).1 _ _ _ _ _ _ _ _ _ _ _ _ _
    (H z).2.choose_spec.2.2.1 (H w).2.choose_spec.2.2.1
    (H z).2.choose_spec.2.2.2 (H w).2.choose_spec.2.2.2
    (qrrForgetNatural Y n β h (A.map f)) (qrrForgetNatural Y k δ s (C.map f))
    (left f) (right f)
  exact ⟨fun f => (both f).1,fun f => (both f).2⟩

/-- The stable map family along a stack map factors through the degree subcategory. -/
theorem qrrFamilyAssoc {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {Q : StackOver B₀} (x : StackOver.Hom Q M(Y,n,β)) :
    letI := degreeStableMapProperty_isClosed Y n β
    fam(x,Y,n,β) = (Pseudofunctor.CoGrothendieck.map x.left ⋙
      sliceExtensionTotalComparison D(Y,n,β)) ⋙ inc(Y,n,β) := by
  have := degreeStableMapProperty_isClosed Y n β
  exact (Functor.assoc (Pseudofunctor.CoGrothendieck.map x.left)
    (sliceExtensionTotalComparison D(Y,n,β)) inc(Y,n,β)).symm

end HodgeAtoms
