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
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_glue_point
import HodgeAtoms.Nodes.«def».qrr_flow.grr.forget_collision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.presentation_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_class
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

local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)
/-- The family of stable maps of an object over the scheme `T`. -/
local notation "map(" Y "," n "," β ";" T "," m ")" => CategoryTheory.Functor.obj (stableMapFamily Y n β)
  (CategoryTheory.Functor.obj (Pseudofunctor.CoGrothendieck.ι (StackInGroupoids.toSchPseudofunctor (StackOver.X M(Y,n,β))) T) m)
/-- The glued extra-mark point and the distinguished node are isomorphic in the universal curve over each test scheme. -/
theorem qrrChosenFibre (Y : SmoothProjectiveComplexVariety)
    {n m k : ℕ} {i : Fin n} {j : Fin m} {e : OneNodeMarks i j ≃ Fin k}
    {p : OneNodeMarks i.succ j ≃ Fin (k+1)}
    (p0 : ∀ h, p (.inl ⟨0,h⟩) = 0)
    (pl : ∀ t : {t // t ≠ i}, ∀ h, p (.inl ⟨t.val.succ,h⟩) = (e (.inl t)).succ)
    (pr : ∀ t : {t // t ≠ j}, p (.inr t) = (e (.inr t)).succ)
    {β γ δ : H₂(Y)} (h : β ≠ 0 ∨ 3 ≤ n) (s : δ ≠ 0 ∨ 3 ≤ k)
    {hM : IsDeligneMumford M(Y,k,δ).X} (W : StableMapMarkedCotangentPresentation Y k δ hM)
    (K : M(Y,k+1,δ).X.toSchPseudofunctor ⟶ W.U.toSchPseudofunctor)
    (hk : QrrMarkedPointLaw Y k δ s W K) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    letI := degreeStableMapProperty_isClosed Y k δ
    letI := degreeStableMapProperty_isClosed Y (k+1) δ
    letI := degreeStableMapProperty_isClosed Y m γ
    ∀ (T : Scheme.{0})
      (a : D(Y,n+1,β).CoGrothendieck) (b : D(Y,m,γ).CoGrothendieck)
      (g : M(Y,k+1,δ).X.toSchPseudofunctor.obj ⟨op T⟩) (w : M(Y,k,δ).X.toSchPseudofunctor.obj ⟨op T⟩)
      (x : Fam(Y,n))
      (P : OneNodeGlued i.succ j p (inc(Y,n+1,β).obj a) (inc(Y,m,γ).obj b) map(Y,k+1,δ;T,g))
      (H : OneNodeGlued i j e x (inc(Y,m,γ).obj b) map(Y,k,δ;T,w)),
      (∃ v, P.baseLeft.hom.left = eqToHom v) → (∃ v, P.baseRight.hom.left = eqToHom v) →
      (∃ v, H.baseLeft.hom.left = eqToHom v) → (∃ v, H.baseRight.hom.left = eqToHom v) →
      (∃ l : red(Y,n,β,h).obj a ⟶ x, ∃ v, l.base.left = eqToHom v) →
      let ρ := d(Y,n,β,h).2.2.2 a.base a.fiber
      a.fiber.obj.of.obj.curve.marking 0 ≫ ρ = a.fiber.obj.of.obj.curve.marking i.succ ≫ ρ →
        ∀ (v : T = x.base.left) (z : W.U.toSchPseudofunctor.obj ⟨op T⟩),
      (∃ h, (eqToHom v ≫ x.fiber.of.obj.curve.marking i ≫ H.left) ≫
        (map(Y,k,δ;T,w)).fiber.of.obj.curve.toBase = eqToHom h) →
      (∀ (t : T ⟶ B₀) (ξ : D(Y,k,δ).obj ⟨op (Over.mk t)⟩)
        (_ : w = SliceExtension.mk (F := D(Y,k,δ)) t ξ)
        (r : T ⟶ ξ.obj.of.obj.curve.total) (hr : r ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T)
        (_ : HEq r (x.fiber.of.obj.curve.marking i ≫ H.left)),
        Nonempty (@Iso ((W.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) _ (ULiftHom.objUp.{1,1} z)
          ((W.eU.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk (F := (tautologicalCurve Y k δ).1) t
            (tautologicalCurvePoint Y k δ (Over.mk t) (ULiftHom.objUp.{1,1} ξ) r hr))))) →
      Nonempty (z ≅ at(K,T).obj g) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  have := degreeStableMapProperty_isClosed Y k δ
  have := degreeStableMapProperty_isClosed Y (k+1) δ
  have := degreeStableMapProperty_isClosed Y m γ
  intro T a b g w x P H pa pb hx hy l ρ he v z hb hw
  obtain ⟨t,η,rfl⟩ := presentationPoints_decomp (Y := Y) (n := k) (β := δ) T w
  obtain ⟨t',ζ,rfl⟩ := presentationPoints_decomp (Y := Y) (n := k+1) (β := δ) T g
  have ht : Over.mk t = Over.mk t' := (qrrOverEq H.baseRight hy).symm.trans (qrrOverEq P.baseRight pb)
  have inj : ∀ A B : Over B₀, A = B → HEq A.hom B.hom := by intros A B e; subst B; rfl
  have et : t = t' := eq_of_heq (inj _ _ ht)
  subst t'
  let r := eqToHom v ≫ x.fiber.of.obj.curve.marking i ≫ H.left
  obtain ⟨_,hr⟩ := hb
  have hr : r ≫ η.obj.of.obj.curve.toBase = 𝟙 T := hr
  obtain ⟨ψ,hψ⟩ := qrrMarkedGluePoint Y p0 pl pr h s T t a b ζ η x P H pa pb hx hy l he v
  obtain ⟨a'⟩ := qrrMarkedSectionPoint Y k δ s W K hk T t ζ η ψ r hr hψ
  obtain ⟨b'⟩ := hw t η rfl r hr (eqToHom_comp_heq _ _)
  exact nonempty_iso_of_objUp ⟨b' ≪≫ a'.symm⟩

/-- For the wide gluing along the marked section, the image in the marked universal curve agrees objectwise with the node of the original gluing. -/
theorem qrrChosenPoint (Y : SmoothProjectiveComplexVariety)
    {n m k : ℕ} {i : Fin n} {j : Fin m} {e : OneNodeMarks i j ≃ Fin k}
    {p : OneNodeMarks i.succ j ≃ Fin (k+1)}
    (p0 : ∀ h, p (.inl ⟨0,h⟩) = 0)
    (pl : ∀ t : {t // t ≠ i}, ∀ h, p (.inl ⟨t.val.succ,h⟩) = (e (.inl t)).succ)
    (pr : ∀ t : {t // t ≠ j}, p (.inr t) = (e (.inr t)).succ)
    {β γ δ : H₂(Y)} (h : β ≠ 0 ∨ 3 ≤ n) (s : δ ≠ 0 ∨ 3 ≤ k)
    {hM : IsDeligneMumford M(Y,k,δ).X} (W : StableMapMarkedCotangentPresentation Y k δ hM)
    (K : M(Y,k+1,δ).X.toSchPseudofunctor ⟶ W.U.toSchPseudofunctor)
    (hk : QrrMarkedPointLaw Y k δ s W K)
    {Q : StackOver B₀} {x : StackOver.Hom Q M(Y,n,β)} {y : StackOver.Hom Q M(Y,m,γ)}
    {w : StackOver.Hom Q M(Y,k,δ)} {g : StackOver.Hom Q M(Y,k+1,δ)}
    (sec : ForgettingMarkedSection Y n β h i)
    (G : OneNodeCutGluing Y i j e x y w)
    (P : OneNodeCutGluing Y i.succ j p (show Q.toOver ⟶ M(Y,n+1,β).toOver from x ≫ sec.hom) y g)
    {ν : StackInGroupoids.Hom Q.X W.U} (hν : G.IsNode W ν)
    (T : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op T⟩) :
    Nonempty (at(ν,T).obj z ≅ at(K,T).obj (at(g.left,T).obj z)) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  have := degreeStableMapProperty_isClosed Y m γ
  let a := show Q.toOver ⟶ M(Y,n+1,β).toOver from x ≫ sec.hom
  let A := Pseudofunctor.CoGrothendieck.map a.left
  let B := Pseudofunctor.CoGrothendieck.map y.left
  let c : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨T,z⟩
  refine qrrChosenFibre Y p0 pl pr h s W K hk T
    ((sliceExtensionTotalComparison D(Y,n+1,β)).obj (A.obj c))
    ((sliceExtensionTotalComparison D(Y,m,γ)).obj (B.obj c))
    _ (at(w.left,T).obj z) (fam(x,Y,n,β).obj c) (P.glue c) (G.glue c)
    (P.baseLeft c) (P.baseRight c) (G.baseLeft c) (G.baseRight c)
    (qrrSectionReturn Y n β h i sec x c) ?_ _ _ (G.node_toBase T z) ?_
  · exact qrrForgetCollision Y n β h i sec (A.obj c)
      ⟨(at(x.left,T)).obj z,⟨Iso.refl _⟩⟩
  · intro t ξ e r hr he
    exact (nonempty_iso_uliftHom_iff ((W.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩)).1
      (hν.point (Over.mk t) z ξ e r hr he)

end HodgeAtoms
