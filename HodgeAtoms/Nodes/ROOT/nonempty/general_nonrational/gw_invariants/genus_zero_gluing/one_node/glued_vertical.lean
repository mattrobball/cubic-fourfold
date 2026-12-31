module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open MarkedCurveSections

/-- The identification of a stable domain with a marked curve transports vertical
arrows to isomorphisms of schemes, faithfully on the marked curve factor. -/
theorem verticalCurveTransport {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)}
    {n : ℕ} {T : PrestableTheory Y n β} (m : T.CurveModel)
    {D : StackInGroupoids.{0}} (a : StackInGroupoids.Hom D T.B)
    {S : Scheme.{0}} {d d' : D.toSchPseudofunctor.obj ⟨op S⟩}
    {x x' : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op S⟩}
    (b : (T.p.app ⟨op S⟩).toFunctor.obj x ⟶ (a.app ⟨op S⟩).toFunctor.obj d)
    (b' : (T.p.app ⟨op S⟩).toFunctor.obj x' ⟶ (a.app ⟨op S⟩).toFunctor.obj d') :
    let z := CoGrothendieck.mk S x
    let z' := CoGrothendieck.mk S x'
    let E := (m.total z).inv ≫ (m.familyMap b).hom
    let E' := (m.total z').inv ≫ (m.familyMap b').hom
    ∃ L : (d ⟶ d') → ((stableMapCurve Y n β).obj z ≅ (stableMapCurve Y n β).obj z'),
      IsIso E ∧ IsIso E' ∧
      (∀ u, yoneda.map (L u).hom ≫ E' = E ≫ HodgeAtoms.markedCurveTotalMap
        ((CoGrothendieck.map (a.vcomp m.b)).map ((CoGrothendieck.ι _ S).map u))) ∧
      (∀ u v, (L u).hom = (L v).hom →
        (a.app ⟨op S⟩).toFunctor.map u = (a.app ⟨op S⟩).toFunctor.map v) ∧
      ∀ (f : x ⟶ x') (u : d ⟶ d'),
        (T.p.app ⟨op S⟩).toFunctor.map f ≫ b' = b ≫ (a.app ⟨op S⟩).toFunctor.map u →
        (L u).hom = (stableMapCurve Y n β).map ((CoGrothendieck.ι _ S).map f) := by
  intro z z' E E'
  let B := (m.b.app ⟨op S⟩).toFunctor
  let A := (a.app ⟨op S⟩).toFunctor
  have comp {r s t : T.B.toSchPseudofunctor.obj ⟨op S⟩} (p : r ⟶ s) (q : s ⟶ t) :
      (m.familyMap (p ≫ q)).hom = (m.familyMap p).hom ≫ (m.familyMap q).hom := by
    simp [CurveStackModel.familyMap, familyHom_comp]
  have iso {r s : T.B.toSchPseudofunctor.obj ⟨op S⟩} (p : r ⟶ s) :
      IsIso (m.familyMap p).hom := by
    refine ⟨⟨(m.familyMap (inv p)).hom, ?_, ?_⟩⟩ <;>
      rw [← comp] <;> simp [CurveStackModel.familyMap, familyHom_id]
  haveI := iso b
  haveI := iso b'
  haveI : IsIso E := by unfold E; infer_instance
  haveI : IsIso E' := by unfold E'; infer_instance
  let L := fun u : d ⟶ d' => yoneda.preimageIso
    (asIso E ≪≫ @asIso _ _ _ _ (m.familyMap (A.map u)).hom (iso _) ≪≫ (asIso E').symm)
  have eq (u : d ⟶ d') : yoneda.map (L u).hom ≫ E' = E ≫ (m.familyMap (A.map u)).hom := by
    simp [L]
  refine ⟨L, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro u
    rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, HodgeAtoms.markedCurveTotalMap_ι]
    exact eq u
  · intro u v h
    haveI := m.base_equiv ⟨op S⟩
    apply (B.prod' (T.theory.b.app ⟨op S⟩).toFunctor).map_injective
    apply Prod.ext
    · apply familyHom_injective (B.map (A.map u)) (B.map (A.map v))
      apply (cancel_epi E).mp
      exact (eq u).symm.trans ((congrArg (fun f => yoneda.map f ≫ E') h).trans (eq v))
    · exact HodgeAtoms.schemeStack_hom_subsingleton (S := Spec (.of ℂ)) ⟨op S⟩ _ _
  · intro f u h
    have t := m.total_map ((CoGrothendieck.ι _ S).map f)
    rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, HodgeAtoms.markedCurveTotalMap_ι] at t
    have ht : (m.familyMap ((T.p.app ⟨op S⟩).toFunctor.map f)).hom ≫ (m.total z').hom =
        (m.total z).hom ≫ yoneda.map ((stableMapCurve Y n β).map ((CoGrothendieck.ι _ S).map f)) := t
    apply yoneda.map_injective
    apply (cancel_mono E').mp
    rw [eq]
    unfold E E'
    rw [Category.assoc, ← comp b, ← h, comp]
    rw [← cancel_epi (m.total z).hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← ht]
    simp

end HodgeAtoms.Stack
