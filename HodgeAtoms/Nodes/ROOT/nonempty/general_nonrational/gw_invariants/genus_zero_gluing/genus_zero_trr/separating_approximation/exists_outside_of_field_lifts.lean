module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.frames
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_sets
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.cartesian_point_range
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.open_part
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)


/-- If the open complement of a closed substack lifts all field objects of the base, its pullback misses the closed part over every point of a scheme test. -/
theorem exists_outside_of_field_lifts {B Y : StackOver S₀}
    (p : StackInGroupoids.Hom Y.X B.X) (Z : ClosedSubstack Y.X)
    (hl : ∀ x : B.X.toSchPseudofunctor.CoGrothendieck, IsSpecOfField x.base →
      ∃ y : Y.X.toSchPseudofunctor.CoGrothendieck,
        (Z.openComplementObjects Y.X).prop ⟨op y.base⟩ y.fiber ∧
        Nonempty ((Pseudofunctor.CoGrothendieck.map p).obj y ≅ x))
    {T U W : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack T) B.X)
    (a : StackInGroupoids.Hom (schemeStack U) Y.X) (v : U ⟶ T)
    (ha : IsTwoCartesian a (schemeStackMap v) p t)
    (b : StackInGroupoids.Hom (schemeStack W) (Z.toStackOver Y).X) (j : W ⟶ U)
    (hb : IsTwoCartesian b (schemeStackMap j) (Z.inclusionOver Y).left a) :
    ∀ s : T, ∃ u, v u = s ∧ u ∉ Set.range j.base := by
  intro s
  let L := Spec (T.residueField s)
  let c := T.fromSpecResidueField s
  let d : (schemeStack T).toSchPseudofunctor.obj ⟨op L⟩ := ⟨⟨c⟩⟩
  let x : B.X.toSchPseudofunctor.CoGrothendieck := ⟨L, (t.app ⟨op L⟩).toFunctor.obj d⟩
  obtain ⟨y, hy, ⟨e⟩⟩ := hl x (IsSpecOfField.ofSpec _ (Field.toIsField _))
  let g : L ⟶ y.base := e.inv.base
  let y' := (Y.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y.fiber
  have hy' : (Z.openComplementObjects Y.X).prop ⟨op L⟩ y' :=
    (Z.openComplementObjects Y.X).map_obj hy g.op.toLoc
  have : IsGroupoid (B.X.toSchPseudofunctor.obj ⟨op L⟩) := B.X.isGroupoid L
  let i : (p.app ⟨op L⟩).toFunctor.obj y' ≅ (t.app ⟨op L⟩).toFunctor.obj d :=
    (Cat.Hom.toNatIso (p.naturality g.op.toLoc)).app y.fiber ≪≫ (asIso e.inv.fiber).symm
  obtain ⟨u, ⟨hu⟩, ⟨hv⟩⟩ := ha.exists_obj_of_iso y' d i
  let f : L ⟶ U := u.down.as
  have hfv : f ≫ v = c := by
    have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) hv.hom
    change (((schemeStackMap v).app ⟨op L⟩).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op L)).symm f)).down.as = c at h
    rw [schemeStackMap_app_obj_point] at h
    exact h
  obtain ⟨l⟩ : Nonempty L := inferInstanceAs (Nonempty (Spec (T.residueField s)))
  refine ⟨f l, ?_, ?_⟩
  · change (f ≫ v) l = s
    rw [hfv]
    exact T.fromSpecResidueField_apply s l
  have hopen : StackPoints.ofScheme a (f l) ∈ Set.range (stackPointsMap (Z.openComplement Y).2.left) := by
    let z : (Z.openComplement Y).1.X.toSchPseudofunctor.obj ⟨op L⟩ := ⟨y', hy'⟩
    refine ⟨StackPoints.ofObj z l, ?_⟩
    rw [stackPointsMap_ofObj_eq, ← StackPoints.ofObj_app_schemeMap]
    exact ofObj_eq_of_iso hu.symm l
  rw [range_openComplement_eq] at hopen
  intro h
  apply hopen
  rw [← stackPointsMap_ofScheme_id]
  apply (stackPointsMap_mem_range_iff_of_isTwoCartesian _ _ _ _
    (isTwoCartesian_swap hb) _).mpr
  rw [range_stackPointsMap_schemeStackMap]
  exact ⟨_, h, rfl⟩

end HodgeAtoms.Stack
