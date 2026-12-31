module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.section_laws
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.scheme_aut_fiberwise
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.ulift_discrete_hom_subsingleton
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.pointArrowLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- A section evaluating under projection to the identity identifies the
action map on that section with translation followed by the section's projection. -/
theorem bigJFixed_section_inverse {B Y : Scheme.{0}} (y : Y ⟶ B) (X : StackOver B)
    (ev : StackOver.Hom X ⟨schemeStack Y, schemeStackMap y⟩)
    (hev : ev.left.IsFiberwiseEquiv) {P : StackInGroupoids.{0}}
    (σ : StackInGroupoids.Hom (schemeStack Y) P) (p a : StackInGroupoids.Hom P X.X)
    (g : Y ⟶ Y) (hg : g ≫ y = y)
    (hp : σ.vcomp (p.vcomp ev.left) = schemeStackMap (𝟙 Y))
    (ha : σ.vcomp (a.vcomp ev.left) = schemeStackMap g) :
    let idB := Pseudofunctor.StrongTrans.id (schemeStack B).toSchPseudofunctor
    StackInGroupoids.Hom.IsFiberwiseEquiv (X := schemeStack Y) (Y := X.X) (σ.vcomp p) ∧
    Nonempty (Cell(schemeStack Y, X.X; σ.vcomp a, (schemeStackMap g).vcomp (σ.vcomp p))) ∧
    Nonempty (Cell(schemeStack Y, schemeStack B; (σ.vcomp p).vcomp X.toBase, (schemeStackMap y).vcomp idB)) ∧
    Nonempty (Cell(schemeStack Y, schemeStack B; (σ.vcomp a).vcomp X.toBase, (schemeStackMap y).vcomp idB)) ∧
    (∀ (R : StackInGroupoids.{0}) (l r : StackInGroupoids.Hom R X.X), Subsingleton (Cell(R, X.X; l, r))) := by
  intro idB
  have hw : ∀ S' : Scheme.{0}, (ev.left.app ⟨Opposite.op S'⟩).toFunctor.Faithful ∧
      (ev.left.app ⟨Opposite.op S'⟩).toFunctor.Full :=
    fun S' => by
      have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff ev.left).mp hev S'
      exact ⟨inferInstance, inferInstance⟩
  have hh : (σ.vcomp p).vcomp ev.left = schemeStackMap (𝟙 Y) :=
    (strongTrans_vcomp_assoc σ p ev.left).trans hp
  have hj : (σ.vcomp a).vcomp ev.left = schemeStackMap g :=
    (strongTrans_vcomp_assoc σ a ev.left).trans ha
  have base : ev.left.vcomp (schemeStackMap y) = X.toBase := Over.w ev
  refine ⟨StackInGroupoids.Hom.IsFiberwiseEquiv.of_comp_right hev ?_, ?_, ?_, ?_, ?_⟩
  · rw [hh]
    exact isFiberwiseEquiv_schemeStackMap_of_iso (Iso.refl Y)
  · have eq : (σ.vcomp a).vcomp ev.left =
        ((schemeStackMap g).vcomp (σ.vcomp p)).vcomp ev.left := by
      rw [hj, strongTrans_vcomp_assoc, hh, ← schemeStackMap_comp_eq, Category.comp_id]
    exact ⟨(exists_iso_of_whiskerRight_iso_schemeStack ev.left hw (eqToIso eq)).choose⟩
  · have hb : (σ.vcomp p).vcomp X.toBase = schemeStackMap y := by
      rw [← base, ← strongTrans_vcomp_assoc, hh, ← schemeStackMap_comp_eq, Category.id_comp]
    exact ⟨eqToIso hb ≪≫ (Pseudofunctor.StrongTrans.rightUnitor (schemeStackMap y)).symm⟩
  · have hb : (σ.vcomp a).vcomp X.toBase = schemeStackMap y := by
      rw [← base, ← strongTrans_vcomp_assoc, hj, ← schemeStackMap_comp_eq, hg]
    exact ⟨eqToIso hb ≪≫ (Pseudofunctor.StrongTrans.rightUnitor (schemeStackMap y)).symm⟩
  · intro R l r
    refine ⟨fun u v => ?_⟩
    ext U x
    have := (hw U.as.unop).1
    apply (ev.left.app U).toFunctor.map_injective
    exact uliftDiscrete_hom_subsingleton _ _

end HodgeAtoms
