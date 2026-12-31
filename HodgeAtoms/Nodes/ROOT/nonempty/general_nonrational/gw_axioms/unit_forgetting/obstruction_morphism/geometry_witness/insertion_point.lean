module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_auxiliary_avoid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_genus_chart
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_fiber_model»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.stable_family_iso
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedFunctor

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open MarkedCurveSections

set_option backward.isDefEq.respectTransparency false in
/-- A geometric object of the universal curve admits a pointed model with
enough auxiliary markings for stability, all missing the given point. -/
@[blueprint "HodgeAtoms.Stack.insertion_point_model"]
theorem insertion_point_model {n : ℕ} (K : Type) [Field K] [IsAlgClosed K]
    (x : Curve n (Spec (.of K))) :
    ∃ (m : ℕ) (_ : 3 ≤ n + m) (P : PointedPrestableFamily (Spec (.of K)) (n+m))
      (s : Spec (.of K) ⟶ P.total),
      GenusZero P.toBase ∧
      PrestableMap.IsStableMap (q := 𝟙 (Spec (.of K))) ⟨P,P.toBase,Category.comp_id _⟩ ∧
      s ≫ P.toBase = 𝟙 _ ∧
      (∀ j : Fin m, P.marking (Fin.natAdd n j) default ≠ s default) ∧
      ∃ b : MarkedCurveFamily.ofPointed (P.reindex (Fin.castAddEmb m)) ≅ familyOf x.obj,
        yoneda.map s ≫ b.hom.1.left.hom = x.val.section_.hom := by
  let T := Spec (.of K)
  let C := familyOf x.obj
  obtain ⟨Q,u,hu,hm⟩ := MarkedCurveFamily.geometricFiber_scheme_model C K (𝟙 T)
  obtain ⟨a⟩ := MarkedCurveFamily.nonempty_ofPointed_iso Q (F := C.pullback (𝟙 T)) u hu hm
  let i : MarkedCurveFamily.ofPointed Q ≅ C := a ≪≫ (MarkedCurveFamily.pullbackIdIso T n).app C
  let t : T ⟶ Q.total := yoneda.preimage (x.val.section_.hom ≫ i.inv.1.left.hom)
  have ht : yoneda.map t = x.val.section_.hom ≫ i.inv.1.left.hom := yoneda.map_preimage _
  have hts : t ≫ Q.toBase = 𝟙 T := by
    apply yoneda.map_injective
    have hw : i.inv.1.left.hom ≫ yoneda.map Q.toBase = C.space.hom.hom :=
      congrArg InducedCategory.Hom.hom (Over.w i.inv.1)
    rw [yoneda.map_comp, ht, Category.assoc, hw, yoneda.map_id]
    have hsec := congrArg InducedCategory.Hom.hom x.val.id
    exact hsec
  obtain ⟨m,h3,P,e,ha,hst⟩ := insertion_auxiliary_avoid K n Q {t default} (Set.finite_singleton _)
  let j := (MarkedCurveFamily.ofPointedFunctor T n).mapIso e
  let s : T ⟶ P.total := t ≫ e.inv.hom
  have hs : s ≫ e.hom.hom = t := by
    have he : e.inv.hom ≫ e.hom.hom = 𝟙 _ := congrArg (fun f => f.hom) e.inv_hom_id
    exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) he).trans (Category.comp_id _))
  have hP := genusZero_of_markedChart C
    ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T⟩)).obj x.obj).property
    (𝟙 T) (by infer_instance) (P.reindex (Fin.castAddEmb m)) (j ≪≫ a).symm
  refine ⟨m,h3,P,s,hP,hst,?_,?_,j ≪≫ i,?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) e.inv.hom_comp_toBase).trans hts)
  · intro k h
    apply ha k
    change e.hom.hom (P.marking (Fin.natAdd n k) default) = t default
    rw [h]
    exact congrArg (fun f : T ⟶ Q.total => f default) hs
  · have hi : i.inv.1.left.hom ≫ i.hom.1.left.hom = 𝟙 _ :=
      congrArg (fun f => f.1.left.hom) i.inv_hom_id
    change yoneda.map s ≫ yoneda.map e.hom.hom ≫ i.hom.1.left.hom = _
    rw [← Category.assoc, ← yoneda.map_comp, hs, ht, Category.assoc, hi, Category.comp_id]

end HodgeAtoms.Stack
