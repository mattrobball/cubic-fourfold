module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_input_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_condition_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- An isomorphism with a pulled-back family induces a Cartesian map of curves
and pulls the ideal of each section back to the corresponding ideal. -/
theorem curve_marking_ker_of_pullback_iso {S T : Scheme} {n : ℕ}
    (F : PointedPrestableFamily S n) (F' : PointedPrestableFamily T n)
    (d : T ⟶ S) (α : F'.total ⟶ pullback F.toBase d) [IsIso α]
    (hα : α ≫ pullback.snd F.toBase d = F'.toBase)
    (hmark : ∀ i, F'.marking i ≫ α = (F.pullback d).marking i) :
    let f := α ≫ pullback.fst F.toBase d
    IsPullback f F'.toBase F.toBase d ∧ ∀ i, F'.marking i ≫ f = d ≫ F.marking i ∧
      (F'.marking i).ker = (F.marking i).ker.comap f := by
  intro f
  have h : IsPullback α F'.toBase (pullback.snd F.toBase d) (𝟙 T) :=
    IsPullback.of_horiz_isIso ⟨hα.trans (Category.comp_id _).symm⟩
  have c : IsPullback f F'.toBase F.toBase d := by
    have k := h.paste_horiz (IsPullback.of_hasPullback F.toBase d)
    rwa [Category.id_comp] at k
  refine ⟨c, fun i => ?_⟩
  have e : F'.marking i ≫ f = d ≫ F.marking i := by
    unfold f
    rw [← Category.assoc, hmark]
    exact PointedPrestableFamily.pullback_marking_fst F d i
  exact ⟨e, c.ker_eq_comap_of_comp_eq_id (F.marking_comp_toBase i)
    (F'.marking_comp_toBase i) e⟩

/-- An isomorphism of the larger marked family with a base change induces
a compatible isomorphism of the contracted families with the same base change. -/
theorem contraction_change_of_input
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let M := (degreeStableMapProperty Y n β).fullsubcategory
    let N := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    ∀ (S T : Over (Spec (.of ℂ))) (d : T ⟶ S)
      (η : N.obj ⟨op S⟩) (η' : N.obj ⟨op T⟩) (ξ : M.obj ⟨op S⟩) (ξ' : M.obj ⟨op T⟩)
      (φ : η' ⟶ (N.map d.op.toLoc).toFunctor.obj η),
      let F := η.obj.of.obj
      let G := ξ.obj.of.obj
      let F' := η'.obj.of.obj
      let G' := ξ'.obj.of.obj
      ∀ (r : F.curve.total ⟶ G.curve.total) (r' : F'.curve.total ⟶ G'.curve.total)
        (hr : r ≫ G.curve.toBase = F.curve.toBase)
        (hr' : r' ≫ G'.curve.toBase = F'.curve.toBase),
        r ≫ G.map = F.map → r' ≫ G'.map = F'.map →
        (∀ j : Fin n, F.curve.marking j.succ ≫ r = G.curve.marking j) →
        (∀ j : Fin n, F'.curve.marking j.succ ≫ r' = G'.curve.marking j) →
        IsForgottenMarkFiberContraction F G 0 r hr →
        IsForgottenMarkFiberContraction F' G' 0 r' hr' →
        let f := φ.hom.iso.hom.hom.curve.hom ≫ pullback.fst F.curve.toBase d.left
        ∃ k : G'.curve.total ⟶ G.curve.total, r' ≫ k = f ≫ r ∧
          IsPullback k G'.curve.toBase G.curve.toBase d.left ∧
          ∀ i, G'.curve.marking i ≫ k = d.left ≫ G.curve.marking i ∧
            (G'.curve.marking i).ker = (G.curve.marking i).ker.comap k := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro M N S T d η η' ξ ξ' φ F G F' G' r r' hr hr' hm hm' hs hs' hc hc' f
  have := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  let A := stableMapSlicePseudofunctor Y.structureMap (n+1)
  let B := stableMapSlicePseudofunctor Y.structureMap n
  let a : A.obj ⟨op S⟩ := ⟨η.obj, degreeStableMapProperty_stable η.property⟩
  let b : B.obj ⟨op S⟩ := ⟨ξ.obj, degreeStableMapProperty_stable ξ.property⟩
  let a' : A.obj ⟨op T⟩ := ⟨η'.obj, degreeStableMapProperty_stable η'.property⟩
  let b' : B.obj ⟨op T⟩ := ⟨ξ'.obj, degreeStableMapProperty_stable ξ'.property⟩
  let at' := (A.map d.op.toLoc).toFunctor.obj a
  let bt' := (B.map d.op.toLoc).toFunctor.obj b
  have db : homologicalDegreeSubstackCondition Y.scheme Y.structureMap n S b.obj β :=
    (homologicalDegreeSubstackCondition_iff _ _ n S b.obj β).mpr
      (degreeStableMapProperty_degree ξ.property)
  have db' : homologicalDegreeSubstackCondition Y.scheme Y.structureMap n T b'.obj β :=
    (homologicalDegreeSubstackCondition_iff _ _ n T b'.obj β).mpr
      (degreeStableMapProperty_degree ξ'.property)
  have da : homologicalDegreeSubstackCondition Y.scheme Y.structureMap (n+1) T at'.obj β :=
    (homologicalDegreeSubstackCondition_iff _ _ (n+1) T at'.obj β).mpr
      (degreeStableMapProperty_degree ((N.map d.op.toLoc).toFunctor.obj η).property)
  obtain ⟨dbt,hbase,hmap,hmarks,hfib⟩ := qstab2Part1CompatBaseChange Y (n+1) S a β
    (Nat.succ_pos n) b db r hr hm hs hc T d
  let rt := pullback.map F.curve.toBase d.left G.curve.toBase d.left r (𝟙 _) (𝟙 _)
    (by simpa using hr.symm) (by simp)
  let ψ : a' ⟶ at' := ObjectProperty.homMk φ.hom
  obtain ⟨e,he,-⟩ := qstab2Part1CompatInputIso Y (n+1) T a' β (Nat.succ_pos n) b' db'
    r' hr' hm' hs' hc' at' da ψ bt' dbt rt hbase hmap hmarks hfib
  let l : G'.curve.total ⟶ pullback G.curve.toBase d.left := e.hom.hom.iso.hom.hom.curve.hom
  have : IsIso l := inferInstanceAs (IsIso e.hom.hom.iso.hom.hom.curve.hom)
  have kl := curve_marking_ker_of_pullback_iso G.curve G'.curve d.left l
    e.hom.hom.iso.hom.hom.curve.hom_comp_toBase
    (fun i => e.hom.hom.iso.hom.hom.curve.marking_comp_hom i)
  refine ⟨l ≫ pullback.fst G.curve.toBase d.left, ?_, kl⟩
  let v : F'.curve.total ⟶ pullback F.curve.toBase d.left := φ.hom.iso.hom.hom.curve.hom
  have eq : r' ≫ l = v ≫ rt := he
  change r' ≫ l ≫ pullback.fst G.curve.toBase d.left =
    (v ≫ pullback.fst F.curve.toBase d.left) ≫ r
  rw [← Category.assoc, eq, Category.assoc, Category.assoc]
  exact congrArg (v ≫ ·) (pullback.lift_fst _ _ _)

end HodgeAtoms.Stack
