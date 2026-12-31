module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.field_descent
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.residue_units
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.point_compatibility
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Restrict an isomorphism of chart lifts along another scheme map. -/
theorem regularSpecialization_restrictIso (X : StackInGroupoids.{0}) {U T V W : Scheme.{0}}
    (M : X.toSchPseudofunctor.obj (.mk (op U))) (a : X.toSchPseudofunctor.obj (.mk (op T)))
    (r : V ⟶ U) (p : V ⟶ T) (e : (X.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj M ≅
      (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj a) (i : W ⟶ V) :
    Nonempty ((X.toSchPseudofunctor.map (i ≫ r).op.toLoc).toFunctor.obj M ≅
      (X.toSchPseudofunctor.map (i ≫ p).op.toLoc).toFunctor.obj a) :=
  ⟨(Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp r.op.toLoc i.op.toLoc)).app M ≪≫
    (X.toSchPseudofunctor.map i.op.toLoc).toFunctor.mapIso e ≪≫
    (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp p.op.toLoc i.op.toLoc)).symm.app a⟩

/-- A residue-field unit on each lift of a stack point, invariant on
field-valued overlaps, determines a rational unit with these evaluations. -/
theorem regularSpecialization_chartUnits (X : StackInGroupoids.{0}) (ξ : StackPoints X)
    {U : Scheme.{0}} [IsLocallyNoetherian U] (M : X.toSchPseudofunctor.obj (.mk (op U))) :
    let E := {x : U | StackPoints.ofObj M x = ξ}
    let A := {a : (T : Scheme.{0}) × X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}
    let F := X.toSchPseudofunctor
    (∀ x y : E, x.val ⤳ y.val → x.val = y.val) →
    (∀ a : A, ∃ (V : Scheme.{0}) (p : V ⟶ a.1.1) (r : V ⟶ U),
      Etale p ∧ Surjective p ∧ Nonempty ((F.map r.op.toLoc).toFunctor.obj M ≅
        (F.map p.op.toLoc).toFunctor.obj a.1.2)) →
    ∀ s : ∀ x : E, (U.residueField x.val)ˣ,
      let w := fun x : E => (Scheme.ΓSpecIso (U.residueField x.val)).inv (s x).val
      (∀ (K : Type) [Field K] (x y : E) (i : Spec (.of K) ⟶ Spec (U.residueField x.val))
        (j : Spec (.of K) ⟶ Spec (U.residueField y.val)),
        Nonempty ((F.map (i ≫ U.fromSpecResidueField x.val).op.toLoc).toFunctor.obj M ≅
          (F.map (j ≫ U.fromSpecResidueField y.val).op.toLoc).toFunctor.obj M) →
        i.appTop (w x) = j.appTop (w y)) →
      ∃ f : (functionField X ξ)ˣ, ∀ (a : A) (x : E) (j : a.val.1 ⟶ Spec (U.residueField x.val)),
        Nonempty ((F.map (j ≫ U.fromSpecResidueField x.val).op.toLoc).toFunctor.obj M ≅ a.val.2) →
          f.val.1 a = j.appTop (w x) := by
  classical
  intro E A F hE lift s w hs
  choose V p r hp hsur e using lift
  have : ∀ a, Etale (p a) := hp
  have : ∀ a, Surjective (p a) := hsur
  have : ∀ a, IsReduced (V a) := by
    intro a
    have : IsReduced a.val.1 := a.property.1
    exact Stacks.AlgebraicGeometry.isReduced_of_etale (p a)
  have point {T Y : Scheme.{0}} (a : F.obj (.mk (op T))) (g : Y ⟶ T) (y : Y) :
      StackPoints.ofObj ((F.map g.op.toLoc).toFunctor.obj a) y = StackPoints.ofObj a (g y) :=
    stackPoints_ofObj_pointTrans a (show (schemeStack T).toSchPseudofunctor.obj (.mk (op Y))
      from ⟨⟨g⟩⟩) y
  have hr (a : A) (y : V a) : r a y ∈ E :=
    (point M (r a) y).symm.trans ((coarseGenericPoint_eq_of_iso _ _ (e a).some y).trans
      ((point a.val.2 (p a) y).trans (a.property.2 _)))
  choose v hv using fun a => regularSpecialization_residueUnits (r a) E hE (hr a) s
  have eval (a : A) (K : Type) [Field K] (i : Spec (.of K) ⟶ V a) :
      ∃ (x : E) (l : Spec (.of K) ⟶ Spec (U.residueField x.val)),
      Nonempty ((F.map (l ≫ U.fromSpecResidueField x.val).op.toLoc).toFunctor.obj M ≅
        (F.map (i ≫ p a).op.toLoc).toFunctor.obj a.val.2) ∧
        (i.appTop (v a).val = l.appTop (w x)) := by
    obtain ⟨x, l, hl, eq⟩ := hv a K i
    refine ⟨x, l, ?_⟩
    rw [hl]
    exact ⟨regularSpecialization_restrictIso X M _ _ _ (e a).some i, eq⟩
  obtain ⟨f, hf, -⟩ := regularSpecialization_fieldDescent X ξ V p hp hsur v (by
    intro a b g eg K _ i j hij
    obtain ⟨x, l, el, hl⟩ := eval b K i
    obtain ⟨y, m, em, hm⟩ := eval a K j
    rw [hl, hm]
    apply hs K x y l m
    have eq : (i ≫ p b) ≫ g = j ≫ p a := by rwa [Category.assoc]
    have eg' := (F.map (i ≫ p b).op.toLoc).toFunctor.mapIso eg.some ≪≫
      (Cat.Hom.toNatIso (F.mapComp g.op.toLoc (i ≫ p b).op.toLoc)).symm.app a.val.2
    exact ⟨el.some ≪≫ eg' ≪≫ eqToIso (congrArg (fun t => (F.map t.op.toLoc).toFunctor.obj a.val.2) eq) ≪≫ em.some.symm⟩)
  refine ⟨f, ?_⟩
  intro a x j ej
  have : IsReduced a.val.1 := a.property.1
  let u := Units.map j.appTop.hom.toMonoidHom
    (Units.map (Scheme.ΓSpecIso (U.residueField x.val)).inv.hom.toMonoidHom (s x))
  have hh := regularSpecialization_unitOverlap (𝟙 a.val.1) (p a) (𝟙 _) u (v a) (by
    intro K _ i k h
    obtain ⟨y, l, el, hl⟩ := eval a K i
    simp only [Category.comp_id] at h
    subst k
    rw [hl]
    change l.appTop (w y) = (i ≫ p a).appTop (j.appTop (w x))
    suffices he : l.appTop (w y) = ((i ≫ p a) ≫ j).appTop (w x) by
      simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using he
    apply hs K y x l ((i ≫ p a) ≫ j)
    rw [Category.assoc]
    exact ⟨el.some ≪≫ (F.map (i ≫ p a).op.toLoc).toFunctor.mapIso ej.some.symm ≪≫
      (Cat.Hom.toNatIso (F.mapComp (j ≫ U.fromSpecResidueField x.val).op.toLoc
        (i ≫ p a).op.toLoc)).symm.app M⟩) (V a) (𝟙 _) (p a) (by simp)
  apply Stacks.AlgebraicGeometry.Scheme.Hom.appTop_injective_of_flat_of_surjective (p a)
  rw [hf]
  have h := congrArg Units.val hh
  change (Scheme.Hom.appTop (𝟙 (V a))) (v a).val = (p a).appTop (j.appTop (w x)) at h
  simpa using h

end HodgeAtoms.Stack
