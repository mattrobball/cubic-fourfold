module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.edge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.local_lift_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.algebraic_space_etale_nilpotent_thickening_lift
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.thickening_etale_lift_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.thickening_map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))

/-- The scheme map underlying a map from an algebraic space to a scheme on an étale scheme chart is the
composite of the chart, its étale map and the given map. -/
theorem ofScheme_map_schemeChartToBase {Z : AlgSpace.{u}} {T : Scheme.{u}} (A : Charts Z)
    (g : Z ⟶ AlgSpace.ofScheme.obj T) :
    AlgSpace.ofScheme.map (schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom g.hom)) =
      A.chart.inv ≫ (⟨homOfStrongTrans A.object.v⟩ : A.object.V ⟶ Z) ≫ g := by
  ext1
  rw [AlgSpace.ofScheme_map_hom]
  change yoneda.map (yoneda.preimage (homOfStrongTrans
    (A.toX.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)))) = _
  rw [yoneda.map_preimage]
  change homOfStrongTrans (((HodgeAtoms.Stack.ofPresheafHom A.chart.inv.hom).vcomp
      A.object.v).vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom)) =
    A.chart.inv.hom ≫ homOfStrongTrans A.object.v ≫ g.hom
  ext s x
  rfl

/-- Let `j` and `jn` be thickenings of one algebraic space `X`, and let `c` be a map of the thickened
spaces under `X`. On the lifted scheme charts there are unique scheme maps over `c` and under the charts
of `X`; they are compatible with restriction. -/
theorem exists_chartMap_of_thickening {X X' Xn : AlgSpace.{u}} (j : X ⟶ X') (jn : X ⟶ Xn)
    (c : Xn ⟶ X') (hc : jn ≫ c = j)
    (hj : MorphismProperty.presheaf
      (fun _ _ i => IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i)) j.hom)
    (hjn : MorphismProperty.presheaf
      (fun _ _ i => IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i)) jn.hom) :
    let invO := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let invN := exists_algebraic_space_etale_nilpotent_thickening_lift jn hjn
    let GO := invO.choose.functor
    let GN := invN.choose.functor
    let cO := invO.choose_spec.choose_spec.choose_spec.choose
    let cN := invN.choose_spec.choose_spec.choose_spec.choose
    let jO := fun A : Charts X =>
      AlgSpace.ofScheme.preimage (A.chart.inv ≫ cO.app A ≫ (GO.obj A).chart.hom)
    let jN := fun A : Charts X =>
      AlgSpace.ofScheme.preimage (A.chart.inv ≫ cN.app A ≫ (GN.obj A).chart.hom)
    (∀ A, IsSquareZeroThickening (jN A)) →
    ∃ w : ∀ A : Charts X, (GN.obj A).U ⟶ (GO.obj A).U,
      (∀ A, jN A ≫ w A = jO A) ∧
      (∀ A, AlgSpace.ofScheme.map (w A) ≫ (GO.obj A).chart.inv ≫
          (⟨homOfStrongTrans (GO.obj A).object.v⟩ : (GO.obj A).object.V ⟶ X') =
        (GN.obj A).chart.inv ≫
          (⟨homOfStrongTrans (GN.obj A).object.v⟩ : (GN.obj A).object.V ⟶ Xn) ≫ c) ∧
      ∀ {A C : Charts X} (r : C ⟶ A),
        AlgSpace.ofScheme.preimage
            ((GN.obj C).chart.inv ≫ (GN.map r).hom.φ ≫ (GN.obj A).chart.hom) ≫ w A =
          w C ≫ AlgSpace.ofScheme.preimage
            ((GO.obj C).chart.inv ≫ (GO.map r).hom.φ ≫ (GO.obj A).chart.hom) := by
  intro invO invN GO GN cO cN jO jN hthick
  let vO := invO.choose_spec.choose
  let vO' := invO.choose_spec.choose_spec.choose
  let vN := invN.choose_spec.choose
  let vN' := invN.choose_spec.choose_spec.choose
  have hO := invO.choose_spec.choose_spec.choose_spec.choose_spec
  have hN := invN.choose_spec.choose_spec.choose_spec.choose_spec
  let pO : ∀ A : Charts X, (GO.obj A).object.V ⟶ X' := fun A =>
    ⟨homOfStrongTrans (GO.obj A).object.v⟩
  let pN : ∀ A : Charts X, (GN.obj A).object.V ⟶ Xn := fun A =>
    ⟨homOfStrongTrans (GN.obj A).object.v⟩
  have hpO : ∀ A, vO'.app (GO.obj A) = pO A := fun A => ObjectProperty.hom_ext _ (hO.2.1 _)
  have hpN : ∀ A, vN'.app (GN.obj A) = pN A := fun A => ObjectProperty.hom_ext _ (hN.2.1 _)
  have hvv : ∀ A, vN.app A = vO.app A := fun A =>
    ObjectProperty.hom_ext _ ((hN.1 A).trans (hO.1 A).symm)
  have hsqO : ∀ A, cO.app A ≫ pO A = vO.app A ≫ j := fun A => by
    rw [← hpO A]; exact (hO.2.2.1 A).w
  have hsqN : ∀ A, cN.app A ≫ pN A = vO.app A ≫ jn := fun A => by
    rw [← hpN A, ← hvv A]; exact (hN.2.2.1 A).w
  have hnO : ∀ {A C : Charts X} (r : C ⟶ A), (GO.map r).hom.φ ≫ pO A = pO C := fun {A C} r => by
    rw [← hpO A, ← hpO C]; exact (vO'.naturality (GO.map r)).trans (Category.comp_id _)
  have hnN : ∀ {A C : Charts X} (r : C ⟶ A), (GN.map r).hom.φ ≫ pN A = pN C := fun {A C} r => by
    rw [← hpN A, ← hpN C]; exact (vN'.naturality (GN.map r)).trans (Category.comp_id _)
  obtain ⟨ω, hω₁, hω₂, hω₃⟩ := exists_natural_map_of_thickening _ _ _ cN cO pO
    (fun A => thickeningEtaleSpaceHom_v (GO.obj A).object) (fun r => hnO r) (fun A => pN A ≫ c)
    (fun {A A'} r => (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (hnN r)))
    (fun A => (hsqO A).trans (by
      rw [← hc, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ c) (hsqN A).symm))
    (fun A => A.U) (fun A => (GN.obj A).U) (fun A => A.chart) (fun A => (GN.obj A).chart) jN
    (fun A => Functor.map_preimage _ _) hthick
  let w : ∀ A : Charts X, (GN.obj A).U ⟶ (GO.obj A).U := fun A =>
    AlgSpace.ofScheme.preimage ((GN.obj A).chart.inv ≫ ω A ≫ (GO.obj A).chart.hom)
  have hw : ∀ A, AlgSpace.ofScheme.map (w A) =
      (GN.obj A).chart.inv ≫ ω A ≫ (GO.obj A).chart.hom := fun A => Functor.map_preimage _ _
  refine ⟨w, fun A => ?_, fun A => ?_, fun {A C} r => ?_⟩
  · apply AlgSpace.ofScheme.map_injective
    rw [Functor.map_comp, hw]
    dsimp only [jN, jO]
    rw [Functor.map_preimage, Functor.map_preimage]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact congrArg (fun m => A.chart.inv ≫ m) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (GO.obj A).chart.hom) (hω₂ A)))
  · rw [hw]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact congrArg (fun m => (GN.obj A).chart.inv ≫ m) (hω₁ A)
  · apply AlgSpace.ofScheme.map_injective
    rw [Functor.map_comp, Functor.map_comp, hw, hw, Functor.map_preimage, Functor.map_preimage]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    refine congrArg (fun m => (GN.obj C).chart.inv ≫ m) ?_
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ (GO.obj A).chart.hom) (hω₃ r)

/-- Restriction of a local lift to a smaller chart, written as a map of schemes. -/
theorem localLift_restrict_asScheme {B : AlgSpace.{u}} {X₀ X₁ : Over B} {Y : Scheme.{u}}
    (p : AlgSpace.ofScheme.obj Y ⟶ B) (f : X₀ ⟶ Over.mk p) (j : X₀ ⟶ X₁)
    (hj : MorphismProperty.presheaf
      (fun _ _ a => IsClosedImmersion a ∧ IsNilpotent (Scheme.Hom.ker a)) j.left.hom) :
    let G := (exists_algebraic_space_etale_nilpotent_thickening_lift j.left hj).choose.functor
    ∀ {A C : Charts X₀.left} (r : C ⟶ A)
      (s : (algebraicSpaceLocalLiftSheaf p f j hj).obj.obj (op A)),
      AlgSpace.ofScheme.preimage
          ((G.obj C).chart.inv ≫ (G.map r).hom.φ ≫ (G.obj A).chart.hom) ≫
        (AlgSpace.ofScheme.preimage ((G.obj A).chart.inv ≫ s.val.left) : (G.obj A).U ⟶ Y) =
      AlgSpace.ofScheme.preimage ((G.obj C).chart.inv ≫
        ((algebraicSpaceLocalLiftSheaf p f j hj).obj.map r.op s).val.left) := by
  intro G A C r s
  apply AlgSpace.ofScheme.map_injective
  rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, Functor.map_preimage]
  simp only [Category.assoc]
  exact (congrArg (fun y => (G.obj C).chart.inv ≫ (G.map r).hom.φ ≫ y)
    ((G.obj A).chart.hom_inv_id_assoc s.val.left)).trans rfl

/-- A local lift on a chart is determined by the corresponding map of schemes. -/
theorem localLift_asScheme_injective {B : AlgSpace.{u}} {X₀ X₁ : Over B} {Y : Scheme.{u}}
    (p : AlgSpace.ofScheme.obj Y ⟶ B) (f : X₀ ⟶ Over.mk p) (j : X₀ ⟶ X₁)
    (hj : MorphismProperty.presheaf
      (fun _ _ a => IsClosedImmersion a ∧ IsNilpotent (Scheme.Hom.ker a)) j.left.hom) :
    let G := (exists_algebraic_space_etale_nilpotent_thickening_lift j.left hj).choose.functor
    ∀ (A : Charts X₀.left) (s t : (algebraicSpaceLocalLiftSheaf p f j hj).obj.obj (op A)),
      (AlgSpace.ofScheme.preimage ((G.obj A).chart.inv ≫ s.val.left) : (G.obj A).U ⟶ Y) =
        AlgSpace.ofScheme.preimage ((G.obj A).chart.inv ≫ t.val.left) → s = t := by
  intro G A s t h
  have he := congrArg AlgSpace.ofScheme.map h
  rw [Functor.map_preimage, Functor.map_preimage] at he
  exact Subtype.ext (Over.OverMorphism.ext ((cancel_epi (G.obj A).chart.inv).mp he))

end HodgeAtoms.Stack
