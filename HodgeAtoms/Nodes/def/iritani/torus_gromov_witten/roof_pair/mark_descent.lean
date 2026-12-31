module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stack_lift
public import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.scheme_fibre
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.marked_transport

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local instance] stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false

/-- Descend a marked-value equation through a faithfully flat Cartesian cover. -/
theorem mixedPrincipal_mark_descent {A X : StackInGroupoids.{0}}
    {U B C Y : Scheme.{0}} {π : U ⟶ B} [Flat π] [Surjective π]
    {p : StackInGroupoids.Hom A X} {q : StackInGroupoids.Hom A (schemeStack U)}
    {b : StackInGroupoids.Hom X (schemeStack B)}
    (h : IsTwoCartesian p q b (schemeStackMap π))
    (f : StackInGroupoids.Hom X (schemeStack Y)) (r : Y ⟶ C) (n : ℕ) (i : Fin n)
    (Φ : X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor r n)) :
    let value := fun x : X.toSchPseudofunctor.CoGrothendieck =>
      let l := ((map Φ).obj x).fiber
      let ζ := l.val.fiber.obj.of.obj
      eqToHom l.property.symm ≫ ζ.curve.marking i ≫ ζ.map ≫ pullback.fst r l.val.base.hom
    (∀ x : A.toSchPseudofunctor.CoGrothendieck,
      ((map f).obj ((map p).obj x)).fiber.down.as = value ((map p).obj x)) →
    ∀ x : X.toSchPseudofunctor.CoGrothendieck, ((map f).obj x).fiber.down.as = value x := by
  intro value he x₀
  rcases x₀ with ⟨T, x⟩
  let z := pt (yoneda.obj B) ((b.app ⟨op T⟩).toFunctor.obj x)
  let P := pullback z π
  let a : P ⟶ T := pullback.fst z π
  let c : P ⟶ U := pullback.snd z π
  let α : (LocallyDiscrete.mk (op T)) ⟶ (LocallyDiscrete.mk (op P)) := ⟨a.op⟩
  let y := (X.toSchPseudofunctor.map α).toFunctor.obj x
  let v : (schemeStack U).toSchPseudofunctor.obj ⟨op P⟩ := ⟨⟨c⟩⟩
  have hz : pt (yoneda.obj B) ((b.app ⟨op P⟩).toFunctor.obj y) =
      pt (yoneda.obj B) (((schemeStackMap π).app ⟨op P⟩).toFunctor.obj v) := by
    rw [HodgeAtoms.pt_schemeStackMap_apply]
    exact (schemeStackHom_pt_map b α x).trans (pullback.condition (f := z) (g := π))
  have hobj : (b.app ⟨op P⟩).toFunctor.obj y =
      ((schemeStackMap π).app ⟨op P⟩).toFunctor.obj v := by
    apply ULift.ext
    apply Discrete.ext
    exact hz
  obtain ⟨t,⟨e⟩,_⟩ := exists_lift_of_isTwoCartesian h P y v (eqToIso hobj)
  let m : (map p).obj ⟨P, t⟩ ⟶ (⟨T,x⟩ : X.toSchPseudofunctor.CoGrothendieck) :=
    ⟨a, e.hom⟩
  have h₁ : ((map f).obj ((map p).obj ⟨P,t⟩)).fiber.down.as =
      a ≫ ((map f).obj ⟨T,x⟩).fiber.down.as :=
    Pseudofunctor.ofPresheaf.eq_of_hom ((map f).map m).fiber
  have h₂ : value ((map p).obj ⟨P,t⟩) = a ≫ value ⟨T,x⟩ :=
    mixedFamilyMarkedTransport r n i ((map Φ).map m)
  have : Flat a := inferInstanceAs (Flat (pullback.fst z π))
  have : Surjective a := inferInstanceAs (Surjective (pullback.fst z π))
  have : Epi a := Flat.epi_of_flat_of_surjective a
  exact (cancel_epi a).mp (h₁.symm.trans ((he ⟨P,t⟩).trans h₂))

end HodgeAtoms.Stack
