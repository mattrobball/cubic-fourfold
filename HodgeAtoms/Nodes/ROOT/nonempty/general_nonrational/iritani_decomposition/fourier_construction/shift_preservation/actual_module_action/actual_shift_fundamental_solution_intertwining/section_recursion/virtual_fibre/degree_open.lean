module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_degree_arrow
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.represented_common_open_geometry

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
set_option backward.isDefEq.respectTransparency false

theorem stableDegreeExistsField (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (T : Scheme.{0}) (hT : IsSpecOfField T)
    (z : (sliceExtension (stableMapSlicePseudofunctor V.structureMap n)).obj ⟨op T⟩) :
    ∃ β, (degreeStableMapProperty V n β).prop ⟨op z.val.base⟩ z.val.fiber.obj := by
  have h : IsSpecOfField z.val.base.left :=
    (show z.val.base.left = T from z.property).symm ▸ hT
  obtain ⟨hs,⟨t⟩⟩ := isSpecOfField_subsingleton h
  have cover := (homdeg_base_loci.{0} V n z.val.base z.val.fiber.obj).2.2.1
  obtain ⟨β,hβ⟩ := Set.mem_iUnion.mp (cover.symm ▸ Set.mem_univ t :
    t ∈ ⋃ γ, (markedMapDescendedDegreeOpen V.structureMap n z.val.base z.val.fiber.obj γ :
      Set z.val.base.left))
  refine ⟨β, degreeStableMapProperty_intro ?_ z.val.fiber.property⟩
  change markedMapDescendedDegreeOpen V.structureMap n z.val.base z.val.fiber.obj β = ⊤
  exact top_unique (fun s _ => (hs.elim t s) ▸ hβ)

/-- On a stack carrying a family of stable maps, a fully faithful morphism with
essential image a fixed degree locus is representable by open immersions. -/
@[blueprint "HodgeAtoms.Stack.stableDegreeOpenOnStack"]
theorem stableDegreeOpenOnStack (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    {A W : StackInGroupoids.{0}} (f : StackInGroupoids.Hom A W)
    (L : W.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor V.structureMap n))
    (ff : ∀ T, (f.app T).toFunctor.Full ∧ (f.app T).toFunctor.Faithful)
    (hi : ∀ (T : Scheme.{0}) (x : W.toSchPseudofunctor.obj ⟨op T⟩),
      let z := (L.app ⟨op T⟩).toFunctor.obj x
      (f.app ⟨op T⟩).toFunctor.essImage x ↔
        (degreeStableMapProperty V n β).prop ⟨op z.val.base⟩ z.val.fiber.obj) :
    representableOpenImmersion W.toSchPseudofunctor A.toSchPseudofunctor f := by
  let P := stableMapSlicePseudofunctor V.structureMap n
  let F := CoGrothendieck.map L ⋙ sliceExtensionTotalComparison P
  let t := Functor.isoWhiskerLeft (CoGrothendieck.map L)
    (sliceExtensionTotalComparisonProjection P)
  let O (x : P.CoGrothendieck) :=
    markedMapDescendedDegreeOpen V.structureMap n x.base x.fiber.obj β
  have nat {x y : P.CoGrothendieck} (a : x ⟶ y) : O x = a.base.left ⁻¹ᵁ O y := by
    let R := markedMapSlicePseudofunctor V.structureMap n
    let z := (R.map a.base.op.toLoc).toFunctor.obj y.fiber.obj
    have e : x.fiber.obj ≅ z := Core.isoMk a.fiber.hom.iso
    exact ((homdeg_base_loci.{0} V n x.base x.fiber.obj).2.2.2.1 z ⟨e⟩ β).trans
      (((homdeg_base_loci.{0} V n y.base y.fiber.obj).2.2.2.2.1 x.base a.base).1 β).1
  refine representableOpenImmersion_of_natural_opens f (fun T => (ff ⟨op T⟩).1)
    (fun T => (ff ⟨op T⟩).2) (fun w => (t.inv.app w) ⁻¹ᵁ O (F.obj w)) ?_ ?_
  · intro x y g
    have k : g.base ≫ t.inv.app y = t.inv.app x ≫ (F.map g).base.left := t.inv.naturality g
    rw [nat (F.map g), ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, k]
  intro T x
  let w : W.toSchPseudofunctor.CoGrothendieck := ⟨T,x⟩
  refine (hi T x).trans ?_
  change (degreeStableMapProperty V n β).prop ⟨op (F.obj w).base⟩ (F.obj w).fiber.obj ↔
    (t.inv.app w) ⁻¹ᵁ O (F.obj w) = ⊤
  constructor
  · intro hx
    have h : O (F.obj w) = ⊤ := degreeStableMapProperty_degree hx
    rw [h, Scheme.Hom.preimage_top]
  · intro hx
    refine degreeStableMapProperty_intro ?_ (F.obj w).fiber.property
    change O (F.obj w) = ⊤
    have h := congrArg (fun U => (t.hom.app w) ⁻¹ᵁ U) hx
    simpa only [← Scheme.Hom.comp_preimage, Iso.hom_inv_id_app, Scheme.Hom.id_preimage,
      Scheme.Hom.preimage_top] using h

end HodgeAtoms.Stack
