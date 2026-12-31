module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family_change
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_slice_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.degree_property
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
open AlgebraicTopology.Singular
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed

theorem fullFaithfulOfCompositeIso {A B C : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (f : A ⟶ B) (g : B ⟶ C) (l : A ⟶ C)
    (hg : ∀ T, (g.app T).toFunctor.Faithful)
    (hl : ∀ T, (l.app T).toFunctor.Full ∧ (l.app T).toFunctor.Faithful)
    (e : f ≫ g ≅ l) (T) :
    (f.app T).toFunctor.Full ∧ (f.app T).toFunctor.Faithful := by
  have := hg T
  have := (hl T).1
  have := (hl T).2
  let i : (f.app T).toFunctor ⋙ (g.app T).toFunctor ≅ (l.app T).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e T)
  exact ⟨Functor.Full.of_comp_faithful_iso i, i.faithful_of_comp⟩

variable (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))

theorem IsVerticalForm.fullyFaithful {B : Scheme.{0}} {p : V.scheme ⟶ B}
    {b : B ⟶ Spec (CommRingCat.of ℂ)} {h : p ≫ b = V.structureMap} {m : Fin n}
    (Φ : (stableMapDMRealization V n β).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor p n))
    (hv : IsVerticalForm V p b h n m β Φ) (T) :
    (Φ.app T).toFunctor.Full ∧ (Φ.app T).toFunctor.Faithful := by
  let P := stableMapObjectProperty V.structureMap n
  let D := degreeStableMapProperty V n β
  let v := verticalInclusion p b V.structureMap h n m
  have hg : ∀ U, IsGroupoid ((markedMapSlicePseudofunctor V.structureMap n).obj ⟨U⟩) :=
    fun _ => by constructor; intro x y f; exact (Core.isoMk f.iso).isIso_hom
  have hp := sliceExtensionMap_fullyFaithful P.ι hg (fun U =>
    ⟨inferInstanceAs (P.prop ⟨op U⟩).ι.Full, inferInstanceAs (P.prop ⟨op U⟩).ι.Faithful⟩)
  have hd := sliceExtensionMap_fullyFaithful D.ι hg (fun U =>
    ⟨inferInstanceAs (D.prop ⟨op U⟩).ι.Full, inferInstanceAs (D.prop ⟨op U⟩).ι.Faithful⟩)
  obtain ⟨e⟩ := hv.iso
  refine fullFaithfulOfCompositeIso Φ (v ≫ sliceExtensionMap P.ι)
    (sliceExtensionMap D.ι) ?_ (fun U => hd U.as.unop)
    ((α_ Φ v (sliceExtensionMap P.ι)).symm ≪≫ e.symm) T
  intro U
  have := (hp U.as.unop).2
  have hvf : (v.app U).toFunctor.Faithful :=
    ((verticalInclusion_comparison p b V.structureMap h n m).1 U.as.unop).2
  exact inferInstanceAs ((v.app U).toFunctor ⋙ ((sliceExtensionMap P.ι).app U).toFunctor).Faithful

/-- A fully faithful family identifies the essential image of a map from the
degree stack when it restricts to the universal marked family. -/
@[blueprint "HodgeAtoms.Stack.stableDegreeImageOfComparison"]
theorem stableDegreeImageOfComparison
    {W : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom (stableMapDMRealization V n β).X W)
    (L : W.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor V.structureMap n))
    (ff : ∀ T, (L.app T).toFunctor.Full ∧ (L.app T).toFunctor.Faithful)
    (e : (f ≫ L) ≫ sliceExtensionMap (stableMapObjectProperty V.structureMap n).ι ≅
      sliceExtensionMap (degreeStableMapProperty V n β).ι)
    (T : Scheme.{0}) (x : W.toSchPseudofunctor.obj ⟨op T⟩) :
    let z := (L.app ⟨op T⟩).toFunctor.obj x
    (f.app ⟨op T⟩).toFunctor.essImage x ↔
      (degreeStableMapProperty V n β).prop ⟨op z.val.base⟩ z.val.fiber.obj := by
  let P := stableMapObjectProperty V.structureMap n
  let D := degreeStableMapProperty V n β
  have hg : ∀ U, IsGroupoid ((markedMapSlicePseudofunctor V.structureMap n).obj ⟨U⟩) :=
    fun _ => by constructor; intro a b f; exact (Core.isoMk f.iso).isIso_hom
  have hp := sliceExtensionMap_fullyFaithful P.ι hg (fun U =>
    ⟨inferInstanceAs (P.prop ⟨op U⟩).ι.Full, inferInstanceAs (P.prop ⟨op U⟩).ι.Faithful⟩) T
  let z := (L.app ⟨op T⟩).toFunctor.obj x
  let K := (L.app ⟨op T⟩).toFunctor ⋙ ((sliceExtensionMap P.ι).app ⟨op T⟩).toFunctor
  have hd := (sliceExtensionMap_prop D hg (degreeStableMapProperty_closedUnderIso V n β) T).2.2 (K.obj x)
  refine Iff.trans ?_ hd
  let i : (f.app ⟨op T⟩).toFunctor ⋙ K ≅ ((sliceExtensionMap D.ι).app ⟨op T⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op T⟩)
  have := hp.1
  have := hp.2
  have := (ff ⟨op T⟩).1
  have := (ff ⟨op T⟩).2
  constructor
  · rintro ⟨y,⟨l⟩⟩
    exact ⟨y,⟨(i.app y).symm ≪≫ K.mapIso l⟩⟩
  · rintro ⟨y,⟨l⟩⟩
    exact ⟨y,⟨K.preimageIso (i.app y ≪≫ l)⟩⟩

end HodgeAtoms.Stack
