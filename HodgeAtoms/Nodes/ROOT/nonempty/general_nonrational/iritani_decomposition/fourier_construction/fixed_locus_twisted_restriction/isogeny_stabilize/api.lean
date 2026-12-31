module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«5acaf1165906981cb1c4d238»
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.affine_stabilization_of_closed
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_restrict_action
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.separated_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.separated_isom_of_diagonal
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.stage_full
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.slice_lift
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_stage_descent
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Evaluation

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.GroupScheme HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

variable {r : ℕ}
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Detect equivalence of a fully faithful leg by its image after comparison
with an equivalence whose composite is fully faithful. -/
theorem bigJFixed_equivalence {A B C D : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D]
    (l : A ⥤ C) (m : B ⥤ C) (p : C ⥤ D) (q : A ⥤ D) (q' : B ⥤ D)
    (u : l ⋙ p ≅ q) (v : m ⋙ p ≅ q') (hfull : l.Full) (hfaith : l.Faithful)
    (hm : m.IsEquivalence) (hf : q'.Full) (hg : q'.Faithful) :
    l.IsEquivalence ↔ q.essImage = q'.essImage := by
  rw [← Functor.essImage_eq_of_natIso u, ← Functor.essImage_eq_of_natIso v,
    Functor.essImage_comp_of_essSurj (F := m)]
  constructor
  · intro he
    exact Functor.essImage_comp_of_essSurj
  intro he
  have : (m ⋙ p).Full := Functor.Full.of_iso v.symm
  have : (m ⋙ p).Faithful := Functor.Faithful.of_iso v.symm
  have bij (x y : C) :=
    bijective_map_of_full_stage m p (m.objObjPreimageIso x) (m.objObjPreimageIso y)
  have : p.Full := ⟨fun {x y} => (bij x y).2⟩
  have : p.Faithful := ⟨fun {x y} => (bij x y).1⟩
  refine ⟨hfaith, hfull, ⟨fun y => ?_⟩⟩
  have hy : (l ⋙ p).essImage (p.obj y) := he.symm ▸
    (show p.essImage (p.obj y) from ⟨y, ⟨Iso.refl _⟩⟩)
  obtain ⟨x, ⟨a⟩⟩ := hy
  exact ⟨x, ⟨p.preimageIso (X := l.obj x) (Y := y) a⟩⟩

/-- When one stage stabilizes, another stabilizes precisely when their
evaluation functors have the same essential image on every test scheme. -/
theorem bigJFixed_stage_image (X : AffineEquivariantDMStack ℂ r) (hT : IsSplitTorusOver T)
    [IsFiltered (TorusReparametrizations T)]
    (R : ReparametrizedHomotopyFixedData X.stack X.action)
    (i j : TorusReparametrizations T) (U : Over S)
    (hj : ((R.colimit.cocone.leg j).hom.app ⟨op U⟩).toFunctor.IsEquivalence) :
    ((R.colimit.cocone.leg i).hom.app ⟨op U⟩).toFunctor.IsEquivalence ↔
      ((R.stages.forget.leg i).hom.app ⟨op U⟩).toFunctor.essImage =
      ((R.stages.forget.leg j).hom.app ⟨op U⟩).toFunctor.essImage := by
  let l (a : TorusReparametrizations T) := ((R.colimit.cocone.leg a).hom.app ⟨op U⟩).toFunctor
  let p := (R.toOriginal.hom.app ⟨op U⟩).toFunctor
  let q (a : TorusReparametrizations T) := ((R.stages.forget.leg a).hom.app ⟨op U⟩).toFunctor
  obtain ⟨e, _⟩ := R.compatible
  have iso (a : TorusReparametrizations T) : l a ⋙ p ≅ q a :=
    Cat.Hom.toNatIso ((TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{0,1}
      (⟨op U⟩ : LocallyDiscrete (Over S)ᵒᵖ)).toPrelaxFunctor.map₂Iso
      ((stackUnderlying (Scheme.fppfTopology.over S)).toPrelaxFunctor.map₂Iso (e a)))
  have hj' : (l j).IsEquivalence := hj
  obtain ⟨hf, hg⟩ := torusFixedStage_sliceFullFaithful X.stack X.action X.isDM.1
    (fun _ => isSeparatedHom_isomToBase_of_hasSeparatedUnramifiedDiagonal X.toStackOver.toBase
      (isSeparatedDMFiniteType_diagonal X.isDM.1 X.isDM.2.1)) R.stages j (op U)
  obtain ⟨hfull, hfaith⟩ := (R.stagePresentation hT).1 i U
  exact bigJFixed_equivalence (l i) (l j) p (q i) (q j) (iso i) (iso j)
    hfull hfaith hj' hf hg

/-- When evaluation from the reparametrized fixed stacks of the action and of its restrictions
along self-isogenies are closed immersions, after restriction along a finite self-isogeny the
identity stage suffices for the entire reparametrized fixed stack. -/
theorem bigJFixed_stabilize_of_closed (X : AffineEquivariantDMStack ℂ r) :
    let hT : IsSplitTorusOver T := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI := (torusReparametrizations_isFiltered hT).1
    (∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
      Stack.IsClosedImmersion R.toOriginalOver.left) →
    (∀ (b : {b : T ⟶ T // IsIsogeny b}) (R : ReparametrizedHomotopyFixedData
        (X.restrictGroup b.val).stack (X.restrictGroup b.val).action),
      Stack.IsClosedImmersion R.toOriginalOver.left) →
    ∃ b : {b : T ⟶ T // IsIsogeny b},
      let Z := X.restrictGroup b.val
      ∃ R : ReparametrizedHomotopyFixedData Z.stack Z.action,
        ∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
          (R.colimit.cocone.leg (TorusReparametrizations.ofIsogeny (𝟙 T) hT
            (isIsogeny_id T)))).app ⟨U⟩).toFunctor.IsEquivalence := by
  intro hT hX hZ
  let := (torusReparametrizations_isFiltered hT).1
  let one : {b : T ⟶ T // IsIsogeny b} := ⟨𝟙 T, isIsogeny_id T⟩
  let idx (a : {b : T ⟶ T // IsIsogeny b}) := TorusReparametrizations.ofIsogeny a.val hT a.property
  obtain ⟨b, P, hp⟩ := affineEquivariantDMStack_finite_stabilization_of_closed (fun _ : Unit => X)
    (fun _ => hX)
  let Z := X.restrictGroup b.val
  obtain ⟨t, R, hr⟩ := affineEquivariantDMStack_finite_stabilization_of_closed (fun _ : Unit => Z)
    (fun _ => hZ b)
  refine ⟨b, R (), ?_⟩
  rintro ⟨U⟩
  apply (bigJFixed_stage_image Z hT (R ()) (idx one) (idx t) U
    (hr t ⟨one, Category.id_comp _⟩ () (op U))).mpr
  let comp (a : {b : T ⟶ T // IsIsogeny b}) : {b : T ⟶ T // IsIsogeny b} :=
    ⟨a.val ≫ b.val, a.property.comp b.property⟩
  have compare (a : {b : T ⟶ T // IsIsogeny b}) :
      (((R ()).stages.forget.leg (idx a)).hom.app ⟨op U⟩).toFunctor.essImage =
      (((P ()).stages.forget.leg (idx (comp a))).hom.app ⟨op U⟩).toFunctor.essImage := by
    rw [TorusFixedDiagram.forget_essImage, TorusFixedDiagram.forget_essImage]
    change (HomotopyFixedFiber.evaluateToFiber (yonedaGrp.map a.val)
      (X.action.restrictGroup (yonedaGrp.map b.val)) U).essImage =
      (HomotopyFixedFiber.evaluateToFiber (yonedaGrp.map (a.val ≫ b.val)) X.action U).essImage
    rw [bigJFixed_fixed_image, yonedaGrp.map_comp]
  rw [compare one, compare t]
  exact (bigJFixed_stage_image X hT (P ()) (idx (comp one)) (idx (comp t)) U
    (hp (comp t) ⟨t, rfl⟩ () (op U))).mp (hp (comp one) ⟨one, rfl⟩ () (op U))


end HodgeAtoms
