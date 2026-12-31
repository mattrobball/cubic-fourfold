module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_vertical
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_loop
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.label_postcomp
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
variable {S : Scheme.{0}} {H : Grp (Over S)} {X : FppfSliceStack S}
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
local notation "D" => (Over.forget S).op.toPseudofunctor
local notation "A" => (trivialCoherentAction (yonedaGrp.obj H) X.val).action

/-- Identify the absolute loop with the tautological label. -/
theorem bigJFixed_loop_label_iso {Y : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (U : Over S) (x : X.val.obj ⟨op U⟩) (g : U ⟶ H.X) (p : A ⟶ (π).comp ((D).comp Y)) :
    bigJFixed_label_loop U x g p = (Pseudofunctor.CoGrothendieck.ι Y U.left).map
      (trivialActionLabelIso (yonedaGrp.obj H) X.val ((D).comp Y) p U g x).hom := by
  let I := Pseudofunctor.CoGrothendieck.ι Y U.left
  let v := (yonedaGrp.obj H).singleObjSection.toFunctor.obj (op U)
  let z := (p.app ⟨v⟩).toFunctor.obj x
  let u := (Y.mapId ⟨op U.left⟩).hom.toNatTrans
  let l := (bigJFixed_label_loop U x g p).fiber ≫ u.app z
  have hl : bigJFixed_label_loop U x g p = I.map l := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by rfl) ?_
    simp [I,l,u,z,Category.assoc,← Cat.Hom₂.comp_app]
    exact (Category.comp_id _).symm
  rw [hl,trivialActionLabelIso_hom]
  apply congrArg I.map
  dsimp only [l,bigJFixed_label_loop]
  rw [Category.assoc]
  have mapid (z : Y.obj ⟨op U.left⟩) :
      (((D).comp Y).mapId ⟨op U⟩).hom.toNatTrans.app z =
      u.app z := by
    change (Y.map₂ (𝟙 (𝟙 ⟨op U.left⟩))).toNatTrans.app z ≫ u.app z = _
    rw [Y.map₂_id]
    exact Category.id_comp _
  erw [mapid]
  rfl

/-- Passing to the slice extension identifies the fibre label with the
absolute loop by a single vertical comparison, independent of the label. -/
theorem bigJFixed_label_inclusion {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (r : A ⟶ (π).comp Z) {j : Z ⟶ (D).comp (sliceExtension Z)}
    (hj : IsSliceInclusion.{1,0,0,1} Z j)
    (U : Over S) (x : X.val.obj ⟨op U⟩) :
    let v := (yonedaGrp.obj H).singleObjSection.toFunctor.obj (op U)
    let y := (r.app ⟨v⟩).toFunctor.obj x
    let J := inclFibre (F := Z) U.left U.hom
    let I := Pseudofunctor.CoGrothendieck.ι (sliceExtension Z) U.left
    let p := r ≫ (π).whiskerLeft j
    ∃ d : I.obj (J.obj y) ≅ I.obj ((p.app ⟨v⟩).toFunctor.obj x),
      d.hom.base = 𝟙 U.left ∧ ∀ g : U ⟶ H.X,
      I.map (J.map (trivialActionLabelIso (yonedaGrp.obj H) X.val Z r U g x).hom) ≫ d.hom =
        d.hom ≫ bigJFixed_label_loop U x g p := by
  intro v y J I p
  obtain ⟨hj,_⟩ := hj
  let h : J = (j.app ⟨op U⟩).toFunctor := (hj U).symm
  let d := (eqToIso h).app y
  refine ⟨I.mapIso d,rfl,?_⟩
  intro g
  rw [bigJFixed_loop_label_iso]
  unfold p
  rw [← trivialActionLabelIso_postcomp,Functor.mapIso_hom,← I.map_comp,← I.map_comp]
  exact congrArg I.map ((eqToIso h).hom.naturality _)
end HodgeAtoms
