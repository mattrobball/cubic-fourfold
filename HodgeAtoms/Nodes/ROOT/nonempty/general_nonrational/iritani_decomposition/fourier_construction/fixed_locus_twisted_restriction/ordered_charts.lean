module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom_lift.api
public import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_stack_map_to_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_refinement
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.to_big_fppf_cat
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map ι cartesianLift)

/-- Pass from pointed smooth refinements to étale neighbourhoods of the stack. -/
theorem bigJFixed_ordered_charts {Z M : FppfSliceStack S}
    (i : StackOver.Hom (OnBase Z) (OnBase M)) (hZ : IsSeparatedDMFiniteType (OnBase Z))
    (good : M.val.CoGrothendieck → Prop)
    (bc : ∀ {x y}, (x ⟶ y) → good y → good x)
    (test : ∀ (D : Type) [CommRing D] [IsNoetherianRing D] [ConnectedSpace (Spec (.of D))]
      (base : Spec (.of D) ⟶ S) [LocallyOfFiniteType base]
      (a : Z.val.obj ⟨op (Over.mk base)⟩) (r : Over.mk (𝟙 S) ⟶ Over.mk base),
      ∃ (V : Over S) (v : V ⟶ Over.mk base), Smooth v.left ∧
        (∃ w : Over.mk (𝟙 S) ⟶ V, w ≫ v = r) ∧
        good ⟨V, ((sliceMapOfStackOverHom (F := Z) (H := M) i).app ⟨op V⟩).toFunctor.obj
          ((Z.val.map v.op.toLoc).toFunctor.obj a)⟩) :
    let X := OnBase Z
    ∀ z : X.X.toSchPseudofunctor.obj ⟨op S⟩, X.str z = 𝟙 S →
      ∃ (U : Scheme.{0}) (q : StackInGroupoids.Hom (schemeStack U) X.X),
      IsRepresentableWith (HoldsViaSome @Etale) q ∧
      (∃ a : S ⟶ U, Nonempty ((q.app ⟨op S⟩).toFunctor.obj
        (show ULift.{1} (Discrete (S ⟶ U)) from ⟨⟨a⟩⟩) ≅ z)) ∧
      good ((i.left.app ⟨op U⟩).toFunctor.obj ((q.app ⟨op U⟩).toFunctor.obj
        (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))).1 := by
  intro X z hz
  obtain ⟨D,_,_,_,p,hp,ft,r,⟨hr⟩⟩ := bigJFixed_etale_source X hZ z
  let B := Spec (.of D)
  let x := (p.app ⟨op B⟩).toFunctor.obj (show ULift.{1} (Discrete (B ⟶ B)) from ⟨⟨𝟙 B⟩⟩)
  let base := X.str x
  have nat (L : Scheme.{0}) (f : L ⟶ B) :
      (p.app ⟨op L⟩).toFunctor.obj (show ULift.{1} (Discrete (L ⟶ B)) from ⟨⟨f⟩⟩) ≅
        (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x := by
    let e := (Cat.Hom.toNatIso (p.naturality f.op.toLoc)).app
      (show ULift.{1} (Discrete (B ⟶ B)) from ⟨⟨𝟙 B⟩⟩)
    exact eqToIso (congrArg (fun g : L ⟶ B => (p.app ⟨op L⟩).toFunctor.obj
      (show ULift.{1} (Discrete (L ⟶ B)) from ⟨⟨g⟩⟩)) (Category.comp_id f).symm) ≪≫ e
  have hb : r ≫ base = 𝟙 S := by
    refine (StacksBridge.str_pullback X r x).symm.trans (Eq.trans ?_ hz)
    exact hom_eq (yoneda.obj S) ((X.toBase.app ⟨op S⟩).toFunctor.map ((nat S r).inv ≫ hr.hom))
  let a : Z.val.obj ⟨op (Over.mk base)⟩ := (SliceExtension.base_eq x).symm ▸ x.1.fiber
  let e : SliceExtension.mk base a ≅ x := eqToIso (SliceExtension.mk_eta x)
  obtain ⟨V,v,sm,⟨w,hw⟩,hg⟩ := test D base a (Over.homMk r hb)
  have : LocallyOfFiniteType (Over.mk base).hom := ft
  obtain ⟨U,_,_,_,u,het,t,ht⟩ := bigJFixed_etale_refinement v w
  let f := (u ≫ v).left
  let q := (schemeStackMap f).vcomp p
  refine ⟨U.left,q,compositionRepresentableEtale _ _ (schemeStackMap_representableEtale f) hp,
    ⟨t.left,?_⟩,?_⟩
  · have hf : t.left ≫ f = r := by
      change (t ≫ u ≫ v).left = r
      rw [← Category.assoc, ht, hw]
      rfl
    change Nonempty ((p.app ⟨op S⟩).toFunctor.obj
      (show ULift.{1} (Discrete (S ⟶ B)) from ⟨⟨t.left ≫ f⟩⟩) ≅ z)
    rw [hf]
    exact ⟨hr⟩
  let G := sliceMapOfStackOverHom (F := Z) (H := M) i
  let b := (Z.val.map (u ≫ v).op.toLoc).toFunctor.obj a
  let c := (Z.val.map v.op.toLoc).toFunctor.obj a
  let l := (nat U.left f) ≪≫ (SliceExtension.pull f).mapIso e.symm ≪≫ (isoP (u ≫ v) a).symm
  let J := (i.left.app ⟨op U.left⟩).toFunctor
  have eq : J.obj (SliceExtension.mk U.hom b) =
      (inclFibre (F := M.val) U.left U.hom).obj ((G.app ⟨op U⟩).toFunctor.obj b) := by
    unfold J
    rw [← sliceMapExtension_app (F := Z) (H := M) i U.left]
    exact Functor.congr_obj (sliceMap_inclFibre_eq G U.left U.hom) b
  let h : (⟨U,b⟩ : Z.val.CoGrothendieck) ⟶ ⟨V,c⟩ :=
    (ι Z.val U).map ((Cat.Hom.toNatIso (Z.val.mapComp v.op.toLoc u.op.toLoc)).hom.app a) ≫
      cartesianLift (F := Z.val) c u
  change good (J.obj ((p.app ⟨op U.left⟩).toFunctor.obj
    (show ULift.{1} (Discrete (U.left ⟶ B)) from ⟨⟨𝟙 U.left ≫ f⟩⟩))).1
  rw [Category.id_comp]
  exact bc (J.map l.hom ≫ eqToHom eq).1 (bc ((map G).map h) hg)
end HodgeAtoms
