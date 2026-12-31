module
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.api.strong_transformation.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_order_chart
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_extension
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_charts
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map ι)
/-- Transport étale chart tests across a change of presentation of the ambient map. -/
theorem bigJFixed_ordered_slice {Z M : FppfSliceStack S}
    (δ : Z.val ⟶ M.val)
    (i : (OnBase Z).X.toSchPseudofunctor ⟶ sliceExtension M.val)
    (hδ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (sliceExtensionMap δ) i)) (hZ : IsSeparatedDMFiniteType (OnBase Z))
    (good : M.val.CoGrothendieck → Prop)
    (bc : ∀ {x y}, (x ⟶ y) → good y → good x)
    (test : ∀ (D : Type) [CommRing D] [IsNoetherianRing D] [ConnectedSpace (Spec (.of D))]
      (base : Spec (.of D) ⟶ S) [LocallyOfFiniteType base]
      (a : Z.val.obj ⟨op (Over.mk base)⟩) (r : Over.mk (𝟙 S) ⟶ Over.mk base),
      ∃ (V : Over S) (v : V ⟶ Over.mk base), Smooth v.left ∧
        (∃ w : Over.mk (𝟙 S) ⟶ V, w ≫ v = r) ∧
        good ⟨V, (δ.app ⟨op V⟩).toFunctor.obj
          ((Z.val.map v.op.toLoc).toFunctor.obj a)⟩) :
    let X := OnBase Z
    ∀ z : X.X.toSchPseudofunctor.obj ⟨op S⟩, X.str z = 𝟙 S →
      ∃ (U : Scheme.{0}) (q : StackInGroupoids.Hom (schemeStack U) X.X),
      IsRepresentableWith (HoldsViaSome @Etale) q ∧
      (∃ a : S ⟶ U, Nonempty ((q.app ⟨op S⟩).toFunctor.obj
        (show ULift.{1} (Discrete (S ⟶ U)) from ⟨⟨a⟩⟩) ≅ z)) ∧
      good ((i.app ⟨op U⟩).toFunctor.obj ((q.app ⟨op U⟩).toFunctor.obj
        (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))).1 := by
  intro X z hz
  let d := StackOver.ofSliceMap Z.property.1 M.property.1 Z.property.2 M.property.2 δ
  have charts := bigJFixed_ordered_charts (Z := Z) (M := M) d hZ good @bc
  obtain ⟨U,p,hp,pt,hg⟩ := charts (by
    intro D₀ _ _ _ base _ a t
    obtain ⟨V,v,sm,l,h⟩ := test D₀ base a t
    let e := sliceMapOfStackOverHom_ofSliceMap_iso (F := Z) (H := M) δ
    let y := (Z.val.map v.op.toLoc).toFunctor.obj a
    exact ⟨V,v,sm,l,bc ((ι M.val V).map ((e.hom.as.app ⟨op V⟩).toNatTrans.app y)) h⟩) z hz
  refine ⟨U,p,hp,pt,?_⟩
  let y := (p.app ⟨op U⟩).toFunctor.obj (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  obtain ⟨l⟩ := hδ
  unfold d at hg
  rw [StackOver.ofSliceMap_left] at hg
  exact bc ((l.inv.as.app ⟨op U⟩).toNatTrans.app y).1 hg
end HodgeAtoms
