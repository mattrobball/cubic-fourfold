module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportOpenRestrictionBijective
import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegreeHom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.markedCotangent_base_square
public noncomputable section

open CategoryTheory CategoryTheory.Limits Bicategory AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
/-- A faithful absolute map induces bijections on slice arrows between
families in the image of a slice section. -/
theorem bijective_of_slice_retraction
    {S : Scheme.{0}} {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {X Y : SchPseudofunctor.{0}}
    (hX : X = sliceExtension F) (hY : Y = sliceExtension G)
    (q : F ⟶ G) (Q : X ⟶ Y) (s : G ⟶ F)
    (hc : IsCoherentSliceComparison hX hY q Q)
    (T : Scheme.{0}) (g : T ⟶ S) (hf : (Q.app ⟨op T⟩).toFunctor.Faithful) :
    let t := LocallyDiscrete.mk (op (Over.mk g))
    let L := ((liftStrongTrans.{1} s).app t).toFunctor
    let R := ((liftStrongTrans.{1} q).app t).toFunctor
    (L ⋙ R ≅ 𝟭 _) →
    ∀ x y, (s.app t).toFunctor.essImage (ULiftHom.objDown.{1,1} x) →
      (s.app t).toFunctor.essImage (ULiftHom.objDown.{1,1} y) →
      Function.Bijective (fun f : x ⟶ y => R.map f) := by
  subst X Y
  obtain ⟨c,-⟩ := hc
  intro t L R e x y hx hy
  have : (inclFibre (F := F) T g).Faithful := inclFibre_faithful T g
  have hcomp : (inclFibre (F := F) T g ⋙ (Q.app ⟨op T⟩).toFunctor).Faithful :=
    ⟨fun {_ _} {_ _} h => (inclFibre (F := F) T g).map_injective
      ((Q.app ⟨op T⟩).toFunctor.map_injective h)⟩
  have hq : (q.app t).toFunctor.Faithful :=
    Functor.Faithful.of_comp_iso (H := inclFibre (F := F) T g ⋙ (Q.app ⟨op T⟩).toFunctor) (c T g).symm
  have hR : R.Faithful := by
    constructor
    intro a b f f' he
    apply ULift.ext
    apply (q.app t).toFunctor.map_injective
    exact congrArg ULift.down he
  obtain ⟨a,⟨u⟩⟩ := hx
  obtain ⟨b,⟨v⟩⟩ := hy
  let u' : L.obj (ULiftHom.objUp.{1,1} a) ≅ x := (ULiftHom.up : F.obj t ⥤ ULiftHom.{1} (F.obj t)).mapIso u
  let v' : L.obj (ULiftHom.objUp.{1,1} b) ≅ y := (ULiftHom.up : F.obj t ⥤ ULiftHom.{1} (F.obj t)).mapIso v
  apply Stacks.DerivedCategory.bijective_map_of_iso R u'.symm v'.symm
  refine ⟨fun _ _ h => R.map_injective h, ?_⟩
  intro f
  have bij := Stacks.EtaleCohomology.bijective_map_of_natIso e
    (A := ULiftHom.objUp.{1,1} a) (B := ULiftHom.objUp.{1,1} b) Function.bijective_id
  obtain ⟨z,hz⟩ := bij.2 f
  exact ⟨L.map z,hz⟩

end HodgeAtoms.Stack
