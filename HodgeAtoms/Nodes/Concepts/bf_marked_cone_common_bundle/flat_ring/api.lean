module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_sheaf
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.comm_ring_sheaf_universe_lift
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_sheaf
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import TauCeti.Algebra.Category.Ring.ULift

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Restriction from the slice to stack points identifies the entire presheaf
of rings with the universe lift of the big flat structure presheaf. -/
theorem pointsToBigFlat_ring_eq {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    {X : StackInGroupoids.{0}} (g : X.toSchPseudofunctor ⟶ sliceExtension F) :
    (Pseudofunctor.CoGrothendieck.map g ⋙ sliceExtensionTotalComparison F ⋙
      (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).op ⋙
        site.structureSheafAsSmall.{0, 1, 1}.obj =
      (commRingSheafUniverseLift.{1, 0, 0, 1}
        (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj := by
  let b := Pseudofunctor.CoGrothendieck.map g ⋙ sliceExtensionTotalComparison F
  have hb : b ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S =
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor :=
    CategoryTheory.Functor.ext (fun x => ((Pseudofunctor.CoGrothendieck.map g).obj x).fiber.2)
      (fun _ _ f => sliceExtensionTotalComparison_map_base_left_map g f)
  have h : b.op ⋙ site.carrierSheaf.obj =
      (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).op ⋙ Scheme.Γ := by
    rw [site.carrierSheaf_eq]
    exact congrArg (fun p => p.op ⋙ Scheme.Γ) hb
  exact congrArg (fun P => P ⋙ CommRingCat.uliftFunctor.{1}) h

set_option backward.isDefEq.respectTransparency false in
/-- The big flat ring on the total category of the extension depends
only on the base scheme, functorially. -/
theorem markedSliceRing {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T))) :
    (sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).op ⋙
        site.structureSheafAsSmall.{0, 1, 1}.obj =
      (Pseudofunctor.CoGrothendieck.forget (sliceExtension F)).op ⋙
        Scheme.Γ ⋙ CommRingCat.uliftFunctor.{1} := by
  let b := sliceExtensionTotalComparison F
  have hb : b ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S =
      Pseudofunctor.CoGrothendieck.forget (sliceExtension F) := by
    refine CategoryTheory.Functor.ext (fun x => x.fiber.2) ?_
    intro x y f
    change (b.map f).base.left = eqToHom x.fiber.2 ≫ f.base ≫ eqToHom y.fiber.2.symm
    rw [← sliceExtensionTotalComparison_map_base_left F f]
    simp [b]
  have h : b.op ⋙ site.carrierSheaf.obj =
      (Pseudofunctor.CoGrothendieck.forget (sliceExtension F)).op ⋙ Scheme.Γ := by
    rw [site.carrierSheaf_eq]
    exact congrArg (fun p => p.op ⋙ Scheme.Γ) hb
  exact congrArg (fun P => P ⋙ CommRingCat.uliftFunctor.{1}) h

set_option backward.isDefEq.respectTransparency false in
/-- A vertical arrow of the total category acts by transport of the
structure ring along the equality of its base schemes. -/
theorem markedVerticalRing {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    {x y : (sliceExtension F).CoGrothendieck} (f : x ⟶ y)
    (h : x.base = y.base) (hf : f.base = eqToHom h) :
    let P := (sliceExtensionTotalComparison F ⋙
      (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)).op ⋙
        site.structureSheafAsSmall.{0, 1, 1}.obj
    ∃ e : P.obj (op y) = P.obj (op x), P.map f.op = eqToHom e := by
  intro P
  unfold P
  rw [markedSliceRing F hF site]
  let G := Scheme.Γ ⋙ CommRingCat.uliftFunctor.{1}
  refine ⟨CategoryTheory.Functor.congr_obj (rfl : G = G) (op y.base) |>.trans
    (congrArg (fun u => G.obj (op u)) h.symm),?_⟩
  change G.map f.base.op = _
  rw [hf, eqToHom_op, eqToHom_map]

end HodgeAtoms.Stack
