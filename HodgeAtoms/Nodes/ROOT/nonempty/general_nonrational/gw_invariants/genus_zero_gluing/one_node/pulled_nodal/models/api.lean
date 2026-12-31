module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_projection_nodal_inputs
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.is_representable_with_fst
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- A flat family represented on all tests by prestable schemes gives the nodal
duality inputs after base change to a separated finite type DM stack. -/
theorem isProperNodalFamily_of_models {X S X' : StackInGroupoids.{0}}
    {M : StackOver (Spec (.of ℂ))} (hM : IsSeparatedDMFiniteType M)
    {π : StackInGroupoids.Hom X S} {π' : StackInGroupoids.Hom X' M.X}
    {k : StackInGroupoids.Hom X' X} {g : StackInGroupoids.Hom M.X S}
    (hsq : IsTwoCartesian π' k g π)
    (hflat : IsRepresentableWith (HoldsViaSome @Flat) π)
    (models : ∀ (W : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack W) S),
      ∃ (R : SpaceRep π t) (C : Scheme.{0}) (f : C ⟶ W),
        TauCeti.AlgebraicGeometry.PrestableFamily f ∧
        HoldsViaSome @LocallyOfFinitePresentation R.toBase ∧
        ∃ e : R.space ≅ yoneda.obj C, e.hom ≫ yoneda.map f = R.toBase) :
    IsProperNodalFamily π' := by
  let P : BaseHomProperty.{0} := fun {A W} a => ∃ (C : Scheme.{0}) (f : C ⟶ W),
    TauCeti.AlgebraicGeometry.PrestableFamily f ∧
    HoldsViaSome @LocallyOfFinitePresentation a ∧
    ∃ e : A ≅ yoneda.obj C, e.hom ≫ yoneda.map f = a
  have hP : IsRepresentableWith P π := by
    refine ⟨hflat.1, hflat.2.1, fun W t => ?_⟩
    obtain ⟨R, C, f, hf, hfp, e, he⟩ := models W t
    exact ⟨R, C, f, hf, hfp, e, he⟩
  have hP' := isRepresentableWith_fst_of_isTwoCartesian hsq hP
  have hflat' := isRepresentableWith_fst_of_isTwoCartesian hsq hflat
  have hc := isSeparatedDMFiniteType_compactSpace hM
  have hd := isSeparatedDMFiniteType_hasQcqsDiagonal hM
  obtain ⟨hu, hq, hp, hl, ha, -⟩ := HodgeAtoms.nodalInputsOfModels π' hM.1 hc hd hflat'
    (fun W t => by
      obtain ⟨R, C, f, hf, hfp, e, he⟩ := hP'.2.2 W t
      exact ⟨R, C, f, hf, hfp, e, he⟩)
  exact ⟨hu, hc, hq, hd, hp, hflat', hl, ha⟩

end HodgeAtoms.Stack
