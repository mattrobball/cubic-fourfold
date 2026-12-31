module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The extension of the represented fppf slice stack of a separated scheme of
finite type is itself a separated DM stack of finite type over the base. -/
@[blueprint "represented_slice_dm_finite_type"]
theorem representedSliceDMFiniteType {S : Scheme.{u}} (Y : Over S) [IsSeparated Y.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] (X : FppfSliceStack S)
    (_represents : X.val = CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj Y)) :
    IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2) := by
  obtain ⟨e, he⟩ := ofSlice_ofPresheaf_equiv_schemeStack Y X.property.1 X.property.2 _represents
  exact isSeparatedDMFiniteType_of_isFiberwiseEquiv e he (schemeStackOver_dm_ft Y)

/-- The represented scheme action expressed in the coherent-action model of
equivariant Chow, after restricting the labels to a coordinate torus. -/
@[blueprint "scheme_action_equivariant_chow_stack"]
def schemeActionEquivariantChowStack {R : Type u} [CommRing R]
    (G : Grp (Over (Spec (CommRingCat.of R)))) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom] (Y : Over (Spec (CommRingCat.of R))) [ModObj G.X Y]
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme R (ULift (Fin r)) ⟶ G) :
    AffineEquivariantDMStack R r := by
  let H := stackActionQuotient_ofScheme G Y
  let X := H.choose
  let A := H.choose_spec.choose
  exact ⟨X, A.restrictGroup (yonedaGrp.map ρ),
    representedSliceDMFiniteType Y X H.choose_spec.choose_spec.1⟩

end HodgeAtoms.Stack
