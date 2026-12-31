module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import StacksFrontier.AlgebraicGeometry.CardinalGeneratedColimit.Basic
import StacksFrontier.AlgebraicGeometry.DeRham.LineBundle.LaurentChartDictionary
import StacksFrontier.AlgebraicGeometry.DeRham.LineBundle.LaurentPullbackDifferential
import StacksFrontier.Topology.Sheaves.Modules.Differentials
import TauCeti.AlgebraicGeometry.Modules.Sections

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- On affine schemes, the global differentials are spanned by the differentials of
global functions. -/
@[blueprint "stack_relative_differential_scheme_span_range_d"]
theorem schemeDifferentialPair_span_range_d_eq_top {V W : Scheme.{u}} [IsAffine V]
    [IsAffine W] (q : V ⟶ W) :
    Submodule.span (↑(V.presheaf.obj (op ⊤)))
        (Set.range fun a : ↑(V.presheaf.obj (op ⊤)) => (schemeDifferentialPair q).2.d a) =
      ⊤ := by
  let e : (schemeDifferentialPair q).1 ≅ Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials q :=
    (Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise
      (Stacks.AlgebraicGeometry.inverseImageStructureMap q)).symm
  have hcompat : (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation q).postcomp e.inv.val =
      (schemeDifferentialPair q).2 :=
    Stacks.AlgebraicGeometry.SheafOfModules.moduleOfDifferentialsIsoSectionwise_compatible
      (Stacks.AlgebraicGeometry.inverseImageStructureMap q)
  have hspan : Submodule.span (↑(V.presheaf.obj (op ⊤)))
      (Set.range ⇑(Stacks.AlgebraicGeometry.Scheme.Hom.universalDSections q ⊤)) = ⊤ :=
    Stacks.AlgebraicGeometry.Scheme.Hom.span_range_universalDSections_eq_top_of_isAffineOpen q (isAffineOpen_top V)
  letI := AlgebraicGeometry.Scheme.Modules.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensCarrierAbPresheaf
    (M := (schemeDifferentialPair q).1) (U := ⊤)
  let L := Stacks.AlgebraicGeometry.Scheme.Modules.sectionsLinearEquivOfIso e.symm ⊤
  have h := Stacks.AlgebraicGeometry.CardinalGeneration.span_range_linearEquiv_symm_eq_top
    L.symm (Stacks.AlgebraicGeometry.Scheme.Hom.universalDSections q ⊤) hspan
  have hfam : (fun a : ↑(V.presheaf.obj (op ⊤)) =>
        L (Stacks.AlgebraicGeometry.Scheme.Hom.universalDSections q ⊤ a)) =
      (fun a : ↑(V.presheaf.obj (op ⊤)) => (schemeDifferentialPair q).2.d a) := by
    funext a
    exact (Stacks.AlgebraicGeometry.Scheme.Modules.sectionsLinearEquivOfIso_apply e.symm ⊤ _).trans
      (PresheafOfModulesOfCommRing.Derivation.congr_d hcompat a)
  simp only [LinearEquiv.symm_symm] at h
  rwa [hfam] at h

end HodgeAtoms
