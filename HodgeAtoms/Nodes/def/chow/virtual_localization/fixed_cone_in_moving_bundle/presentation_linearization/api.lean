module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.EquivariantVectorBundlePresentation
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.presentation_projection

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false
unseal dmModulePullback in
seal DerivedCategory.Q in
/-- The last term maps equivariantly to cohomology with its induced linearization. -/
theorem EquivariantVectorBundlePresentation.topTerm_equivariant
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    {hX : IsDeligneMumford X}
    {act : DmStackGroupAction (S := S) (G := G) X toBase}
    {hP : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {hT : IsDeligneMumford (tripDom (G := G) toBase)}
    {K : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    {desc : EquivariantActionGroupoidDescent S G hX act K hP (smallEtaleHasDerivedCategory _)
      hT (smallEtaleHasDerivedCategory _)}
    (R : EquivariantVectorBundlePresentation hX act hP hT K desc)
    (n : ℤ) (hd : R.complex.d n (n + 1) = 0)
    (j : (CochainComplex.singleFunctor _ n).obj (R.complex.X n) ⟶ R.complex)
    (hj : j.f n = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n (R.complex.X n)).hom) :
    let p : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X := groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩
    let F := dmModulePullback p hX hP
    let A := dmModulePullback act.smul hX hP
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules X) n
    let q := (DerivedCategory.singleFunctorCompHomologyFunctorIso (DifferentialStackModules X) n).inv.app (R.complex.X n) ≫
      H.map (DerivedCategory.Q.map j) ≫ H.map R.iso.hom
    ∀ l : F.obj (H.obj K) ⟶ A.obj (H.obj K),
      @IsInducedCohomologyLinearization (groupSchemeActionProduct G ⟨X, toBase⟩).X X
        p act.smul hX hP (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory _)
        K desc.descentIso.hom n l →
      F.map q ≫ l = (R.lin n).lin.hom ≫ A.map q := by
  intro p F A H q l hl
  obtain ⟨ep, ea, hp, ha, hs⟩ := hl
  obtain ⟨u, hu, hq⟩ := presentation_topProjection_eq n R.complex hd R.iso j hj
  let g := inducedEtaleRingedToposMorphism p hX hP
  let a := inducedEtaleRingedToposMorphism act.smul hX hP
  have : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
  have : A.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ a).choose
  obtain ⟨hF, hfp⟩ := IsDerivedPullbackHomologyComparison.exists g n ep hp
  obtain ⟨hA, hap⟩ := IsDerivedPullbackHomologyComparison.exists a n ea ha
  have : F.PreservesHomology := hF
  have : A.PreservesHomology := hA
  let f : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R.complex ⟶
      (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj R.complex :=
    { f := fun i => (R.lin i).lin.hom
      comm' := fun i k hik => by
        change i + 1 = k at hik
        subst k
        exact (R.diff_equivariant i).symm }
  have hc := (CochainPresentationCompatSquare_iff hX act hP hT desc R.complex R.lin
    R.diff_equivariant R.iso).mp R.compatible
  unfold q
  rw [hq]
  exact presentation_topProjection_equivariant F A (dmStackDerivedPullback p hX hP)
    (dmStackDerivedPullback act.smul hX hP) n R.complex u hu R.iso desc.descentIso.hom f
    ((Sheaf.ringedToposPullbackCochainComparison _ _ g).app R.complex)
    ((Sheaf.ringedToposPullbackCochainComparison _ _ a).app R.complex)
    hc ep ea l hs (hfp R.complex) (hap R.complex)

end HodgeAtoms
