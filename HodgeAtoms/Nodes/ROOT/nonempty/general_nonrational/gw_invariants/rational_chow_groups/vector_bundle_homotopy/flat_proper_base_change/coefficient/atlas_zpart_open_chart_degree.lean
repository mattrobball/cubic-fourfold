module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_fibre_rep_restrict

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api.finitePointFiberDegree_eq_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_isomorphic_map
import HodgeAtoms.Nodes.Stack.transport

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Precomposing a chart with an open immersion does not change the finite
point fibre degree at `rV`, when a finite scheme representation of the
original fibre has source projection factoring through the open immersion.
The two fibres are then represented by the same finite map to `Spec F`.
Step of `stack_flat_proper_atlas_zpart_hchart_pullback_mul`. -/
@[blueprint "atlas_zpart_open_chart_degree"]
theorem atlasZPartOpenChartDegree {F : Type u} [Field F]
    {U H : Scheme.{u}} (i : H ⟶ U) [IsOpenImmersion i]
    {W V : StackInGroupoids.{u}}
    (aU : StackInGroupoids.Hom (schemeStack U) W)
    (q : StackInGroupoids.Hom W V)
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V)
    (R : SpaceRep (aU.vcomp q) rV) (T : Scheme.{u})
    (e : yoneda.obj T ≅ R.space)
    (hfin : IsFinite (yoneda.preimage (e.hom ≫ R.toBase)))
    (τH : T ⟶ H) (hτ : τH ≫ i = yoneda.preimage (e.hom ≫ R.toSource)) :
    finitePointFiberDegree (((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q) rV =
      finitePointFiberDegree (aU.vcomp q) rV := by
  obtain ⟨R', e', hfin', hbase⟩ :=
    atlasFibreRepRestrict_sameBase i aU q rV R T e hfin τH hτ
  rw [finitePointFiberDegree_eq_of_finiteSpaceRep _ rV R' T e' hfin',
    finitePointFiberDegree_eq_of_finiteSpaceRep _ rV R T e hfin]
  have hmap : yoneda.preimage (e'.hom ≫ R'.toBase) =
      yoneda.preimage (e.hom ≫ R.toBase) := congrArg yoneda.preimage hbase
  rw [hmap]

/-- Precomposing a chart with an open immersion does not change the finite
point fibre degree, when a finite scheme representation of that chart's fibre
has source projection factoring through the open. Step of
`stack_flat_proper_atlas_zpart_hchart_pullback_mul`. -/
@[blueprint "atlas_zpart_open_chart_degree_self"]
theorem atlasZPartOpenChartDegree_self {F : Type u} [Field F]
    {U H : Scheme.{u}} (i : H ⟶ U) [IsOpenImmersion i]
    {X : StackInGroupoids.{u}}
    (aU : StackInGroupoids.Hom (schemeStack U) X)
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X)
    (R : SpaceRep aU r) (T : Scheme.{u})
    (e : yoneda.obj T ≅ R.space)
    (hfin : IsFinite (yoneda.preimage (e.hom ≫ R.toBase)))
    (τH : T ⟶ H) (hτ : τH ≫ i = yoneda.preimage (e.hom ≫ R.toSource)) :
    finitePointFiberDegree ((HodgeAtoms.schemeStackMap i).vcomp aU) r =
      finitePointFiberDegree aU r := by
  let q : StackInGroupoids.Hom X X := Pseudofunctor.StrongTrans.id _
  let R0 : SpaceRep (aU.vcomp q) r :=
    spaceRep_transport (k := 𝟙 X.toSchPseudofunctor)
      (Iso.refl _) (Pseudofunctor.StrongTrans.rightUnitor r)
      (fun _ => Functor.FullyFaithful.id _) R
  have hsrc : R0.toSource = R.toSource :=
    spaceRep_transport_toSource _ _ _ R
  have hbase : R0.toBase = R.toBase :=
    spaceRep_transport_toBase _ _ _ R
  have hτ0 : τH ≫ i = yoneda.preimage (e.hom ≫ R0.toSource) := by
    rw [hsrc]
    exact hτ
  have hfin0 : IsFinite (yoneda.preimage (e.hom ≫ R0.toBase)) := by
    rw [hbase]
    exact hfin
  have hdeg := atlasZPartOpenChartDegree i aU q r R0 T e hfin0 τH hτ0
  have hunit := finitePointFiberDegree_isomorphic_map (r := r)
    (p := aU.vcomp q) (p' := aU)
    ⟨Pseudofunctor.StrongTrans.rightUnitor aU⟩
  have huniti := finitePointFiberDegree_isomorphic_map (r := r)
    (p := ((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q)
    (p' := (HodgeAtoms.schemeStackMap i).vcomp aU)
    ⟨Pseudofunctor.StrongTrans.rightUnitor ((HodgeAtoms.schemeStackMap i).vcomp aU)⟩
  exact huniti.symm.trans (hdeg.trans hunit)

end HodgeAtoms.Stack
