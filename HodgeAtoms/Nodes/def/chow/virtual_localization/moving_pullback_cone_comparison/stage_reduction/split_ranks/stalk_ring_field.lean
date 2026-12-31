module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_etale_stalk_iso_of_chart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.geometric_point_etale_point_exists
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldStrictHenselization
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The stalk ring at the point of the small étale site of `Spec Ω` induced by the identity
chart, for `Ω` an algebraically closed field, is a field: it is the étale local ring of
`Spec Ω` at its canonical geometric point. -/
theorem isField_stalkRing_specField {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (p : (etaleTopology (schemeStack (Spec (CommRingCat.of Ω))).toSchPseudofunctor).Point.{1})
    (ep : Nonempty (p.fiber ≅ geometricPointEtaleFiber
      (𝟙 (schemeStack (Spec (CommRingCat.of Ω))).toSchPseudofunctor))) :
    IsField ↥(p.presheafFiber.obj
      (structureSheafCommRing (schemeStack (Spec (CommRingCat.of Ω))).toSchPseudofunctor).obj) := by
  obtain ⟨ep⟩ := ep
  let S0 : StackInGroupoids.{0} := schemeStack (Spec (CommRingCat.of Ω))
  have hS0 : IsDeligneMumford S0 := schemeStack_isDeligneMumford _
  have hb : IsRepresentableWith (HoldsViaSome @Etale) (𝟙 S0.toSchPseudofunctor) :=
    (schemeStack_id_isRepresentableWith (Spec (CommRingCat.of Ω))).1
  have hhom : Stacks.Frobenius.specAlgebraMap Ω Ω = 𝟙 (Spec (CommRingCat.of Ω)) := by
    simp [Stacks.Frobenius.specAlgebraMap]
  obtain ⟨E, -⟩ := stackEtaleStalkEquiv_etaleLocalRing_of_chart p
    (⟨Ω, 𝟙 S0.toSchPseudofunctor⟩ : GeometricPoint S0) ep
    (𝟙 S0.toSchPseudofunctor) hb (Stacks.Frobenius.specAlgebraMap Ω Ω)
    (eqToIso (by rw [hhom]))
    (Stacks.AlgebraicGeometry.BigEtaleSite.containing (Spec (CommRingCat.of Ω)))
    (Stacks.AlgebraicGeometry.BigEtaleSite.contains_containing _)
  let O0 := structureSheafCommRing S0.toSchPseudofunctor
  let iso2 := (p.sheafToPresheafCompPresheafFiberIso (A := CommRingCat.{1})).app O0
  let e2 : ↥(p.presheafFiber.obj O0.obj) ≃+* ↥(p.sheafFiber.obj O0) :=
    iso2.commRingCatIsoToRingEquiv
  have E' : ↥(Stacks.AlgebraicGeometry.etaleLocalRing
      (Stacks.AlgebraicGeometry.BigEtaleSite.containing (Spec (CommRingCat.of Ω)))
      (Spec (CommRingCat.of Ω))
      (Stacks.AlgebraicGeometry.BigEtaleSite.contains_containing _)
      (Stacks.Frobenius.fieldGeometricPoint (k := Ω) Ω)) ≃+*
      ↥(p.sheafFiber.obj O0) := E
  have hET : IsField ↥(Stacks.AlgebraicGeometry.etaleLocalRing
      (Stacks.AlgebraicGeometry.BigEtaleSite.containing (Spec (CommRingCat.of Ω)))
      (Spec (CommRingCat.of Ω))
      (Stacks.AlgebraicGeometry.BigEtaleSite.contains_containing _)
      (Stacks.Frobenius.fieldGeometricPoint (k := Ω) Ω)) :=
    Stacks.Frobenius.isField_etaleLocalRing_fieldGeometricPoint Ω _ _
  exact MulEquiv.isField hET (e2.trans E'.symm).toMulEquiv

end HodgeAtoms
