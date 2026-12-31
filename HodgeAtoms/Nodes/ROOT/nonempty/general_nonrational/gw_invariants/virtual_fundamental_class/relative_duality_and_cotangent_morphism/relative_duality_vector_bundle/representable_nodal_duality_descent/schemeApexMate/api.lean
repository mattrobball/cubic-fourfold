module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.etale_derived_base_change_scheme_apex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_two_fibre_product_is_deligne_mumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.schemeNodalSquareCell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nodal_cartesian_mate_via_apex

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "DM[" X "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- On a stack square over a Cartesian square of schemes whose cells agree, the nodal
stack-square derived comparison equals the scheme-apex derived comparison at every
small-étale derived object. -/
theorem schemeApexMate
    {C T C' T' : Scheme.{0}} {q : C ⟶ T} {q' : C' ⟶ T'} {g : T' ⟶ T} {k : C' ⟶ C}
    (r_sq : IsPullback k q' q g)
    (sqE : Square[(schemeStack C').toSchPseudofunctor;
      schemeStackMap k, schemeStackMap q';
      schemeStackMap q, schemeStackMap g])
    (hCell : cartesianSquareCell sqE = schemeNodalSquareCell r_sq) :
    ∀ X : DerivedCategory.{1}
        (HodgeAtoms.Stack.DifferentialStackModules (schemeStack C)),
      nodalCartesianDerivedComparison sqE (DM[C]) (DM[T]) (DM[C']) (DM[T']) X =
        etaleDerivedBaseChangeSchemeApex q g q' k r_sq
          (schemeTwoFibreProduct_isDeligneMumford q g) X := by
  intro X
  let model := cartesianStackApex q g q' k r_sq
  let P := twoFibreProductStack (schemeStackMap q) (schemeStackMap g)
  let p : StackInGroupoids.Hom P (schemeStack C) :=
    TauCeti.Stack.twoFiberProduct.fst.{1, 0} (schemeStackMap q) (schemeStackMap g)
  let r : StackInGroupoids.Hom P (schemeStack T') :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} (schemeStackMap q) (schemeStackMap g)
  have hglue :
      (Bicategory.whiskerRightIso model.2.1 (schemeStackMap q)).hom ≫
        (cartesianSquareCell sqE).hom =
      (Bicategory.associator model.1.hom p (schemeStackMap q)).hom ≫
        (Bicategory.whiskerLeftIso model.1.hom
          (twoFibreProductComm.{0, 1} (schemeStackMap q) (schemeStackMap g))).hom ≫
        (Bicategory.associator model.1.hom r (schemeStackMap g)).inv ≫
        (Bicategory.whiskerRightIso model.2.2 (schemeStackMap g)).hom := by
    rw [hCell]
    ext i x
    exact Discrete.hom_eq
  have h := nodalCartesianMate_viaApex_of_glue sqE (DM[C]) (DM[T]) (DM[C']) (DM[T'])
    (schemeTwoFibreProduct_isDeligneMumford q g) model.1 model.2.1 model.2.2 hglue X
  rw [etaleDerivedBaseChangeSchemeApex_eq]
  exact h

end HodgeAtoms
