module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 512
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor





/-- A presentation of a derived module with action-groupoid descent on a Deligne–Mumford stack X
over S by a complex of finite locally free, quasi-coherent modules on the small étale ringed site
of X. The termwise G-linearizations commute with the differential, and the presentation
isomorphism is compatible with descent by `CochainPresentationCompatSquare`. -/
structure EquivariantVectorBundlePresentation {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    {hDerivedProd : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)}
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {hDerivedTriple : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (tripDom (S := S) (G := G) toBase))}
    (K : DerivedCategory.{u + 1} (DifferentialStackModules X))
    (desc : EquivariantActionGroupoidDescent S G hX action K hProd hDerivedProd
      hTriple hDerivedTriple) where
  /-- The representing cochain complex of `𝒪_X`-modules. -/
  complex : CochainComplex (DifferentialStackModules X) ℤ
  /-- Each term is a vector bundle (finite locally free `𝒪_X`-module). -/
  locallyFree : ∀ n : ℤ,
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      (complex.X n)
  /-- Each term is quasi-coherent. -/
  quasicoherent : ∀ n : ℤ,
    (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
      (complex.X n)
  /-- `G`-linearization of each term. -/
  lin : ∀ n : ℤ,
    DmStackModuleLinearization S G hX action hProd hTriple (complex.X n)
  /-- Every differential commutes with the termwise linearizations. -/
  diff_equivariant : ∀ n : ℤ,
    (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd).map
        (complex.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
      (lin n).lin.hom ≫ (dmModulePullback action.smul hX hProd).map (complex.d n (n + 1))
  /-- Presentation isomorphism in `D(X)`. -/
  iso : DerivedCategory.Q.obj complex ≅ K
  /-- Compatibility of `iso` with the derived descent isomorphism `desc.descentIso` via the
  canonical derived-to-termwise pullback comparison. -/
  compatible :
    CochainPresentationCompatSquare hX action hProd hTriple desc complex lin diff_equivariant iso







end HodgeAtoms
