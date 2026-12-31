module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_at_square
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_at_square

public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)


/-- Give the target coefficient and its action identity on the specified square. -/
theorem bigJFixed_curve_at_square_iff {S : Scheme.{0}} {X M Z W T J : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hM : IsDeligneMumford M) (hZ : IsDeligneMumford Z)
    (hW : IsDeligneMumford W) (hS : IsDeligneMumford (schemeStack S)) (hT : IsDeligneMumford T)
    (p a : StackInGroupoids.Hom T (schemeStack S))
    (group : StackInGroupoids.Hom T J) (point : StackInGroupoids.Hom W J)
    (K : D[schemeStack S])
    (α : (dmStackDerivedPullback a hS hT).obj K ⟶ (dmStackDerivedPullback p hS hT).obj K)
    (f : StackInGroupoids.Hom X M) (F : StackInGroupoids.Hom X (schemeStack S))
    (θ : StackInGroupoids.Hom Z X) (r : StackInGroupoids.Hom Z W) (τ : StackInGroupoids.Hom W M)
    (k : StackInGroupoids.Hom Z Z) (c : Cell(Z,W;r,k.vcomp r))
    (A : D[W]) (e : A ≅ (dmStackDerivedPullback τ hM hW).obj
      ((R*(f,hM,hX)).obj ((dmStackDerivedPullback F hS hX).obj K))) (x : A ⟶ A)
    (sq : TwoCartesianSquareAt (Y := Z.toSchPseudofunctor) f τ θ r) :
    bigJFixed_curve_at_square hX hM hZ hW hS hT p a group point K α f F θ r τ k c A e x sq ↔
    let G := θ.vcomp F
    let G' := (k.vcomp θ).vcomp F
    let w := (Bicategory.associator (B := SchPseudofunctor.{0}) k θ F).symm
    ∃ (i : StackInGroupoids.Hom Z T) (u : Cell(Z,schemeStack S;i.vcomp p,G))
      (v : Cell(Z,schemeStack S;i.vcomp a,G'))
      (χ : (dmStackDerivedPullback G' hS hZ).obj K ⟶ (dmStackDerivedPullback G hS hZ).obj K),
      Nonempty Cell(Z,J;i.vcomp group,r.vcomp point) ∧
      bigJFixed_target_coefficient hS hT hZ p a i u v K α χ ∧
      let m := e.hom ≫ mapBaseChange hM hX hZ hS f F θ hW (cartesianSquareCell sq).symm (Iso.refl _) K
      x ≫ m = m ≫ mapRestriction hW hZ hZ hS r G k c w K ≫ (R*(r,hW,hZ)).map χ := Iff.rfl

end HodgeAtoms.Stack
