module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_conjugate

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

/-- The inverse differential of the actual target translation specifies
the tangent coefficient at the group point, in a fixed bundle model. -/
theorem bigJFixed_target_point_of {S : Scheme.{0}} {T J : StackInGroupoids.{0}}
    (hS : IsDeligneMumford (schemeStack S)) (hT : IsDeligneMumford T)
    (p a : StackInGroupoids.Hom T (schemeStack S))
    (group : StackInGroupoids.Hom T J) (point : StackInGroupoids.Hom (schemeStack S) J)
    (w : StackInGroupoids.Hom (schemeStack S) T) (hw : w.vcomp group = point)
    (r : StackInGroupoids.Hom (schemeStack S) (schemeStack S))
    (hp : Cell(schemeStack S,schemeStack S;w.vcomp p,Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor))
    (ha : Cell(schemeStack S,schemeStack S;w.vcomp a,r))
    {K L : D[schemeStack S]} (hK : IsBundleComplex K) (φ : K ≅ L) :
    let id₀ := Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
    let P := dmStackDerivedPullback p hS hT
    let A := dmStackDerivedPullback a hS hT
    let F := dmStackDerivedPullback w hT hS
    let I := dmStackDerivedPullback id₀ hS hS
    let R := dmStackDerivedPullback r hS hS
    let e := dmDerivedPullbackIdentityIso (schemeStack S) hS
    ∀ (θ : P.obj L ≅ A.obj L) (d : R.obj L ⟶ L),
    (dmEtaleDerivedTriangleComparison a w r ha hT hS hS).hom.app L ≫ d =
      F.map θ.inv ≫ (dmEtaleDerivedTriangleComparison p w id₀ hp hT hS hS).hom.app L ≫ e.hom.app L →
    let lin := P.mapIso φ ≪≫ θ ≪≫ A.mapIso φ.symm
    ∀ α : A.obj (complexDual K) ⟶ P.obj (complexDual K),
    α ≫ dualPullback hS hT p K = dualPullback hS hT a K ≫ complexDualMap lin.hom →
    ∃ _ : IsIso d,
      letI := bigJFixed_dualPullback_isIso hS hS id₀ hK
      let v := I.map φ.hom ≫ e.hom.app L ≫ inv d ≫ R.map φ.inv
      let b := dualPullback hS hS r K ≫ complexDualMap v ≫ inv (dualPullback hS hS id₀ K)
      bigJFixed_target_point hS hT p a group point (complexDual K) α r b := by
  intro id₀ P A F I R e θ d hd lin α hα
  obtain ⟨hi,hv⟩ := bigJFixed_target_conjugate P A F I R
    (dmEtaleDerivedTriangleComparison p w id₀ hp hT hS hS)
    (dmEtaleDerivedTriangleComparison a w r ha hT hS hS) e φ θ d hd
  refine ⟨hi,?_⟩
  intro v b
  have := bigJFixed_dualPullback_isIso hS hS id₀ hK
  refine (bigJFixed_target_point_iff ..).mpr ⟨w,hp,ha,hw,?_⟩
  apply bigJFixed_target_dual hS hT hS p a w hp ha K hK α lin.hom hα b
  dsimp only [b,lin]
  rw [Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id,hv]

end HodgeAtoms.Stack
