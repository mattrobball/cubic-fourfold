module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_actual_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_dual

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

/-- The coefficient in the base change formula for the actual universal
curve is induced by the dual of the common target linearization. -/
theorem bigJFixed_curve_coefficient {S : Scheme.{0}} {X Y Z T : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (hT : IsDeligneMumford T) (hS : IsDeligneMumford (schemeStack S))
    (l k : StackInGroupoids.Hom Y X) (i : StackInGroupoids.Hom Z Y)
    (θ θ' : StackInGroupoids.Hom Z X) (e : Cell(Z,X;i.vcomp l,θ))
    (e' : Cell(Z,X;i.vcomp k,θ')) (F : StackInGroupoids.Hom X (schemeStack S))
    (H : StackInGroupoids.Hom Y T) (p a : StackInGroupoids.Hom T (schemeStack S))
    (v : Cell(Y,schemeStack S;l.vcomp F,H.vcomp p))
    (v' : Cell(Y,schemeStack S;k.vcomp F,H.vcomp a))
    (δ : Cell(Z,schemeStack S;(i.vcomp H).vcomp p,θ.vcomp F))
    (δ' : Cell(Z,schemeStack S;(i.vcomp H).vcomp a,θ'.vcomp F))
    (K : D[schemeStack S]) (hK : IsBundleComplex K)
    (lin : (dmStackDerivedPullback p hS hT).obj K ≅ (dmStackDerivedPullback a hS hT).obj K) :
    let A := (dmStackDerivedPullback F hS hX).obj (complexDual K)
    let B := (dmStackDerivedPullback F hS hX).obj K
    let m := dualPullback hS hX F K
    let η := dmEtaleDerivedTriangleComparison l i θ e hY hX hZ
    let ξ := dmEtaleDerivedTriangleComparison k i θ' e' hY hX hZ
    let P := dmStackDerivedPullback l hX hY
    let Q := dmStackDerivedPullback k hX hY
    let L := dmStackDerivedPullback i hY hZ
    let c := dmDerivedPullbackCompIso F θ hS hX hZ
    let b := dmDerivedPullbackCompIso F θ' hS hX hZ
    let d := (fixedObstructionDescentIso F H p a l k v v' hS hX hT hY K lin).hom
    ∀ (α : Q.obj A ⟶ P.obj A),
    α ≫ P.map m ≫ dualPullback hX hY l B =
      Q.map m ≫ dualPullback hX hY k B ≫ complexDualMap d →
    let χ := b.hom.app (complexDual K) ≫ ξ.inv.app A ≫ L.map α ≫ η.hom.app A ≫
      c.inv.app (complexDual K)
    ∀ (β : (dmStackDerivedPullback a hS hT).obj (complexDual K) ⟶
        (dmStackDerivedPullback p hS hT).obj (complexDual K)),
    β ≫ dualPullback hS hT p K = dualPullback hS hT a K ≫ complexDualMap lin.hom →
    bigJFixed_target_coefficient hS hT hZ p a (i.vcomp H) δ δ' (complexDual K) β χ := by
  intro A B m η ξ P Q L c b d α ha χ β hb
  exact bigJFixed_target_dual hS hT hZ p a (i.vcomp H) δ δ' K hK β lin.hom hb χ
    (bigJFixed_arm_actual_coefficient hX hY hZ hT hS l k i θ θ' e e' F H p a v v' δ δ'
      K lin α ha)

end HodgeAtoms.Stack
