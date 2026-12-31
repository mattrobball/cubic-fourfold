module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coefficient_face
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_composite
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
public section
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Restricting the ambient dual action to the two lifts of the arm
gives the dual of the actual target action on its curve. -/
theorem bigJFixed_arm_actual_coefficient {S : Scheme.{0}} {X Y Z T : StackInGroupoids.{0}}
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
    (K : D[schemeStack S])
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
    let φ := (dmEtaleDerivedTriangleComparison p (i.vcomp H) (θ.vcomp F) δ hT hS hZ).inv.app K ≫
      (dmStackDerivedPullback (i.vcomp H) hT hZ).map lin.hom ≫
      (dmEtaleDerivedTriangleComparison a (i.vcomp H) (θ'.vcomp F) δ' hT hS hZ).hom.app K
    χ ≫ dualPullback hS hZ (θ.vcomp F) K =
      dualPullback hS hZ (θ'.vcomp F) K ≫ complexDualMap φ := by
  intro A B m η ξ P Q L c b d α ha χ φ
  have hx := bigJFixed_dual_composite hX hY hZ hS l k i θ θ' e e' F K α d ha
  suffices eq : φ = c.hom.app K ≫ η.inv.app B ≫ L.map d ≫ ξ.hom.app B ≫ b.inv.app K by
    rw [eq]
    exact hx
  apply (cancel_epi ((dmEtaleDerivedTriangleComparison p (i.vcomp H) (θ.vcomp F) δ hT hS hZ).hom.app K)).mp
  unfold φ
  rw [Iso.hom_inv_id_app_assoc,
    bigJFixed_coefficient_face hS hZ hX hY hT F H p l v i θ e δ K,
    bigJFixed_coefficient_face hS hZ hX hY hT F H a k v' i θ' e' δ' K]
  let R := dmDerivedPullbackSquareOfTwoCell F l p H v hS hX hT hY
  have hn := (dmDerivedPullbackCompIso H i hT hY hZ).hom.naturality lin.hom
  simp only [Functor.comp_map] at hn
  simp only [d, fixedObstructionDescentIso_def, c, b, η, ξ, B, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]
  rw [← L.map_comp_assoc (R.inv.app K), Iso.inv_hom_id_app, L.map_id, Category.id_comp,
    ← Category.assoc, hn, Category.assoc]

end HodgeAtoms.Stack
