module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coefficient_face
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_coefficient.api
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
/-- Pulling the target morphism through the two squares produces the prescribed coefficient on each curve. -/
theorem bigJFixed_middle_coefficient {S : Scheme.{0}} {X Y Z T : StackInGroupoids.{0}}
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
    (β : (dmStackDerivedPullback a hS hT).obj K ⟶ (dmStackDerivedPullback p hS hT).obj K) :
    let B := (dmStackDerivedPullback F hS hX).obj K
    let η := dmEtaleDerivedTriangleComparison l i θ e hY hX hZ
    let ξ := dmEtaleDerivedTriangleComparison k i θ' e' hY hX hZ
    let L := dmStackDerivedPullback i hY hZ
    let c := dmDerivedPullbackCompIso F θ hS hX hZ
    let b := dmDerivedPullbackCompIso F θ' hS hX hZ
    let d := (dmDerivedPullbackSquareOfTwoCell F k a H v' hS hX hT hY).hom.app K ≫
      (dmStackDerivedPullback H hT hY).map β ≫
      (dmDerivedPullbackSquareOfTwoCell F l p H v hS hX hT hY).inv.app K
    bigJFixed_target_coefficient hS hT hZ p a (i.vcomp H) δ δ' K β
      (b.hom.app K ≫ ξ.inv.app B ≫ L.map d ≫ η.hom.app B ≫ c.inv.app K) := by
  intro B η ξ L c b d
  apply (bigJFixed_target_coefficient_iff ..).mpr
  symm
  apply (cancel_epi ((dmEtaleDerivedTriangleComparison a (i.vcomp H) (θ'.vcomp F) δ' hT hS hZ).hom.app K)).mp
  rw [Iso.hom_inv_id_app_assoc,
    bigJFixed_coefficient_face hS hZ hX hY hT F H p l v i θ e δ K,
    bigJFixed_coefficient_face hS hZ hX hY hT F H a k v' i θ' e' δ' K]
  let R := dmDerivedPullbackSquareOfTwoCell F k a H v' hS hX hT hY
  have hn := (dmDerivedPullbackCompIso H i hT hY hZ).hom.naturality β
  simp only [Functor.comp_map] at hn
  simp only [d, c, b, η, ξ, B, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]
  rw [← L.map_comp_assoc (R.inv.app K), Iso.inv_hom_id_app, L.map_id, Category.id_comp,
    ← Category.assoc, hn, Category.assoc]

end HodgeAtoms.Stack
