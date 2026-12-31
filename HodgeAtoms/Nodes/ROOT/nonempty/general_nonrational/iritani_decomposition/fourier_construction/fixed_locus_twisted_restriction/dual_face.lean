module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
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

/-- Restricting a map into a dual along a triangle agrees with
restriction in two stages. -/
theorem bigJFixed_dual_face {X Y Z : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (l : StackInGroupoids.Hom Y X) (i : StackInGroupoids.Hom Z Y)
    (θ : StackInGroupoids.Hom Z X) (e : Cell(Z,X;i.vcomp l,θ))
    {A B : D[X]} (m : A ⟶ complexDual B) :
    let η := dmEtaleDerivedTriangleComparison l i θ e hY hX hZ
    let P := dmStackDerivedPullback l hX hY
    let L := dmStackDerivedPullback i hY hZ
    let H := dmStackDerivedPullback θ hX hZ
    η.hom.app A ≫ H.map m ≫ dualPullback hX hZ θ B ≫ complexDualMap (η.hom.app B) =
      L.map (P.map m ≫ dualPullback hX hY l B) ≫ dualPullback hY hZ i (P.obj B) := by
  intro η P L H
  rw [L.map_comp, Category.assoc, bigJFixed_dual_comp hY hZ hX i l e B,
    ← Category.assoc (η.hom.app A), ← η.hom.naturality, Category.assoc]
  rfl

/-- A morphism dual to a coefficient change remains dual after
restriction along a point and transport along the two triangle cells. -/
theorem bigJFixed_dual_transport {X Y Z : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (l k : StackInGroupoids.Hom Y X) (i : StackInGroupoids.Hom Z Y)
    (θ θ' : StackInGroupoids.Hom Z X) (e : Cell(Z,X;i.vcomp l,θ))
    (e' : Cell(Z,X;i.vcomp k,θ')) {A B : D[X]} (m : A ⟶ complexDual B) :
    let η := dmEtaleDerivedTriangleComparison l i θ e hY hX hZ
    let ξ := dmEtaleDerivedTriangleComparison k i θ' e' hY hX hZ
    let P := dmStackDerivedPullback l hX hY
    let Q := dmStackDerivedPullback k hX hY
    let L := dmStackDerivedPullback i hY hZ
    let H := dmStackDerivedPullback θ hX hZ
    let G := dmStackDerivedPullback θ' hX hZ
    ∀ (α : Q.obj A ⟶ P.obj A) (d : P.obj B ⟶ Q.obj B),
    α ≫ P.map m ≫ dualPullback hX hY l B =
      Q.map m ≫ dualPullback hX hY k B ≫ complexDualMap d →
    (ξ.inv.app A ≫ L.map α ≫ η.hom.app A) ≫ H.map m ≫ dualPullback hX hZ θ B =
      G.map m ≫ dualPullback hX hZ θ' B ≫
        complexDualMap (η.inv.app B ≫ L.map d ≫ ξ.hom.app B) := by
  intro η ξ P Q L H G α d ha
  have hm : Mono (complexDualMap (η.hom.app B)) := by
    constructor
    intro T x y h
    have hi := congrArg (fun f => f ≫ complexDualMap (η.inv.app B)) h
    simpa only [Category.assoc, ← complexDualMap_comp, Iso.inv_hom_id_app, complexDualMap_id,
      Category.comp_id] using hi
  apply (cancel_mono (complexDualMap (η.hom.app B))).mp
  apply (cancel_epi (ξ.hom.app A)).mp
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← complexDualMap_comp]
  rw [bigJFixed_dual_face hX hY hZ l i θ e m,
    ← L.map_comp_assoc, ha, complexDualMap_comp]
  simp only [L.map_comp, Category.assoc]
  rw [dualPullback_naturality]
  have hy := bigJFixed_dual_face hX hY hZ k i θ' e' m
  have hh := congrArg (fun f => f ≫ complexDualMap (L.map d)) hy.symm
  simpa only [Functor.map_comp, Category.assoc] using hh

end HodgeAtoms.Stack
