module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_face
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_pullback_iso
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

variable {S : Scheme.{0}}
local notation "X" => (schemeStack S)

/-- A coefficient dual to the evaluated cotangent action is induced by
the target tangent action. The comparison with duals is invertible for a bundle. -/
theorem bigJFixed_target_dual {T U : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hT : IsDeligneMumford T) (hU : IsDeligneMumford U)
    (p a : StackInGroupoids.Hom T X) (i : StackInGroupoids.Hom U T)
    {F G : StackInGroupoids.Hom U X} (u : Cell(U,X;i.vcomp p,F)) (v : Cell(U,X;i.vcomp a,G))
    (K : D[X]) (hK : IsBundleComplex K)
    (α : (dmStackDerivedPullback a hX hT).obj (complexDual K) ⟶ (dmStackDerivedPullback p hX hT).obj (complexDual K))
    (d : (dmStackDerivedPullback p hX hT).obj K ⟶ (dmStackDerivedPullback a hX hT).obj K)
    (ha : α ≫ dualPullback hX hT p K = dualPullback hX hT a K ≫ complexDualMap d)
    (χ : (dmStackDerivedPullback G hX hU).obj (complexDual K) ⟶ (dmStackDerivedPullback F hX hU).obj (complexDual K))
    (hc : χ ≫ dualPullback hX hU F K = dualPullback hX hU G K ≫
      complexDualMap ((dmEtaleDerivedTriangleComparison p i F u hT hX hU).inv.app K ≫
        (dmStackDerivedPullback i hT hU).map d ≫
        (dmEtaleDerivedTriangleComparison a i G v hT hX hU).hom.app K)) :
    bigJFixed_target_coefficient hX hT hU p a i u v (complexDual K) α χ := by
  have ht := bigJFixed_dual_transport hX hT hU p a i F G u v
    (B := K) (𝟙 (complexDual K)) α d (by
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
      exact ha)
  have := bigJFixed_dualPullback_isIso hU hX F hK
  apply (bigJFixed_target_coefficient_iff ..).mpr
  apply (cancel_mono (dualPullback hX hU F K)).mp
  rw [hc]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at ht
  exact ht.symm

end HodgeAtoms.Stack
