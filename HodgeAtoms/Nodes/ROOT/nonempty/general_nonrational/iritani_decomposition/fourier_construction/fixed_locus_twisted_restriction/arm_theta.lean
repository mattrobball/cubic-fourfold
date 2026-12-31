module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.triangle_comparison_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_theta_point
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

/-- The relative operator acts by the dual of the section operator on
the pulled curve, using the same comparison as for marked evaluation. -/
theorem bigJFixed_arm_theta {M T W : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hT : IsDeligneMumford T) (hW : IsDeligneMumford W)
    (p a : StackInGroupoids.Hom T M) (j : StackInGroupoids.Hom W T)
    (τ : StackInGroupoids.Hom W M)
    (ep : Cell(W,M;j.vcomp p,τ)) (ea : Cell(W,M;j.vcomp a,τ))
    {E N : D[M]} (Θ : E ≅ complexDual N) :
    let P := dmStackDerivedPullback p hM hT
    let A := dmStackDerivedPullback a hM hT
    let J := dmStackDerivedPullback j hT hW
    let H := dmStackDerivedPullback τ hM hW
    let l := dmEtaleDerivedTriangleComparison p j τ ep hT hM hW
    let r := dmEtaleDerivedTriangleComparison a j τ ea hT hM hW
    ∀ (δ : P.obj E ⟶ A.obj E) (s : A.obj N ⟶ P.obj N),
      δ ≫ A.map Θ.hom ≫ dualPullback hM hT a N =
        P.map Θ.hom ≫ dualPullback hM hT p N ≫ complexDualMap s →
      ∀ {Z : D[W]} (i : H.obj (complexDual N) ≅ complexDual Z)
        (v : Z ⟶ H.obj N)
        (_hi : i.hom = dualPullback hM hW τ N ≫ complexDualMap v)
        (b : Z ⟶ Z),
        v ≫ (r.inv.app N ≫ J.map s ≫ l.hom.app N) = b ≫ v →
        (l.inv.app E ≫ J.map δ ≫ r.hom.app E) ≫ (H.mapIso Θ ≪≫ i).hom =
          (H.mapIso Θ ≪≫ i).hom ≫ complexDualMap b := by
  intro P A J H l r δ s h Z i v hi b hv
  have t := bigJFixed_arm_theta_point hM hT hW p a j τ ep ea Θ.hom δ s h
  dsimp only [l,r,J,H] at hv hi ⊢
  rw [Iso.trans_hom, Functor.mapIso_hom, hi, ← Category.assoc _ (dualPullback ..),
    ← Category.assoc, t]
  simp only [Category.assoc, ← complexDualMap_comp, hv]
end HodgeAtoms.Stack
