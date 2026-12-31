module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.triangle_comparison_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_comp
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

/-- A duality intertwining the action with a reverse action on sections
retains this property at a point identified by two comparison cells. -/
theorem bigJFixed_arm_theta_point {M T W : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hT : IsDeligneMumford T) (hW : IsDeligneMumford W)
    (p a : StackInGroupoids.Hom T M) (j : StackInGroupoids.Hom W T)
    (τ : StackInGroupoids.Hom W M)
    (ep : Cell(W,M;j.vcomp p,τ)) (ea : Cell(W,M;j.vcomp a,τ))
    {E N : D[M]} (Θ : E ⟶ complexDual N) :
    let P := dmStackDerivedPullback p hM hT
    let A := dmStackDerivedPullback a hM hT
    let J := dmStackDerivedPullback j hT hW
    let H := dmStackDerivedPullback τ hM hW
    let l := dmEtaleDerivedTriangleComparison p j τ ep hT hM hW
    let r := dmEtaleDerivedTriangleComparison a j τ ea hT hM hW
    ∀ (δ : P.obj E ⟶ A.obj E) (s : A.obj N ⟶ P.obj N),
      δ ≫ A.map Θ ≫ dualPullback hM hT a N =
        P.map Θ ≫ dualPullback hM hT p N ≫ complexDualMap s →
      (l.inv.app E ≫ J.map δ ≫ r.hom.app E) ≫ H.map Θ ≫ dualPullback hM hW τ N =
        H.map Θ ≫ dualPullback hM hW τ N ≫
          complexDualMap (r.inv.app N ≫ J.map s ≫ l.hom.app N) := by
  intro P A J H l r δ s h
  have e := congrArg (fun f => J.map f ≫ dualPullback hT hW j (A.obj N)) h
  have hp := bigJFixed_dual_comp hT hW hM j p ep N
  have ha := bigJFixed_dual_comp hT hW hM j a ea N
  have hn := dualPullback_naturality hT hW j s
  have np : J.map (P.map Θ) ≫ l.hom.app _ = l.hom.app _ ≫ H.map Θ := l.hom.naturality Θ
  have na : J.map (A.map Θ) ≫ r.hom.app _ = r.hom.app _ ≫ H.map Θ := r.hom.naturality Θ
  dsimp only [l,r,P,A,J,H] at e hp ha hn np na ⊢
  simp only [Functor.map_comp, Category.assoc] at e
  rw [ha, hn, reassoc_of% hp] at e
  rw [reassoc_of% na, reassoc_of% np] at e
  have t := congrArg (fun f => l.inv.app E ≫ f ≫ complexDualMap (r.inv.app N)) e
  dsimp only [l,r,J,H] at t ⊢
  simp only [Category.assoc, ← complexDualMap_comp, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc,
    complexDualMap_id, Category.comp_id] at t ⊢
  exact t
end HodgeAtoms.Stack
