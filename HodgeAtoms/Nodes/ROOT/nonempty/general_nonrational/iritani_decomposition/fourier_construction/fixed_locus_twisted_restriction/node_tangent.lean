module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_action.api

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

/-- In a common bundle model, the tangent action on a fixed node is dual
to its evaluated cotangent action. -/
theorem bigJFixed_node_tangent {S : Scheme.{0}} {T U J : StackInGroupoids.{0}}
    (hS : IsDeligneMumford (schemeStack S)) (hT : IsDeligneMumford T) (hU : IsDeligneMumford U)
    (p a : StackInGroupoids.Hom T (schemeStack S))
    (group : StackInGroupoids.Hom T J) (point : StackInGroupoids.Hom U J)
    (i : StackInGroupoids.Hom U T) (hi : Cell(U,J;i.vcomp group,point))
    (g : StackInGroupoids.Hom U (schemeStack S))
    (u : Cell(U,schemeStack S;i.vcomp p,g)) (v : Cell(U,schemeStack S;i.vcomp a,g))
    {K L : D[schemeStack S]} (hK : IsBundleComplex K) (φ : K ≅ L) :
    let P := dmStackDerivedPullback p hS hT
    let A := dmStackDerivedPullback a hS hT
    let R := dmStackDerivedPullback i hT hU
    let F := dmStackDerivedPullback g hS hU
    let e := dmEtaleDerivedTriangleComparison p i g u hT hS hU
    let f := dmEtaleDerivedTriangleComparison a i g v hT hS hU
    ∀ (θ : P.obj L ≅ A.obj L) (α : A.obj (complexDual K) ⟶ P.obj (complexDual K)),
    let d := (P.mapIso φ ≪≫ θ ≪≫ A.mapIso φ.symm).hom
    α ≫ dualPullback hS hT p K = dualPullback hS hT a K ≫ complexDualMap d →
    let δ := e.inv.app L ≫ R.map θ.hom ≫ f.hom.app L
    let b := dualPullback hS hU g K ≫ complexDualMap (F.map φ.inv)
    ∃ χ : F.obj (complexDual K) ⟶ F.obj (complexDual K),
      bigJFixed_node_action hU hS hT p a group point (complexDual K) α g χ ∧
      χ ≫ b = b ≫ complexDualMap δ := by
  intro P A R F e f θ α d hα δ b
  let c := e.inv.app K ≫ R.map d ≫ f.hom.app K
  have hc : F.map φ.inv ≫ c = δ ≫ F.map φ.inv := by
    have he := e.inv.naturality φ.inv
    have hf := f.hom.naturality φ.inv
    simp only [Functor.comp_map] at he hf
    dsimp only [c,d,δ,Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,Iso.symm_hom]
    erw [← Category.assoc,he,Category.assoc,← R.map_comp_assoc,
      ← P.map_comp_assoc,Iso.inv_hom_id,P.map_id,Category.id_comp,R.map_comp,Category.assoc,hf]
    simp only [Category.assoc]
    rfl
  have := bigJFixed_dualPullback_isIso hU hS g hK
  let χ := (dualPullback hS hU g K ≫ complexDualMap c) ≫ inv (dualPullback hS hU g K)
  have hχ : χ ≫ dualPullback hS hU g K = dualPullback hS hU g K ≫ complexDualMap c := by
    unfold χ
    rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  refine ⟨χ,(bigJFixed_node_action_iff ..).mpr
    ⟨i,u,v,⟨hi⟩,bigJFixed_target_dual hS hT hU p a i u v K hK α d hα χ hχ⟩,?_⟩
  unfold b
  rw [← Category.assoc,hχ,Category.assoc,Category.assoc,← complexDualMap_comp,
    ← complexDualMap_comp,hc]

end HodgeAtoms.Stack
