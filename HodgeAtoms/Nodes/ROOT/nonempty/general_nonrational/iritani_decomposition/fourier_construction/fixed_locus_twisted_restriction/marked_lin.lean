module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_transport
public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.restricted_naturality
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- The dual tangent coefficient respects a prescribed identification
of the target bundle with the marked cotangent presentation. -/
theorem bigJFixed_marked_lin {X Y Z T : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z) (hT : IsDeligneMumford T)
    (F : St X ⟶ St Z) (H : St Y ⟶ St T)
    (p a : St T ⟶ St Z) (l k : St Y ⟶ St X)
    (v : l ≫ F ≅ H ≫ p) (w : k ≫ F ≅ H ≫ a)
    {K K' : D[Z]} (hK : IsBundleComplex K) (φ : K ≅ K')
    (lin : (dmStackDerivedPullback p hZ hT).obj K' ≅ (dmStackDerivedPullback a hZ hT).obj K')
    {A : D[X]} (j : A ≅ (dmStackDerivedPullback F hZ hX).obj K')
    (δ : (dmStackDerivedPullback l hX hY).obj A ≅ (dmStackDerivedPullback k hX hY).obj A)
    (hj : (dmStackDerivedPullback l hX hY).map j.inv ≫ δ.hom =
      (fixedObstructionDescentIso F H p a l k v w hZ hX hT hY K' lin).hom ≫
        (dmStackDerivedPullback k hX hY).map j.inv) :
    let L := dmStackDerivedPullback F hZ hX
    let P := dmStackDerivedPullback l hX hY
    let Q := dmStackDerivedPullback k hX hY
    let V := L.obj (complexDual K)
    let m := dualPullback hZ hX F K
    let lin₀ := (dmStackDerivedPullback p hZ hT).mapIso φ ≪≫ lin ≪≫
      (dmStackDerivedPullback a hZ hT).mapIso φ.symm
    let d := fixedObstructionDescentIso F H p a l k v w hZ hX hT hY K lin₀
    let b := (j ≪≫ L.mapIso φ.symm).hom ≫ pullbackToDual hX hZ F K
    ∃ χ : Q.obj V ≅ P.obj V,
      χ.hom ≫ P.map m ≫ dualPullback hX hY l (L.obj K) =
        Q.map m ≫ dualPullback hX hY k (L.obj K) ≫ complexDualMap d.hom ∧
      δ.hom ≫ Q.map b ≫ dualPullback hX hY k V ≫ complexDualMap χ.inv =
        P.map b ≫ dualPullback hX hY l V := by
  intro L P Q V m lin₀ d b
  let i := j ≪≫ L.mapIso φ.symm
  have he := fixedObstructionDescentIso_natural F H p a l k v w hZ hX hT hY φ.hom lin₀ lin (by
    simp only [lin₀, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      ← Functor.map_comp, φ.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id])
  have hd : P.map i.inv ≫ δ.hom ≫ Q.map i.hom = d.hom := by
    have hi : P.map i.inv ≫ δ.hom = d.hom ≫ Q.map i.inv := by
      change P.map (L.map φ.hom ≫ j.inv) ≫ δ.hom = d.hom ≫ Q.map (L.map φ.hom ≫ j.inv)
      erw [Functor.map_comp, Category.assoc, hj, ← Category.assoc, he, Category.assoc, Q.map_comp]
    rw [← Category.assoc, hi, Category.assoc, ← Q.map_comp, i.inv_hom_id, Q.map_id, Category.comp_id]
  obtain ⟨χ,ha,hb⟩ := bigJFixed_arm_coefficient hX hY hZ l k F K i δ hK
  refine ⟨χ,?_,hb⟩
  rw [← hd]
  exact ha
end HodgeAtoms.Stack
