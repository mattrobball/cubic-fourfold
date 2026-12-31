module
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- For an equivariant evaluation the complementary weight projector gives
a separating endomorphism on the arm. The splitting at the node may be
chosen geometrically, provided it splits the same coefficient projector. -/
theorem bigJFixed_arm_projector {S : Scheme.{0}} (r : ℕ)
    (F : FppfSliceStack S) (hF : IsDeligneMumford (OnBase F).X)
    {V Z D : DerivedCategory (DifferentialStackModules (OnBase F).X)}
    (z : V ⟶ Z) (N : Retract D Z) (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    let G := splitTorusOver S (ULift.{0} (Fin r))
    let act := trivialDmStackGroupAction G F
    let hG := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF
    ∀ (d : EquivariantActionGroupoidDescent S G.X hF act V hG (smallEtaleHasDerivedCategory _)
         hGG (smallEtaleHasDerivedCategory _))
      (e : EquivariantActionGroupoidDescent S G.X hF act Z hG (smallEtaleHasDerivedCategory _)
         hGG (smallEtaleHasDerivedCategory _))
      (W : SplitTorusWeightSummandsObjData r F hF V d),
      IsEquivariantDerivedHom hF act d e z →
      N.r ≫ N.i = derivedWeightProjector r F hF Z e χ →
      let R := W.split χ
      let w := R.i ≫ z ≫ N.r
      R.i ≫ z = w ≫ N.i ∧ z ≫ N.r = R.r ≫ w ∧
      ∃ b : V ⟶ V, b ≫ R.r = 0 ∧ Epi (b + R.r ≫ R.i) ∧ b ≫ z ≫ N.r = 0 := by
  intro G act hG hGG d e W hz hn R w
  have comm : z ≫ N.r ≫ N.i = R.r ≫ R.i ≫ z := by
    rw [hn, ← Category.assoc R.r, show R.r ≫ R.i = _ from W.split_r_i χ]
    exact (splitTorus_derivedWeightDecomposition r F hF).2.2.1 d e z hz χ
  have hr : z ≫ N.r = R.r ≫ w := by
    unfold w
    rw [← Category.assoc R.i, ← Category.assoc, ← comm, Category.assoc, Category.assoc,
      N.retract, Category.comp_id]
  refine ⟨?_, hr, 𝟙 V - R.r ≫ R.i, ?_, ?_, ?_⟩
  · unfold w
    simp only [Category.assoc, comm, R.retract_assoc]
  · rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, R.retract, Category.comp_id, sub_self]
  · rw [sub_add_cancel]
    infer_instance
  · rw [hr, Preadditive.sub_comp, Category.id_comp, Category.assoc, R.retract_assoc, sub_self]

end HodgeAtoms
