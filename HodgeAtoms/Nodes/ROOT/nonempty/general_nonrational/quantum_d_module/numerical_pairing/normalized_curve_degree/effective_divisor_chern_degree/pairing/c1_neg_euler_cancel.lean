module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import TauCeti.Topology.VectorBundle.EulerClass
import TauCeti.CategoryTheory.Linear.Int

public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear

local notation "Zm" => (ModuleCat.of ℤ ℤ)

/-- Cancel the signed cochain comparison of an integral Euler value, including the
degree change and the change from the preadditive to the module linear structure. -/
theorem cochainModelComparison_neg_cast_inv_euler
    {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {k l : ℕ} (q : k = l)
    (u : (TauCeti.thomPair F E).singularCohomology Zm ℤ Zm k) :
    (cochainModelComparison ℤ (TopCat.of B) l).hom
      (-cast (by rw [q]) ((cochainModelComparison ℤ (TopCat.of B) k).inv
        ((@TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _ Zm ℤ Int.instCommRing.toRing
          Linear.preadditiveIntLinear Zm B _ F _ _ E _ _ _ _ _ _ k).hom u))) =
      -(q ▸ TauCeti.eulerClass Zm ℤ Zm F E k u : (TopCat.of B).singularCohomology Zm ℤ Zm l) := by
  subst l
  let X := TopCat.of B
  let H (L : Linear ℤ (ModuleCat.{0} ℤ)) :=
    @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (TauCeti.thomPair F E) Zm ℤ
      Int.instCommRing.toRing L Zm k
  let A (L : Linear ℤ (ModuleCat.{0} ℤ)) :=
    @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ Zm ℤ Int.instCommRing.toRing L Zm X k
  let eu (L : Linear ℤ (ModuleCat.{0} ℤ)) : H L ⟶ A L :=
    @TauCeti.eulerClass (ModuleCat.{0} ℤ) _ _ _ Zm ℤ Int.instCommRing.toRing L Zm B _ F _ _ E
      _ _ _ _ _ _ k
  let cmp : A ModuleCat.instLinear → Cohomology ℤ X k :=
    fun y => (cochainModelComparison ℤ X k).inv y
  have key (L : Linear ℤ (ModuleCat.{0} ℤ)) (x : H L)
      (c : A L → Cohomology ℤ X k) (hx : HEq x u) (hc : HEq c cmp) :
      c ((eu L).hom x) = cmp ((eu ModuleCat.instLinear).hom u) := by
    obtain rfl : L = ModuleCat.instLinear := Subsingleton.elim _ _
    obtain rfl := eq_of_heq hx
    obtain rfl := eq_of_heq hc
    rfl
  have he := key Linear.preadditiveIntLinear u cmp HEq.rfl HEq.rfl
  rw [map_neg]
  exact congrArg Neg.neg ((congrArg (cochainModelComparison ℤ X k).hom.hom he).trans
      (Iso.inv_hom_id_apply (cochainModelComparison ℤ X k) ((eu ModuleCat.instLinear).hom u)))

end HodgeAtoms
