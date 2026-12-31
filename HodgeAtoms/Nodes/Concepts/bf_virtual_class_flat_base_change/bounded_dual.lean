module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free

public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack
universe u w

/-- The lower bound of a bounded vector bundle complex gives the opposite
upper bound on its internal derived dual. -/
theorem boundedSheafDualLE
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (hK : ∀ i, (i < a ∨ b < i) → IsZero (K.X i))
    (hf : ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (K.X i)) :
    letI := derived_monoidal_structure R
    letI := derivedSheafMonoidalClosedData R
    ((ihom (DerivedCategory.Q.obj K)).obj (𝟙_ _)).IsLE (-a) := by
  let := derived_monoidal_structure R
  let := derivedSheafMonoidalClosedData R
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let P := (sheafCochainDual R).obj (op K)
  have hp : P.IsStrictlyLE (-a) := by
    apply (CochainComplex.isStrictlyLE_iff _ _).mpr
    intro i hi
    let e : P.X i ≅ (ihom (K.X (-i))).obj (𝟙_ A) :=
      CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) i
    refine IsZero.of_iso ?_ e
    rw [IsZero.iff_id_eq_zero]
    apply MonoidalClosed.uncurry_injective
    exact ((tensorRight _).map_isZero (hK (-i) (Or.inl (by omega)))).eq_of_src _ _
  have : (DerivedCategory.Q.obj P).IsLE (-a) :=
    (DerivedCategory.isLE_Q_obj_iff _ _).mpr (by infer_instance)
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (derivedSheafDual_of_bounded_finite_locally_free R K a b hK hf).symm (-a)

end HodgeAtoms.Stack
