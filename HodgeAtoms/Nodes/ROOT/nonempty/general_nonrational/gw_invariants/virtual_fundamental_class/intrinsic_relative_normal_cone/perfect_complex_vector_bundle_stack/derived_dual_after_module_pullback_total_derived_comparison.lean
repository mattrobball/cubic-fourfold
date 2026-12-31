module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- On bounded finite locally free source complexes, the natural isomorphism between the
dual of total derived pullback and the dual of degreewise pullback is induced by the
canonical comparison `ringedToposPullbackCochainComparison`: its inverse is that comparison
whiskered into the domain and dualised. -/
@[blueprint "derived_dual_after_module_pullback_total_derived_comparison"]
theorem finiteLocallyFree_totalPullbackDerivedDualComparison
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T))]
    (v : Sheaf.RingedToposMorphism R T) (a b : ℤ) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let B := SheafOfModules.{u} (ringCatSheaf T)
    let P : ObjectProperty (CochainComplex A ℤ) := fun L =>
      (∀ i, i < a ∨ b < i → IsZero (L.X i)) ∧
        ∀ i, a ≤ i → i ≤ b → SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (L.X i)
    letI := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R T v).choose
    letI := derived_monoidal_structure T
    letI := (derivedSheafMonoidalClosed T).some
    let L := Sheaf.ringedToposTotalLeftPullback R T v
    let c := Sheaf.ringedToposPullbackCochainComparison R T v
    let RHom : (DerivedCategory B)ᵒᵖ ⥤ DerivedCategory B :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    ∃ (e : (((P.ι ⋙ DerivedCategory.Q ⋙ L).op ⋙ RHom) ≅
        ((P.ι ⋙ (Sheaf.modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).op ⋙ RHom))),
      e.inv = Functor.whiskerRight (NatTrans.op (Functor.whiskerLeft P.ι c)) RHom := by
  intro A B P L c RHom
  have hcapp : ∀ X : P.FullSubcategory, IsIso ((Functor.whiskerLeft P.ι c).app X) :=
    fun X => HodgeAtoms.Stack.boundedFiniteLocallyFreeCochainComparisonIso
      R T v X.obj a b X.property.1 X.property.2
  have hc : IsIso (Functor.whiskerLeft P.ι c) :=
    NatIso.isIso_of_isIso_app _
  have ht : IsIso (Functor.whiskerRight (NatTrans.op (Functor.whiskerLeft P.ι c)) RHom) := by
    infer_instance
  exact ⟨(asIso (Functor.whiskerRight (NatTrans.op (Functor.whiskerLeft P.ι c)) RHom)).symm, rfl⟩

end HodgeAtoms
