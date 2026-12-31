module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.two_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_bidual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_presentation_of_derived_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_dual_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
public section
namespace HodgeAtoms.Stack
open scoped CategoryTheory.MonoidalCategory
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))
local notation "Ret[" M "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M)

/-- Dualizing a two-term index retains the given representatives for the
duals of its terms, in reverse order. -/
theorem bigJFixed_index_two (M : StackInGroupoids.{0})
    {A B : DifferentialStackModules M} (δ : A ⟶ B)
    (hA : FLF[A]) (hB : FLF[B])
    (EA EB : StackFiniteLocallyFreeModule M)
    (ha : EtaleOf EA ≅ A) (hb : EtaleOf EB ≅ B)
    (K : DerivedCategory (DifferentialStackModules M)) (eKD : K ≅ DerivedCategory.Q.obj
      (HomologicalComplex.double δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide))) :
    ∃ G : CochainComplex (DifferentialStackModules M) ℤ,
      Two[G,EB,EA] ∧ Nonempty (DerivedCategory.Q.obj G ≅ complexDual K) := by
  have term (T : DifferentialStackModules M) (ht : FLF[T]) :
      Nonempty (T ≅ T.dual.dual) := by
    have := etaleSite_hasPullbacks M.toSchPseudofunctor
    have : ∀ (W : AlgebraicSpaceEtaleObject M.toSchPseudofunctor) (V : Over W),
        HasSheafify (((etaleTopology M.toSchPseudofunctor).over W).over V)
          AddCommGrpCat.{1} :=
      fun W V => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
    have : IsIso (TauCeti.dualTensorIhom T) :=
      isIso_dualTensorIhom_of_isFiniteLocallyFree (R := Ret[M]) _ ht
    let : ExactPairing T.dual T := TauCeti.exactPairingOfIsIsoDualTensorIhom
    have : IsIso (TauCeti.doubleDualMap T) := TauCeti.isIso_doubleDualMap_of_exactPairing T.dual
    exact ⟨asIso (TauCeti.doubleDualMap T)⟩
  have hbounds := sheafCochainDual_double_bounds M δ hA hB
  obtain ⟨eG⟩ := derivedDualIso_twoTermComplex M δ hA hB K eKD
  let D := HomologicalComplex.double δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)
  let eX : ∀ i : ℤ, ((sheafCochainDual (Ret[M])).obj (Opposite.op D)).X i ≅
      (ihom (D.X (-i))).obj (𝟙_ (DifferentialStackModules M)) :=
    fun i => CochainComplex.scaleDifferentialXIso _ (fun k => (k + 1).negOnePow) i
  let e0 : D.X (-0) ≅ A :=
    D.XIsoOfEq neg_zero ≪≫ HomologicalComplex.doubleXIso₀ _ _
  let e1 : D.X (-(-1)) ≅ B :=
    D.XIsoOfEq (neg_neg 1) ≪≫ HomologicalComplex.doubleXIso₁ _ _ (by decide)
  refine ⟨_, ⟨(CochainComplex.isStrictlyGE_iff _ _).mpr (fun i hi => hbounds.1 i (Or.inl hi)),
    (CochainComplex.isStrictlyLE_iff _ _).mpr (fun i hi => hbounds.1 i (Or.inr hi)),
    hbounds.2 (-1) le_rfl (by omega), hbounds.2 0 (by omega) le_rfl, ?_, ?_⟩, ?_⟩
  · exact ⟨hb ≪≫ (term B hB).some ≪≫ SheafOfModules.dualIso.{1} (R := Ret[M])
      (eX (-1) ≪≫ (MonoidalClosed.internalHom.mapIso e1.symm.op).app _).symm⟩
  · exact ⟨ha ≪≫ (term A hA).some ≪≫ SheafOfModules.dualIso.{1} (R := Ret[M])
      (eX 0 ≪≫ (MonoidalClosed.internalHom.mapIso e0.symm.op).app _).symm⟩
  · let adj := letI := (derivedSheafMonoidalClosed Ret[M]).some; ihom.adjunction K
    letI := derivedSheafMonoidalClosedData Ret[M]
    exact ⟨eG.symm ≪≫ (Adjunction.rightAdjointUniq adj (ihom.adjunction K)).app _⟩

end HodgeAtoms.Stack
