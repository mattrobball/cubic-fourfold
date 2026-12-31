module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_two
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pulled_sum_two
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pullback_id
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
local notation "PB" => stackFiniteLocallyFree_pullback

/-- Pull the padded index through the actual identification of the central
slice, retaining the two specified bundles on every weight. -/
theorem bigJFixed_centre_padded {S : Scheme.{0}} {M C : StackOver S}
    (hM : IsDeligneMumford M.X) (p : StackOver.Hom M C)
    (e : M = C) (hp : p = eqToHom (congrArg StackOver.toOver e))
    {W I : Type} (κ : W → I) (hk : Function.Injective κ)
    (E G : W → StackFiniteLocallyFreeModule C.X)
    (A : W → DerivedCategory (DifferentialStackModules M.X))
    (h : ∀ a, ∃ K : CochainComplex (DifferentialStackModules M.X) ℤ,
      Two[K,PB p.left (G a),PB p.left (E a)] ∧ Nonempty (DerivedCategory.Q.obj K ≅ A a))
    {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D) (inc : StackInGroupoids.Hom D C.X) :
    let γ := inc.vcomp (eqToHom (congrArg StackOver.toOver e.symm)).left
    let F := dmStackDerivedPullback γ hM hD
    let B₁ := Function.extend κ G (fun _ => stackFiniteLocallyFree_zero _)
    let B₀ := Function.extend κ E (fun _ => stackFiniteLocallyFree_zero _)
    let Y := Function.extend κ A (fun _ => 0)
    ∀ i, ∃ K : CochainComplex (DifferentialStackModules D) ℤ,
      Two[K,PB inc (B₁ i),PB inc (B₀ i)] ∧
      Nonempty (DerivedCategory.Q.obj K ≅ F.obj (Y i)) := by
  classical
  subst C
  subst p
  intro γ F B₁ B₀ Y i
  have term (B : StackFiniteLocallyFreeModule M.X) :
      Nonempty (EtaleOf (PB inc B) ≅ EtaleOf (PB γ B)) := by
    let u : StackInGroupoids.Hom M.X M.X := 𝟙 M.X.toSchPseudofunctor
    obtain ⟨a⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso inc u γ (Iso.refl _) B
    have h : PB u B = B := stackFiniteLocallyFree_pullback_id_eq B
    let b := eqToIso (congrArg (fun X => (PB inc X).carrier) h.symm)
    exact ⟨(SheafOfModules.restrictScalars (structureSheafComparison D).hom).mapIso
      (stackFiniteLocallyFree_toEtaleIso_of_carrierIso (b ≪≫ a))⟩
  have pull {B₁ B₀ : StackFiniteLocallyFreeModule M.X}
      {K : CochainComplex (DifferentialStackModules M.X) ℤ} (hK : Two[K,B₁,B₀]) :
      ∃ L : CochainComplex (DifferentialStackModules D) ℤ,
        Two[L,PB inc B₁,PB inc B₀] ∧ Nonempty (DerivedCategory.Q.obj L ≅ F.obj (DerivedCategory.Q.obj K)) := by
    obtain ⟨L,⟨l,r,f,g,⟨a⟩,⟨b⟩⟩,hL⟩ := bigJFixed_pull_two γ hM hD hK
    exact ⟨L,⟨l,r,f,g,⟨(term B₁).some ≪≫ a⟩,⟨(term B₀).some ≪≫ b⟩⟩,hL⟩
  unfold B₁ B₀ Y
  by_cases hi : i ∈ Set.range κ
  · obtain ⟨a,rfl⟩ := hi
    rw [hk.extend_apply, hk.extend_apply, hk.extend_apply]
    obtain ⟨K,hK,⟨v⟩⟩ := h a
    change Two[K,PB (𝟙 M.X.toSchPseudofunctor) (G a),PB (𝟙 M.X.toSchPseudofunctor) (E a)] at hK
    rw [stackFiniteLocallyFree_pullback_id_eq, stackFiniteLocallyFree_pullback_id_eq] at hK
    obtain ⟨L,hL,⟨w⟩⟩ := pull hK
    exact ⟨L,hL,⟨w ≪≫ F.mapIso v⟩⟩
  · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi]
    obtain ⟨K,hK,z⟩ := bigJFixed_two_zero M.X
    obtain ⟨L,hL,⟨w⟩⟩ := pull hK
    exact ⟨L,hL,⟨w ≪≫ F.mapIso (z.isoZero)⟩⟩

end HodgeAtoms.Stack
