module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trace_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trace_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trace_change
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "D[" X "]" => DerivedCategory (Mod[X])
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

attribute [local instance] smallEtaleHasDerivedCategory

-- Do not unfold composition to the model of the localization.
attribute [local irreducible] instCategoryDerivedCategory

-- Allow the two presentations of a represented scheme to compare at
-- instance transparency inside the final diagram.
attribute [local instance_reducible] schemeStack AlgSpace.ofScheme

seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
set_option cleanup.letToHave false in
/-- The comparison for a specified realization of the source, including
the explicit base change, tensor and trace maps on the resolution. -/
theorem bigJFixed_marked_naturality
    {S S₂ : Scheme.{0}} (Y : Over S) (Y₂ : Over S₂)
    [hSmooth : Smooth Y.hom] [hSmooth₂ : Smooth Y₂.hom] (dim₁ dim₂ : ℤ)
    (moduli₁ : StackOver S) (moduli₂ : StackOver S₂)
    (sM : StackInGroupoids.Hom moduli₂.X (schemeStack (Spec (CommRingCat.of ℂ))))
    {B₁ B₂ C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (p₁ : StackInGroupoids.Hom moduli₁.X B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (π₁ : StackInGroupoids.Hom U₁ moduli₁.X) (ρ₁ : StackInGroupoids.Hom U₁ C₁)
    (e₁ : Cell(U₁, B₁; π₁ ≫ p₁, ρ₁ ≫ q₁))
    (p₂ : StackInGroupoids.Hom moduli₂.X B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (π₂ : StackInGroupoids.Hom U₂ moduli₂.X) (ρ₂ : StackInGroupoids.Hom U₂ C₂)
    (e₂ : Cell(U₂, B₂; π₂ ≫ p₂, ρ₂ ≫ q₂))
    {isTarget₁ : StackInGroupoids.Hom C₁ (schemeStack S) →
      StackInGroupoids.Hom U₁ (schemeStack Y.left) → Prop}
    {isTarget₂ : StackInGroupoids.Hom C₂ (schemeStack S₂) →
      StackInGroupoids.Hom U₂ (schemeStack Y₂.left) → Prop}
    (D₁ : StableMapRelativePOTData (U := U₁) Y.hom dim₁ moduli₁ p₁ q₁ π₁ ρ₁ e₁ isTarget₁)
    (D₂ : StableMapRelativePOTData (U := U₂) Y₂.hom dim₂ moduli₂ p₂ q₂ π₂ ρ₂ e₂ isTarget₂)
    (τ : StackInGroupoids.Hom moduli₂.X moduli₁.X)
    (θ : StackInGroupoids.Hom U₂ U₁)
    (i : StackInGroupoids.Hom B₂ B₁)
    (iC : StackInGroupoids.Hom C₂ C₁)
    (sq : TwoCartesianSquareAt (Y := St U₂) π₁ τ θ π₂)
    (c : Cell(moduli₂.X, B₁; τ ≫ p₁, p₂ ≫ i)) (eC : Cell(C₂, B₁; iC ≫ q₁, q₂ ≫ i))
    (eρ : Cell(U₂, C₁; θ ≫ ρ₁, ρ₂ ≫ iC))
    (hpt : ∀ T x,
      (p₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (hU₂compact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U₂))
    (hMcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology moduli₂.X))
    (hU₂diagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U₂)
    (hMdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal moduli₂.X)
    (hscheme₂ : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) moduli₂.X),
      ∃ (R : SpaceRep π₂ t) (C : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj C))
    (hfibres₂ : HasPrestableGeometricFibres π₂) :
    let hM₁ := D₁.hM
    let hM₂ := D₂.hM
    let hB₁ := D₁.hB
    let hB₂ := D₂.hB
    let hC₁ := D₁.hC
    let hC₂ := D₂.hC
    let hU₁ := D₁.hU
    let hU₂ := D₂.hU
    let hY₂ : IsDeligneMumford (schemeStack Y₂.left) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y₂.left)
    let hB₀₂ : IsDeligneMumford (schemeStack S₂) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S₂)
    let I₁ := D₁.pot.presentation
    let I₁' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₁) hU₁ hC₁ D₁.a'
    let I₂' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₂) hU₂ hC₂ D₂.a'
    let J := dmStackDerivedPullback θ hU₁ hU₂
    let l := (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ iC eρ I₁' I₂').val
    let Ω₂ := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap Y₂.hom) hB₀₂ hY₂).structureMap).1
    let A₂ := (DerivedCategory.singleFunctor (Mod[U₂]) 0).obj
      (dmModulePullbackObj hY₂ hU₂ D₂.F Ω₂)
    let d₂ := (smoothTargetRelativeDifferential Y₂.hom hY₂ hB₀₂ D₂.aS hU₂ hC₂ ρ₂ D₂.hρ D₂.a'
      D₂.h D₂.F D₂.eF).val
    let G := dmStackDerivedPullback τ hM₁ hM₂
    let R₂ := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π₂ hM₂ hU₂)
    let H₂ := (DerivedCategory.singleFunctor (Mod[U₂]) (-1)).obj
      (D₂.system.descent π₂ hU₂ hM₂ D₂.hc).data.line
    let c₁ := (RelativeDmCotangentDescent hM₁ hU₁ hB₁ hC₁ p₁ ρ₁ π₁ q₁ e₁ I₁ I₁').val
    let N₁ := (D₁.system.descent π₁ hU₁ hM₁ D₁.hc).data
    let N' := (D₁.system.descent π₂ hU₂ hM₂ D₂.hc).data
    let H₁ := (DerivedCategory.singleFunctor (Mod[U₁]) (-1)).obj N₁.line
    let H' := (DerivedCategory.singleFunctor (Mod[U₂]) (-1)).obj N'.line
    let ℓ := shiftedLinePullback (inducedEtaleRingedToposMorphism θ hU₁ hU₂) N₁.line N'.line
      (D₁.system.lineBaseChange sq hU₁ hM₁ hU₂ hM₂ D₁.hc D₂.hc).hom
    letI : J.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism θ hU₁ hU₂)
    ∀ (A₁ : D[U₁]) (d₁ : A₁ ⟶ I₁'.cotangentObject hU₁ hC₁),
    let E := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π₁ hM₁ hU₁)).obj (A₁ ⊗ H₁)
    let b := nodalCartesianDerivedComparison sq hU₁ hM₁ hU₂ hM₂ (A₁ ⊗ H₁)
    let t := Functor.OplaxMonoidal.δ J A₁ H₁ ≫ (J.obj A₁ ◁ ℓ)
    ∀ (φ₁ : E ⟶ I₁.cotangentObject hM₁ hB₁)
      (eE₁ : DerivedCategory.Q.obj D₁.pot.resolution ≅ E),
    eE₁.hom ≫ φ₁ = D₁.pot.morphism →
    UniversalCotangentMorphismBaseChange π₁ hU₁ hM₁ p₁ q₁ ρ₁ e₁ hB₁ hC₁ I₁ I₁' D₁.system D₁.hc A₁ d₁ c₁ φ₁ →
    ∀ (α : J.obj A₁ ⟶ A₂), α ≫ d₂ = J.map d₁ ≫ l →
    ∃ (b_trace : H' ≅ H₂)
      (e : G.obj (DerivedCategory.Q.obj D₁.pot.resolution) ≅ R₂.obj (J.obj A₁ ⊗ H₂))
      (f : DerivedCategory.Q.obj D₂.pot.resolution ≅ R₂.obj (A₂ ⊗ H₂)),
      e.hom = G.map eE₁.hom ≫ b ≫ R₂.map t ≫ R₂.map (J.obj A₁ ◁ b_trace.hom) ∧
      G.map D₁.pot.morphism ≫
        (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c D₁.pot.presentation D₂.pot.presentation).val =
          e.hom ≫ R₂.map (α ▷ H₂) ≫ f.inv ≫ D₂.pot.morphism := by
  intro hM₁ hM₂ hB₁ hB₂ hC₁ hC₂ hU₁ hU₂ hY₂ hB₀₂ I₁ I₁' I₂' J l Ω₂ A₂ d₂ G R₂ H₂
    c₁ N₁ N' H₁ H' ℓ A₁ d₁ E b t φ₁ eE₁ heE₁ hφ₁ α hα
  let I₂ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p₂) hM₂ hB₂ D₂.a
  let m := (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c I₁ I₂).val
  have htr₁ := D₁.valid.2.2.2.1
  have htr₂ := D₂.valid.2.2.2.1
  refine Exists.elim D₂.valid.2.2.2.2.2.2.2.2 fun hbc₂ h₂ => ?_
  refine h₂.elim fun hproj₂ h₂ => ?_
  refine h₂.elim fun hPres₂ h₂ => ?_
  refine h₂.elim fun eE₂ heE₂ => ?_
  refine Exists.elim ((universalCotangentMorphismBaseChange_iff ..).mp hφ₁
      τ θ π₂ sq hM₂ hU₂) fun hc' hA => ?_
  refine Exists.elim hA fun hbc' hA => ?_
  refine Exists.elim hA fun hproj' hA => ?_
  have hbIso := hA.1
  have htIso := hA.2.1
  have hBCeq := hA.2.2.1
  have hAdd : (CategoryTheory.Sheaf.moduleDirectImage
      (inducedEtaleRingedToposMorphism π₂ hM₂ hU₂)).Additive := inferInstance
  obtain ⟨b_trace, hb_trace, _⟩ := tracePairIso_of_two_traces_same π₂ sM hU₂ hM₂
    hU₂compact hMcompact hU₂diagonal hMdiagonal hscheme₂ hfibres₂ hc' D₂.hc
    htr₁ D₁.system htr₂ D₂.system hAdd
  let c₂ := (RelativeDmCotangentDescent hM₂ hU₂ hB₂ hC₂ p₂ ρ₂ π₂ q₂ e₂ I₂ I₂').val
  let K₁ := I₁.cotangentObject hM₁ hB₁
  let K₂ := I₂.cotangentObject hM₂ hB₂
  let L₁ := I₁'.cotangentObject hU₁ hC₁
  let L₂ := I₂'.cotangentObject hU₂ hC₂
  let ψ := (dmDerivedPullbackCompIso τ π₂ hM₁ hM₂ hU₂).symm ≪≫
    (dmEtaleDerivedTwoMorphism hM₁ hU₂ (cartesianSquareCell sq)).symm ≪≫
      dmDerivedPullbackCompIso π₁ θ hM₁ hU₁ hU₂
  let c' := ψ.hom.app K₁ ≫ J.map c₁
  have hcc : (dmStackDerivedPullback π₂ hM₂ hU₂).map m ≫ c₂ = c' ≫ l :=
    relativeDmCotangentDescent_cube_pullback hM₁ hM₂ hU₁ hU₂ hB₁ hB₂ hC₁ hC₂ p₁ p₂ q₁ q₂
      π₁ ρ₁ π₂ ρ₂ e₁ e₂ τ i iC θ c eC (cartesianSquareCell sq) eρ hpt I₁ I₂ I₁' I₂'
  let tr₁ : R₂.obj H' ⟶ 𝟙_ (D[moduli₂.X]) :=
    @NodalTraceData.trace U₂ moduli₂.X π₂ hU₂ hM₂ D₁.tr (D₁.system.descent π₂ hU₂ hM₂ hc').data ≫
      (etaleDerivedTensorUnitIso moduli₂.X).inv
  let tr₂ : R₂.obj H₂ ⟶ 𝟙_ (D[moduli₂.X]) :=
    @NodalTraceData.trace U₂ moduli₂.X π₂ hU₂ hM₂ D₂.tr (D₂.system.descent π₂ hU₂ hM₂ D₂.hc).data ≫
      (etaleDerivedTensorUnitIso moduli₂.X).inv
  have comparison := @bigJFixed_trace_change U₂ moduli₂.X π₂ hU₂ hM₂
    (J.obj A₁) H' H₂ (J.obj L₁) L₂ (G.obj K₁) K₂
    b_trace l m (J.map d₁) (α ≫ d₂) c' c₂ hbc' hbc₂ tr₁ tr₂
    hproj' hproj₂ hα hcc hb_trace
  have ha := @bigJFixed_trace_precomp U₂ moduli₂.X π₂ hU₂ hM₂ (J.obj A₁) A₂ H₂ L₂ K₂
    α d₂ c₂ hbc₂ tr₂ hproj₂
  have hpres := relativeDmCotangentDescent_eqToHom hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c
    D₁.pot.presentation I₁ D₂.pot.presentation I₂ rfl hPres₂ rfl
    (congrArg (fun P => P.cotangentObject hM₂ hB₂) hPres₂)
  rw [eqToIso_refl, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp] at hpres
  refine ⟨b_trace, ?_⟩
  refine bigJFixed_trace_realization G R₂ D₁.pot.morphism D₂.pot.morphism eE₁ eE₂
    (eqToIso (congrArg (fun P => P.cotangentObject hM₂ hB₂) hPres₂))
    φ₁ _ heE₁ heE₂ b t hbIso htIso _ hBCeq (R₂.map (α ▷ H₂)) m
    (J.obj A₁ ◁ b_trace.hom) (by infer_instance) ?_ _ hpres
  exact (congrArg (fun k => R₂.map (J.obj A₁ ◁ b_trace.hom) ≫ k) ha).trans comparison

end HodgeAtoms.Stack
