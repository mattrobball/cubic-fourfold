module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.smooth_factor
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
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
/-- Marked postcomposition, with the given realization and its coefficient
identification retained through all the pullback and trace comparisons. -/
theorem bigJFixed_marked_postcomposition
    {S : Scheme.{0}} (Y : Over S) (Y₂ : Over S)
    [hSmooth : Smooth Y.hom] [hSmooth₂ : Smooth Y₂.hom] (dim₁ dim₂ : ℤ)
    (moduli₁ : StackOver S) (moduli₂ : StackOver S)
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
    {isTarget₂ : StackInGroupoids.Hom C₂ (schemeStack S) →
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
    (hfibres₂ : HasPrestableGeometricFibres π₂)
    (iT : StackInGroupoids.Hom (schemeStack Y₂.left) (schemeStack Y.left))
    (bS : StackInGroupoids.Hom (schemeStack S) (schemeStack S))
    (cT : Cell(schemeStack Y₂.left,schemeStack S; iT ≫ schemeStackMap Y.hom, schemeStackMap Y₂.hom ≫ bS))
    (hh : Cell(C₂,schemeStack S; iC ≫ D₁.h, D₂.h ≫ bS))
    (cell : Cell(U₂,schemeStack Y.left; θ ≫ D₁.F, D₂.F ≫ iT)) :
    let hM₁ := D₁.hM
    let hM₂ := D₂.hM
    let hB₁ := D₁.hB
    let hB₂ := D₂.hB
    let hC₁ := D₁.hC
    let _hC₂ := D₂.hC
    let hU₁ := D₁.hU
    let hU₂ := D₂.hU
    let hY : IsDeligneMumford (schemeStack Y.left) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y.left)
    let hY₂ : IsDeligneMumford (schemeStack Y₂.left) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y₂.left)
    let hB₀₂ : IsDeligneMumford (schemeStack S) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let I₁ := D₁.pot.presentation
    let I₁' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₁) hU₁ hC₁ D₁.a'
    let J := dmStackDerivedPullback θ hU₁ hU₂
    let Ω₂ := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap Y₂.hom) hB₀₂ hY₂).structureMap).1
    let A₂ := (DerivedCategory.singleFunctor (Mod[U₂]) 0).obj
      ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism D₂.F hY₂ hU₂)).obj Ω₂)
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
    let AX := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap Y.hom) hY hB₀₂.isAlgebraicStack D₁.aS
    let AF := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap Y₂.hom) hY₂ hB₀₂.isAlgebraicStack D₂.aS
    let X := AX.cotangentObject hY hB₀₂.isAlgebraicStack
    let F := AF.cotangentObject hY₂ hB₀₂.isAlgebraicStack
    let δ := (RelativeDmCotangentDescent hY hY₂ hB₀₂.isAlgebraicStack hB₀₂.isAlgebraicStack
      (schemeStackMap Y.hom) (schemeStackMap Y₂.hom) iT bS cT AX AF).val
    let L := dmStackDerivedPullback D₂.F hY₂ hU₂
    let ψ := (dmDerivedPullbackCompIso iT D₂.F hY hY₂ hU₂).symm ≪≫
      (dmEtaleDerivedTwoMorphism hY hU₂ cell).symm ≪≫ dmDerivedPullbackCompIso D₁.F θ hY hU₁ hU₂
    letI : J.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism θ hU₁ hU₂)
    ∀ (A₁ : D[U₁]) (d₁ : A₁ ⟶ I₁'.cotangentObject hU₁ hC₁),
    let E := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π₁ hM₁ hU₁)).obj (A₁ ⊗ H₁)
    let b := nodalCartesianDerivedComparison sq hU₁ hM₁ hU₂ hM₂ (A₁ ⊗ H₁)
    let t := Functor.OplaxMonoidal.δ J A₁ H₁ ≫ (J.obj A₁ ◁ ℓ)
    ∀ (φ₁ : E ⟶ I₁.cotangentObject hM₁ hB₁)
      (eE₁ : DerivedCategory.Q.obj D₁.pot.resolution ≅ E),
    eE₁.hom ≫ φ₁ = D₁.pot.morphism →
    UniversalCotangentMorphismBaseChange π₁ hU₁ hM₁ p₁ q₁ ρ₁ e₁ hB₁ hC₁ I₁ I₁' D₁.system D₁.hc A₁ d₁ c₁ φ₁ →
    ∀ (j : A₁ ≅ (dmStackDerivedPullback D₁.F hY hU₁).obj X),
    j.hom ≫ (RelativeDmCotangentDescent hY hU₁ hB₀₂.isAlgebraicStack hC₁
      (schemeStackMap Y.hom) ρ₁ D₁.F D₁.h D₁.eF AX I₁').val = d₁ →
    ∃ (u : J.obj A₁ ≅ L.obj ((dmStackDerivedPullback iT hY hY₂).obj X))
      (v : A₂ ≅ L.obj F) (b_trace : H' ≅ H₂)
      (e : G.obj (DerivedCategory.Q.obj D₁.pot.resolution) ≅ R₂.obj (J.obj A₁ ⊗ H₂))
      (f : DerivedCategory.Q.obj D₂.pot.resolution ≅ R₂.obj (A₂ ⊗ H₂)),
      u.hom = J.map j.hom ≫ ψ.inv.app X ∧
      e.hom = G.map eE₁.hom ≫ b ≫ R₂.map t ≫ R₂.map (J.obj A₁ ◁ b_trace.hom) ∧
      G.map D₁.pot.morphism ≫
        (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c D₁.pot.presentation D₂.pot.presentation).val =
          e.hom ≫ R₂.map ((u.hom ≫ L.map δ ≫ v.inv) ▷ H₂) ≫ f.inv ≫ D₂.pot.morphism := by
  intro hM₁ hM₂ hB₁ hB₂ hC₁ hC₂ hU₁ hU₂ hY hY₂ hB₀₂ I₁ I₁' J Ω₂ A₂ G R₂ H₂
    c₁ N₁ N' H₁ H' ℓ AX AF X F δ L ψ A₁ d₁ E b t φ₁ eE₁ heE₁ hφ₁ j hj
  let I₂' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ₂) hU₂ hC₂ D₂.a'
  obtain ⟨v,hv⟩ := smoothTargetRelativeDifferential_factor Y₂.hom hY₂ hB₀₂ D₂.aS
    hU₂ hC₂ ρ₂ D₂.hρ D₂.a' D₂.h D₂.F D₂.eF
  let u := J.mapIso j ≪≫ (ψ.app X).symm
  refine ⟨u,v,?_⟩
  have hu : u.hom = J.map j.hom ≫ ψ.inv.app X := rfl
  have hc := relativeDmCotangentDescent_cube_pullback hY hY₂ hU₁ hU₂
    hB₀₂.isAlgebraicStack hB₀₂.isAlgebraicStack hC₁ hC₂ (schemeStackMap Y.hom) (schemeStackMap Y₂.hom)
    D₁.h D₂.h D₁.F ρ₁ D₂.F ρ₂ D₁.eF D₂.eF iT bS iC θ cT hh cell eρ
    (fun T _ => HodgeAtoms.schemeStack_hom_subsingleton T _ _) AX AF I₁' I₂'
  have h := bigJFixed_marked_naturality Y Y₂ dim₁ dim₂ moduli₁ moduli₂ sM p₁ q₁ π₁ ρ₁ e₁
    p₂ q₂ π₂ ρ₂ e₂ D₁ D₂ τ θ i iC sq c eC eρ hpt hU₂compact hMcompact hU₂diagonal hMdiagonal
    hscheme₂ hfibres₂ A₁ d₁ φ₁ eE₁ heE₁ hφ₁ (u.hom ≫ L.map δ ≫ v.inv)
  suffices hα : (u.hom ≫ L.map δ ≫ v.inv) ≫
      (smoothTargetRelativeDifferential Y₂.hom hY₂ hB₀₂ D₂.aS hU₂ hC₂ ρ₂ D₂.hρ D₂.a' D₂.h D₂.F D₂.eF).val =
      J.map d₁ ≫ (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ iC eρ I₁' I₂').val by
    obtain ⟨w,e,f,he,hr⟩ := h hα
    exact ⟨w,e,f,hu,he,hr⟩
  have paste {C D : Type _} [Category C] [Category D] (J : C ⥤ D)
      {A B T : C} {P Q R S : D}
      (j : A ≅ B) (w : P ≅ J.obj B) (v : Q ≅ R)
      (k : P ⟶ R) (f : B ⟶ T) (g : R ⟶ S) (l : J.obj T ⟶ S)
      (d : A ⟶ T) (d' : Q ⟶ S)
      (hj : j.hom ≫ f = d) (hv : v.hom ≫ g = d')
      (hc : k ≫ g = (w.hom ≫ J.map f) ≫ l) :
      ((J.map j.hom ≫ w.inv) ≫ k ≫ v.inv) ≫ d' = J.map d ≫ l := by
    rw [← hj, ← hv, CategoryTheory.Functor.map_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hc]
  exact paste J j (ψ.app X) v (L.map δ) _ _ _ _ _ hj hv hc

end HodgeAtoms.Stack
