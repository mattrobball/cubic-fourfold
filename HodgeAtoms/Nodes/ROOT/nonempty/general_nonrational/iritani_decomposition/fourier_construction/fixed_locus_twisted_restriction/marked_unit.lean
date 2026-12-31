module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_output
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_projector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Sheaf

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

open CategoryTheory.Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local irreducible] instCategoryDerivedCategory
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Tor" S:max r:max => splitTorusOver S (ULift.{0} (Fin r))

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Res(" F "," hF "," N ")" =>
  EquivariantActionGroupoidDescent _ (Tor _ 1).X hF (trivialDmStackGroupAction (Tor _ 1) F)
    N (groupSchemeActionProduct_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _) (groupSchemeActionTriple_isDeligneMumford (Tor _ 1) (OnBase F) hF)
    (smallEtaleHasDerivedCategory _)

/-- At the fixed arm itself, the marked test gives the original
weight projectors on the first two terms and the domain comparison. -/
theorem bigJFixed_marked_unit {S : Scheme.{0}} {M B : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack (schemeStack S))
    (F : FppfSliceStack S) (hF : IsDeligneMumford (OnBase F).X)
    (b : St B ⟶ St (schemeStack S))
    (g : St M ⟶ St B) (τ : St (OnBase F).X ⟶ St M) (η : τ ≫ g ≅ τ ≫ g)
    (R : RelativeDmCotangentPresentation g)
    {N V K₀ L : D[M]} (r' : N ⟶ K₀) (l' : V ⟶ R.cotangentObject hM hB)
    (a' : N ⟶ V) (tr : R.cotangentObject hM hB ⟶ L⟦(1 : ℤ)⟧)
    (out : L⟦(1 : ℤ)⟧ ⟶ N⟦(1 : ℤ)⟧)
    (d : (dmStackDerivedPullback τ hM hF).obj K₀ ⟶ (dmStackDerivedPullback τ hM hF).obj K₀)
    (g₁ : St (OnBase F).X ⟶ St (schemeStack (Tor S 1).X.left))
    (e₁ : Res(F,hF,((dmStackDerivedPullback τ hM hF).obj N)))
    (e₂ : Res(F,hF,((dmStackDerivedPullback τ hM hF).obj V)))
    (e₃ : Res(F,hF,((dmStackDerivedPullback τ hM hF).obj K₀)))
    (test : BigJFixedMarkedOutput hM hB hS hF b g τ η R r' l' a' tr out d F hF τ
      (Pseudofunctor.StrongTrans.id (OnBase F).X.toSchPseudofunctor) (λ_ τ) g₁ e₁ e₂ e₃) :
    let Q := (OnBase F).X
    let hQ := hF
    let f := τ ≫ g
    let c := (ρ_ f).symm
    let H := dmStackDerivedPullback τ hM hF
    let H₀ := dmStackDerivedPullback τ hM hQ
    let r := H₀.map r'
    let a₀ := H₀.map a'
    let b₀ := H₀.map l' ≫ H₀.map tr
    let t₀ := (λ_ f) ≪≫ η ≪≫ (ρ_ f).symm
    let p' := inducedEtaleRingedToposMorphism τ hM hQ
    letI := unboundedTotalDirectImageCommShift p'
    letI : H₀.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ p').derivedAdj.leftAdjointCommShift ℤ
    let S₀ := H₀.obj (L⟦(1 : ℤ)⟧)
    let j₀ := H₀.map (out) ≫ (H₀.commShiftIso 1).hom.app N
    ∃ (F₀ : RelativeDmCotangentPresentation f) (F' : RelativeDmCotangentPresentation (f ≫ b))
      (Z : StackCotangentTransitivityForComposite f b hQ hB hS F₀ F')
      (_hd : F'.base = schemeStackSmoothAtlas S)
      (y : Z.pullback ≅ Z.pullback)
      (e : H₀.obj L ≅ Z.pullback),
    let v := (dmDerivedPullbackIdentityIso Q hQ).inv.app (F₀.cotangentObject hQ hB) ≫
      (RelativeDmCotangentDescent hQ hQ hB hB f f (𝟙 _) (𝟙 _) t₀ F₀ F₀).val
    let g₀ := relativeDmCotangentChangeBaseMap b _ Z.chartComparison hQ hB hS
    let j := (H₀.commShiftIso 1).app L ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e
    let n := j.inv ≫ j₀ ≫ r⟦(1 : ℤ)⟧'
    (𝟙 _ ≫ g₀ = g₀ ≫ v ∧ v ≫ Z.transitivity = Z.transitivity ≫ y.hom⟦(1 : ℤ)⟧' ∧
      y.hom⟦(1 : ℤ)⟧' ≫ Z.middle = Z.middle ≫ (𝟙 _)⟦(1 : ℤ)⟧' ∧
      y.hom⟦(1 : ℤ)⟧' ≫ n ≫ d⟦(1 : ℤ)⟧' = n) ∧
    H₀.map tr ≫ j.hom =
      (RelativeDmCotangentDescent hM hQ hB hB g f τ (𝟙 _) c R F₀).val ≫ Z.transitivity ∧
    ∀ (W₁ : SplitTorusWeightSummandsObjData 1 F hF (H.obj N) e₁)
      (W₂ : SplitTorusWeightSummandsObjData 1 F hF (H.obj V) e₂)
      (W₃ : SplitTorusWeightSummandsObjData 1 F hF (H.obj K₀) e₃)
      (χ : TauCeti.SplitTorus.characterGroup (Fin 1)),
    let σ := dmMonomialEndo g₁ χ
    let π := derivedWeightProjector 1 F hF (H.obj N) e₁ χ
    let P₂ := W₂.split χ
    let x := y.hom⟦(1 : ℤ)⟧' - derivedUnitAction (Z := Q) σ (Z.pullback⟦(1 : ℤ)⟧)
    ∃ (W : DerivedCategory (DifferentialStackModules Q)) (P : Retract W S₀)
      (P₄ : Retract W (Z.pullback⟦(1 : ℤ)⟧)),
      Triangle.mk a₀ b₀ j₀ ∈ distTriang _ ∧
      a₀ ≫ P₂.r ≫ P₂.i = π ≫ a₀ ∧
      b₀ ≫ P.r ≫ P.i = P₂.r ≫ P₂.i ≫ b₀ ∧
      j₀ ≫ π⟦(1 : ℤ)⟧' = P.r ≫ P.i ≫ j₀ ∧
      bigJFixed_spectral_retract ((x ≫ x) ≫ x ≫ x) P₄ ∧ IsIso (P.i ≫ j.hom ≫ P₄.r) := by
  intro Q hQ f c H H₀ r a₀ b₀ t₀ p' S₀ j₀
  obtain ⟨F₀,F',Z,hz,y,e,loop,eq,all⟩ := test.comparison
  refine ⟨F₀,F',Z,hz,y,e,loop,eq,?_⟩
  intro W₁ W₂ W₃ χ σ π P₂ x
  obtain ⟨W,P,P₄,hb,hd,hx,_,ii,ha,_⟩ := all W₁ W₂ W₃ χ
  have h₁ := (bigJFixed_unit_projector hM hF τ N (W₁.split χ)).trans (W₁.split_r_i χ)
  have h₂ := bigJFixed_unit_projector hM hF τ V (W₂.split χ)
  refine ⟨W,P,P₄,test.full,?_,?_,?_,hx,ii⟩
  · exact ((congrArg (fun f => a₀ ≫ f) h₂.symm).trans ha).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ a₀) h₁))
  · exact hb.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ b₀) h₂).trans (Category.assoc _ _ _)))
  · refine (congrArg (fun f => j₀ ≫ f⟦(1 : ℤ)⟧') h₁.symm).trans ?_
    rw [Functor.map_comp]
    exact hd

end HodgeAtoms.Stack
