module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_kappa
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare.cotangentPullbackToDm_sourceModel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDm_comp_algebraic.raw_equalities
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change

public noncomputable section

namespace HodgeAtoms
open HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

universe u

attribute [local instance] cechSiteHasDerivedCategory smallEtaleHasDerivedCategory
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The first square in a pasted comparison gives a low-degree
factorization after pullback and descent to a DM test stack. -/
theorem bigJFixed_middle_factor
    {X S X' S' X'' S'' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {A'' : RelativeDmCotangentPresentation f''}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {g' : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor}
    {h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h} {e' : g' ≫ f' ≅ f'' ≫ h'}
    (hX : IsDeligneMumford X) (hX' : IsAlgebraicStack X') (hX'' : IsDeligneMumford X'')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    (P' : RelativeDmCotangentPresentationMap A' A'' g' h' e') 
    (hc : IsTwoCartesianWithCell f h g f' e) :
    let B := P'.cotangentPullbackToDm hX' hX'' hS' hS''
    ∃ i : _ ⟶ B.1, i ≫ B.2 = (P'.comp P).cotangentMap hX hX'' hS hS'' ∧
      IsIso ((DerivedCategory.homologyFunctor _ 0).map i) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map i) := by
  intro B
  have src := (P'.comp P).cotangentPullbackToDm_sourceModel hX hX'' hS hS''
  rw [(P'.comp P).cotangentPullbackToDm_eq_pair hX.isAlgebraicStack hX'' hS hS''] at src
  obtain ⟨j,hj⟩ := src
  obtain ⟨b,hb⟩ := bigJFixed_middle_kappa hX.isAlgebraicStack hX' hX''.isAlgebraicStack
    hS hS' hS'' P P'
  let U := unboundedTotalDirectImage (relativeCotangentAugmentation hX''.isAlgebraicStack
    (𝟙 X''.toSchPseudofunctor) (stackIdentity_isRepresentable X'') A''.source hX'')
  let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX'
      (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm)
      A.source A'.source P.sourceMap P.sourceComm
  let p' := relativeCechSquareSourceMap hX' hX''.isAlgebraicStack
      (𝟙 X'.toSchPseudofunctor) (𝟙 X''.toSchPseudofunctor)
      (stackIdentity_isRepresentable X') (stackIdentity_isRepresentable X'') g' g'
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g').symm)
      A'.source A''.source P'.sourceMap P'.sourceComm
  let q := relativeCechSquareSourceMap hS hS'
      (𝟙 S.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable S') h h
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm)
      A.base A'.base P.baseMap P.baseComm
  let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack
      (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
      A.base A.source A.chartMap A.chartComm
  let d' := relativeCechSquareSourceMap hS' hX'
      (𝟙 S'.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
      (stackIdentity_isRepresentable S') (stackIdentity_isRepresentable X') f' f'
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
      A'.base A'.source A'.chartMap A'.chartComm
  let Fp' := CategoryTheory.Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _ (Ringed p')
  let HP := P.totalCechRingedSquare hX.isAlgebraicStack hX' hS hS'
  let δP := HP.choose_spec.choose
  let κP := ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q)
      (Ringed p) δP
  obtain ⟨hi,he⟩ := bigJFixed_middle_low hc P hX.isAlgebraicStack hX' hS hS' hX'' A''.source p'
  let t := U.map (Fp'.map κP)
  have hi' : IsIso ((DerivedCategory.homologyFunctor _ 0).map t) := hi
  have he' : Epi ((DerivedCategory.homologyFunctor _ (-1)).map t) := he
  unfold B
  rw [P'.cotangentPullbackToDm_eq_pair hX' hX'' hS' hS'']
  refine ⟨j.hom ≫ U.map b.inv ≫ t, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ hj
    dsimp only [t]
    rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← hb, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_assoc]
  · simp only [CategoryTheory.Functor.map_comp]
    infer_instance
  · simp only [CategoryTheory.Functor.map_comp]
    infer_instance

end HodgeAtoms
