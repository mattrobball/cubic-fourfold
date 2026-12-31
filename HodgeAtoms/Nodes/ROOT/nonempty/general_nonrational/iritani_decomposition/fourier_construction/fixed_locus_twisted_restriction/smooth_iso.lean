module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.adj_shift
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "R" a:arg => SimplicialSpaceEtaleSite.structureSheaf a

theorem bigJFixed_smooth_iso
    {X Y : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (τ : StackInGroupoids.Hom Y X)
    {I J A A' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}}
    (ε : RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor) (R I))
    (ε' : RingedToposMorphism (structureSheafCommRing Y.toSchPseudofunctor) (R J))
    (p : RingedToposMorphism (R I) (R J))
    (e : RingedToposMorphism.Iso (ε.comp p) ((inducedEtaleRingedToposMorphism τ hX hY).comp ε'))
    (F : RingedToposMorphism (R A) (R I)) (F' : RingedToposMorphism (R A') (R J))
    (q : A' ⟶ A) (d : RingedToposMorphism.Iso (F.comp p) ((Ringed q).comp F'))
    (ha : A' = A) (hq : HEq q (𝟙 A))
    (L : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (R A))))
    (L' : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (R A'))))
    (hl : HEq L' L) :
    let H := dmStackDerivedPullback τ hX hY
    let K := (ringedToposTotalLeftPullback _ _ F).obj L
    let Z := (unboundedTotalDirectImage ε).obj K
    IsIso ((derivedPullbackDirectImageAdjunction _ _ ε').derivedAdj.unit.app (H.obj (Z⟦(1 : ℤ)⟧))) →
    IsIso ((derivedPullbackDirectImageAdjunction _ _ ε).derivedAdj.counit.app (K⟦(1 : ℤ)⟧)) →
    IsIso (bigJFixed_smooth_map hX hY τ ε ε' p e F F' q d ha hq L L' hl) := by
  subst A'
  have hq' := eq_of_heq hq
  have hl' := eq_of_heq hl
  subst q L'
  intro H K Z hu hc
  have detect {C D : Type 2} [Category.{1} C] [Category.{1} D] [HasShift C ℤ] [HasShift D ℤ]
      {T U : C ⥤ D} [T.CommShift ℤ] [U.CommShift ℤ] (t : T ⟶ U) [NatTrans.CommShift t ℤ]
      (X : C) (h : IsIso (t.app (X⟦(1 : ℤ)⟧))) : IsIso (t.app X) := by
    have eq := NatTrans.shift_app_comm t (1 : ℤ) X
    have : IsIso ((T.commShiftIso 1).hom.app X ≫ (t.app X)⟦(1 : ℤ)⟧') := by rw [eq]; infer_instance
    have := IsIso.of_isIso_comp_left ((T.commShiftIso 1).hom.app X) ((t.app X)⟦(1 : ℤ)⟧')
    exact isIso_of_reflects_iso _ (shiftFunctor _ (1 : ℤ))
  let A := (derivedPullbackDirectImageAdjunction _ _ ε).derivedAdj
  let B := (derivedPullbackDirectImageAdjunction _ _ ε').derivedAdj
  let η := inducedEtaleRingedToposMorphism τ hX hY
  let := unboundedTotalDirectImageCommShift ε
  let := unboundedTotalDirectImageCommShift ε'
  let := unboundedTotalDirectImageCommShift η
  let := A.leftAdjointCommShift ℤ
  let := B.leftAdjointCommShift ℤ
  let : H.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ η).derivedAdj.leftAdjointCommShift ℤ
  have : A.CommShift ℤ := A.commShift_of_rightAdjoint ℤ
  have : B.CommShift ℤ := B.commShift_of_rightAdjoint ℤ
  have unit : IsIso (B.unit.app (H.obj Z)) := detect (Functor.whiskerLeft H B.unit) Z hu
  have counit := detect A.counit K hc
  unfold bigJFixed_smooth_map
  dsimp only
  rw [Adjunction.homEquiv_unit]
  change IsIso (A.counit.app K) at counit
  let γ := ringedToposPastedPullbackComp F p F' (ringedToposIsoSymm (d.trans
    ((ringedToposCompWhiskerFirstIso (bigJFixed_site_unit _).choose F').trans
      (RingedToposMorphism.leftUnitor F'))))
  let θ := ringedToposDerivedPullbackSquareIso ε ε' η p e
  let z := asIso (B.unit.app (H.obj Z)) ≪≫ (unboundedTotalDirectImage ε').mapIso
    (θ.app Z ≪≫ (ringedToposTotalLeftPullback _ _ p).mapIso (asIso (A.counit.app K)) ≪≫ γ.app L)
  exact z.isIso_hom
end HodgeAtoms.Stack
