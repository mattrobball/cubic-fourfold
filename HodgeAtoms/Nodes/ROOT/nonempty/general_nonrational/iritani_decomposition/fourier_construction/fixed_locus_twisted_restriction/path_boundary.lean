module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.parallel_path
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.parallel_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restrict_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_calculation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arrow_boundary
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
local notation "Str" a:arg => SimplicialSpaceEtaleSite.structureSheaf a

open RelativeDmCotangentPresentationMap
local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

set_option cleanup.letToHave false in
/-- The untwisted three-step smooth comparison preserves the
transitivity map, including its derived shift. -/
theorem bigJFixed_path_boundary {X Y E : StackInGroupoids.{0}} {S : Scheme.{0}}
    (h : St E ⟶ St (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack E)
    (hS : IsAlgebraicStack (schemeStack S)) (hs : IsSmoothOver ⟨E,h⟩)
    {f : St X ⟶ St E} {q : St Y ⟶ St E} {τ : St Y ⟶ St X}
    {A B : RelativeDmCotangentPresentation f} {C D : RelativeDmCotangentPresentation q}
    {A' B' : RelativeDmCotangentPresentation (f.vcomp h)}
    {C' D' : RelativeDmCotangentPresentation (q.vcomp h)}
    (U : StackCotangentTransitivityForComposite f h hX hB hS A A')
    (V : StackCotangentTransitivityForComposite f h hX hB hS B B')
    (W : StackCotangentTransitivityForComposite q h hY hB hS C C')
    (Z : StackCotangentTransitivityForComposite q h hY hB hS D D')
    (ha' : A'.base = schemeStackSmoothAtlas S) (hd' : D'.base = schemeStackSmoothAtlas S)
    {c : τ ≫ f ≅ q ≫ 𝟙 (St E)}
    (P₀ : RelativeDmCotangentPresentationMap A B (𝟙 _) (𝟙 _) ((λ_ f) ≪≫ (ρ_ f).symm))
    (R : RelativeDmCotangentPresentationMap B C τ (𝟙 _) c)
    (Q₀ : RelativeDmCotangentPresentationMap C D (𝟙 _) (𝟙 _) ((λ_ q) ≪≫ (ρ_ q).symm))
    (ha : B.base = A.base)
    (hx : HEq (smoothAtlasCechMap (𝟙 (St E)) hB hB A.base B.base P₀.baseMap P₀.baseComm)
      (𝟙 (representedSmoothCech E hB A.base)))
    (hb : C.base = B.base)
    (hy : HEq (smoothAtlasCechMap (𝟙 (St E)) hB hB B.base C.base R.baseMap R.baseComm)
      (𝟙 (representedSmoothCech E hB B.base)))
    (hc : D.base = C.base)
    (hz : HEq (smoothAtlasCechMap (𝟙 (St E)) hB hB C.base D.base Q₀.baseMap Q₀.baseComm)
      (𝟙 (representedSmoothCech E hB C.base))) :
    let L := DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS A'.base A.base
      U.chartComparison.baseMap U.chartComparison.baseComm)
    let M := DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS B'.base B.base
      V.chartComparison.baseMap V.chartComparison.baseComm)
    let N := DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS C'.base C.base
      W.chartComparison.baseMap W.chartComparison.baseComm)
    let O := DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS D'.base D.base
      Z.chartComparison.baseMap Z.chartComparison.baseComm)
    ∀ (hm : HEq M L) (hn : HEq N M) (ho : HEq O N),
    let i := (bigJFixed_site_first U).choose
    let j := (bigJFixed_site_first V).choose
    let k := (bigJFixed_site_first W).choose
    let l := (bigJFixed_site_first Z).choose
    let r := bigJFixed_smooth_arrow hX hX hB hB P₀ (congrArg (representedSmoothCech E hB) ha) hx L M hm i j
    let s := bigJFixed_smooth_arrow hX hY hB hB R (congrArg (representedSmoothCech E hB) hb) hy M N hn j k
    let z := bigJFixed_smooth_arrow hY hY hB hB Q₀ (congrArg (representedSmoothCech E hB) hc) hz N O ho k l
    let H := dmStackDerivedPullback τ hX hY
    let p := inducedEtaleRingedToposMorphism τ hX hY
    letI := unboundedTotalDirectImageCommShift p
    letI : H.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ p).derivedAdj.leftAdjointCommShift ℤ
    let a := (dmEtaleDerivedTriangleComparison (𝟙 (St X)) τ τ (ρ_ τ) hX hX hY).inv.app U.pullback ≫
      H.map r ≫ s ≫ (dmDerivedPullbackIdentityIso Y hY).inv.app W.pullback ≫ z
    H.map U.transitivity ≫ (H.commShiftIso 1).hom.app U.pullback ≫ a⟦(1 : ℤ)⟧' =
      (RelativeDmCotangentDescent hX hY hB hB f q τ (𝟙 _) c A D).val ≫ Z.transitivity := by
  intro L M N O hm hn ho i j k l r s z H p a
  let := unboundedTotalDirectImageCommShift p
  let : H.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ p).derivedAdj.leftAdjointCommShift ℤ
  obtain ⟨P,ht,he⟩ := bigJFixed_path_lift hX hY hB P₀ R Q₀
    (congrArg (representedSmoothCech E hB) ha) hx (congrArg (representedSmoothCech E hB) hb) hy
    (congrArg (representedSmoothCech E hB) hc) hz L M N O hm hn ho i j k l
  have H' := bigJFixed_arrow_boundary h hX hY hB hS hs τ U Z ha' hd' P
    (hc.trans (hb.trans ha)) ht (ho.trans (hn.trans hm))
  exact (congrArg (fun m => H.map U.transitivity ≫ (H.commShiftIso 1).hom.app U.pullback ≫
    (shiftFunctor _ (1 : ℤ)).map m) he.symm).trans H'
end HodgeAtoms.Stack
