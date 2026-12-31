module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.parallel_path
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.parallel_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restrict_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.descent_path
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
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
/-- A compensated loop on the test stack preserves the whole refined
triangle and the ambient middle. The same restriction isomorphism intertwines
the relative transitivity maps, and it intertwines the first maps of the two
triangles through the cotangent comparison of the composites to the base. -/
theorem bigJFixed_tower_first {X Y E : StackInGroupoids.{0}} {S : Scheme.{0}}
    (h : St E ⟶ St (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack E)
    (hS : IsAlgebraicStack (schemeStack S)) (hs : IsSmoothOver ⟨E,h⟩)
    {f : St X ⟶ St E} {q : St Y ⟶ St E} {τ : St Y ⟶ St X}
    {A : RelativeDmCotangentPresentation f}
    {A' : RelativeDmCotangentPresentation (f.vcomp h)}
    (U : StackCotangentTransitivityForComposite f h hX hB hS A A')
    (ha' : A'.base = schemeStackSmoothAtlas S)
    {g₂ : St X ⟶ St X}
    (u₂ : g₂ ≫ f ≅ f ≫ 𝟙 (St E)) (c : τ ≫ f ≅ q ≫ 𝟙 (St E))
    (u : g₂ ≫ (f ≫ h) ≅ (f ≫ h) ≫ 𝟙 _) (w : τ ≫ (f ≫ h) ≅ (q ≫ h) ≫ 𝟙 _)
    (b : τ ≫ g₂ ≅ τ) (η : q ≅ q)
    (H : ∀ T x, cellAt u₂.hom T ((τ.app T).toFunctor.obj x) ≫ cellAt c.hom T x ≫
        cellAt η.hom T x = (f.app T).toFunctor.map (cellAt b.hom T x) ≫ cellAt c.hom T x)
    :
    let H₀ := dmStackDerivedPullback τ hX hY
    let K := A'.cotangentObject hX hS
    let d := (dmEtaleDerivedTriangleComparison g₂ τ τ b hX hX hY).inv.app K ≫
      H₀.map (RelativeDmCotangentDescent hX hX hS hS (f ≫ h) (f ≫ h) g₂ (𝟙 _) u A' A').val
    let t := (λ_ q) ≪≫ η ≪≫ (ρ_ q).symm
    let p := inducedEtaleRingedToposMorphism τ hX hY
    letI := unboundedTotalDirectImageCommShift p
    letI : H₀.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ p).derivedAdj.leftAdjointCommShift ℤ
    ∃ (D : RelativeDmCotangentPresentation q) (D' : RelativeDmCotangentPresentation (q ≫ h))
      (Z : StackCotangentTransitivityForComposite q h hY hB hS D D')
      (_hd : D'.base = schemeStackSmoothAtlas S)
      (y : Z.pullback ≅ Z.pullback)
      (e : H₀.obj U.pullback ≅ Z.pullback),
    let v := (dmDerivedPullbackIdentityIso Y hY).inv.app (D.cotangentObject hY hB) ≫
      (RelativeDmCotangentDescent hY hY hB hB q q (𝟙 _) (𝟙 _) t D D).val
    let g := relativeDmCotangentChangeBaseMap h _ Z.chartComparison hY hB hS
    let j := (H₀.commShiftIso 1).app U.pullback ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e
    let n := j.inv ≫ H₀.map U.middle ≫ (H₀.commShiftIso 1).hom.app K
    (𝟙 _ ≫ g = g ≫ v ∧ v ≫ Z.transitivity = Z.transitivity ≫ y.hom⟦(1 : ℤ)⟧' ∧
      y.hom⟦(1 : ℤ)⟧' ≫ Z.middle = Z.middle ≫ (𝟙 _)⟦(1 : ℤ)⟧' ∧
      y.hom⟦(1 : ℤ)⟧' ≫ n ≫ d⟦(1 : ℤ)⟧' = n) ∧
    H₀.map U.transitivity ≫ j.hom =
      (RelativeDmCotangentDescent hX hY hB hB f q τ (𝟙 _) c A D).val ≫ Z.transitivity ∧
    e.hom ≫ Z.first = H₀.map U.first ≫
      (RelativeDmCotangentDescent hX hY hS hS (f ≫ h) (q ≫ h) τ (𝟙 _) w A' D').val := by
  intro H₀ K d t p
  let := unboundedTotalDirectImageCommShift p
  let : H₀.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ p).derivedAdj.leftAdjointCommShift ℤ
  obtain ⟨B,B',V,hb',P₀,P₁,ha,hp,hx,hx₂,hm,⟨ir,_,fr⟩,⟨ir₂,_,fr₂⟩⟩ :=
    bigJFixed_parallel_pair h hX hB hS hs g₂ U ha' u₂ ((λ_ (f ≫ h)) ≪≫ (ρ_ (f ≫ h)).symm) u
  obtain ⟨C,C',W,hc',R,hb,hy,hn,is',_,fs⟩ :=
    bigJFixed_restrict_pair h hX hY hB hS hs τ V hb' c w
  let wq := (λ_ (q ≫ h)) ≪≫ (ρ_ (q ≫ h)).symm
  obtain ⟨D,D',Z,hd',Q₀,Q₁,hc,hq,hz,hz₂,ho,⟨iz,tz,fz⟩,⟨iz₂,tz₂,fz₂⟩⟩ :=
    bigJFixed_parallel_pair h hY hB hS hs (𝟙 (St Y)) W hc' t wq wq
  have eq := bigJFixed_parallel_path h hX hY hB hS hs U V W Z P₀ R Q₀ P₁ Q₁ b H hp hq
    ha hx hb hy hc hz hx₂ hz₂ hm hn ho
  have hbdy := bigJFixed_path_boundary h hX hY hB hS hs U V W Z ha' hd' P₀ R Q₀
    ha hx hb hy hc hz hm hn ho
  let : H₀.Additive := dmStackDerivedPullback_additive τ hX hY
  let p' := inducedEtaleRingedToposMorphism (𝟙 (St Y)) hY hY
  let := unboundedTotalDirectImageCommShift p'
  let : (dmStackDerivedPullback (𝟙 (St Y)) hY hY).CommShift ℤ :=
    (derivedPullbackDirectImageAdjunction _ _ p').derivedAdj.leftAdjointCommShift ℤ
  obtain ⟨y,e,heq,hrest⟩ := bigJFixed_tower_calculation hX hY hS hB q h η W Z b u A' B'
    U.first V.first U.middle_eq _ _ _ _ _ ir ir₂ is' iz iz₂ fr fr₂ eq tz tz₂ (fz.trans fz₂.symm)
  refine ⟨D,D',Z,hd',y,e,heq,?_,?_⟩
  · refine Eq.trans ?_ hbdy
    exact (congrArg (fun m => H₀.map U.transitivity ≫ (H₀.commShiftIso 1).hom.app U.pullback ≫
      (shiftFunctor _ (1 : ℤ)).map m) hrest.symm)
  · refine (congrArg (fun m => m ≫ Z.first) hrest.symm).trans ?_
    exact bigJFixed_first_path hX hY hS τ A' B' C' D' _ w wq w U.first V.first W.first Z.first
      _ _ _ fr fs fz

end HodgeAtoms.Stack
