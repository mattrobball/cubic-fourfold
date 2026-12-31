module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_triple
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_base_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_base_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.base_heq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_square_source_map_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_parallel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_first.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_independent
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
/-- The identity and translated paths have the same coefficient arrow
after compensating the loop on the restricted presentation. -/
theorem bigJFixed_parallel_path {X Y E : StackInGroupoids.{0}} {S : Scheme.{0}}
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
    {c : τ ≫ f ≅ q ≫ 𝟙 (St E)}
    (P₀ : RelativeDmCotangentPresentationMap A B (𝟙 _) (𝟙 _) ((λ_ f) ≪≫ (ρ_ f).symm))
    (R : RelativeDmCotangentPresentationMap B C τ (𝟙 _) c)
    (Q₀ : RelativeDmCotangentPresentationMap C D (𝟙 _) (𝟙 _) ((λ_ q) ≪≫ (ρ_ q).symm))
    {g₂ : St X ⟶ St X} {u₂ : g₂ ≫ f ≅ f ≫ 𝟙 (St E)}
    (P₁ : RelativeDmCotangentPresentationMap A B g₂ (𝟙 _) u₂)
    {η : q ≅ q}
    (Q₁ : RelativeDmCotangentPresentationMap C D (𝟙 _) (𝟙 _) ((λ_ q) ≪≫ η ≪≫ (ρ_ q).symm))
    (b : τ ≫ g₂ ≅ τ)
    (H : ∀ T x, cellAt u₂.hom T ((τ.app T).toFunctor.obj x) ≫ cellAt c.hom T x ≫
        cellAt η.hom T x = (f.app T).toFunctor.map (cellAt b.hom T x) ≫ cellAt c.hom T x)
    (hp : (⟨P₀.baseMap,P₀.baseComm⟩ : Σ k : B.base.U ⟶ A.base.U,
      ofPresheafHom (yoneda.map k) ≫ A.base.map ≅ B.base.map ≫ (𝟙 (St E))) = ⟨P₁.baseMap,P₁.baseComm⟩)
    (hq : (⟨Q₀.baseMap,Q₀.baseComm⟩ : Σ k : D.base.U ⟶ C.base.U,
      ofPresheafHom (yoneda.map k) ≫ C.base.map ≅ D.base.map ≫ (𝟙 (St E))) = ⟨Q₁.baseMap,Q₁.baseComm⟩)
    (ha : B.base = A.base)
    (hx : HEq (smoothAtlasCechMap (𝟙 (St E)) hB hB A.base B.base P₀.baseMap P₀.baseComm)
      (𝟙 (representedSmoothCech E hB A.base)))
    (hb : C.base = B.base)
    (hy : HEq (smoothAtlasCechMap (𝟙 (St E)) hB hB B.base C.base R.baseMap R.baseComm)
      (𝟙 (representedSmoothCech E hB B.base)))
    (hc : D.base = C.base)
    (hz : HEq (smoothAtlasCechMap (𝟙 (St E)) hB hB C.base D.base Q₀.baseMap Q₀.baseComm)
      (𝟙 (representedSmoothCech E hB C.base)))
    (hx₂ : HEq (smoothAtlasCechMap (𝟙 (St E)) hB hB A.base B.base P₁.baseMap P₁.baseComm)
      (𝟙 (representedSmoothCech E hB A.base)))
    (hz₂ : HEq (smoothAtlasCechMap (𝟙 (St E)) hB hB C.base D.base Q₁.baseMap Q₁.baseComm)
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
    let g := 𝟙 (St X)
    let J := 𝟙 (St Y)
    let α := whiskerLeftIso J (ρ_ τ) ≪≫ (λ_ τ)
    let α₂ := whiskerLeftIso J b ≪≫ (λ_ τ)
    let i := (bigJFixed_site_first U).choose
    let j := (bigJFixed_site_first V).choose
    let k := (bigJFixed_site_first W).choose
    let l := (bigJFixed_site_first Z).choose
    let r := bigJFixed_smooth_arrow hX hX hB hB P₀ (congrArg (representedSmoothCech E hB) ha) hx L M hm i j
    let s := bigJFixed_smooth_arrow hX hY hB hB R (congrArg (representedSmoothCech E hB) hb) hy M N hn j k
    let z := bigJFixed_smooth_arrow hY hY hB hB Q₀ (congrArg (representedSmoothCech E hB) hc) hz N O ho k l
    let v := (dmDerivedPullbackCompIso g τ hX hX hY).hom.app U.pullback ≫
      (dmStackDerivedPullback τ hX hY).map r ≫ s
    let r₂ := bigJFixed_smooth_arrow hX hX hB hB P₁ (congrArg (representedSmoothCech E hB) ha) hx₂ L M hm i j
    let z₂ := bigJFixed_smooth_arrow hY hY hB hB Q₁ (congrArg (representedSmoothCech E hB) hc) hz₂ N O ho k l
    let v₂ := (dmDerivedPullbackCompIso g₂ τ hX hX hY).hom.app U.pullback ≫
      (dmStackDerivedPullback τ hX hY).map r₂ ≫ s
    (dmEtaleDerivedTwoMorphism hX hY α).inv.app U.pullback ≫
      (dmDerivedPullbackCompIso (τ ≫ g) J hX hY hY).hom.app U.pullback ≫
      (dmStackDerivedPullback J hY hY).map v ≫ z =
      (dmEtaleDerivedTwoMorphism hX hY α₂).inv.app U.pullback ≫
      (dmDerivedPullbackCompIso (τ ≫ g₂) J hX hY hY).hom.app U.pullback ≫
      (dmStackDerivedPullback J hY hY).map v₂ ≫ z₂ := by
  intro L M N O hm hn ho g J α α₂ i j k l
  let I := 𝟙 (St E)
  let β := (λ_ (I ≫ I)) ≪≫ (λ_ I)
  refine bigJFixed_smooth_parallel hX hY hB P₀ R Q₀ α β P₁ Q₁ α₂ hp hq
    (congrArg (representedSmoothCech E hB) ha) hx (congrArg (representedSmoothCech E hB) hb) hy
    (congrArg (representedSmoothCech E hB) hc) hz hx₂ hz₂ L M N O hm hn ho i j k l ?_ ?_ ?_
  · intro G G' hG hG' he he'
    exact bigJFixed_smooth_independent h hX hY hB hS hs Z G G' (hc.trans (hb.trans ha))
      he he' hG hG' L O (ho.trans (hn.trans hm)) rfl i l
  · have e := bigJFixed_loop_paste ((λ_ f) ≪≫ (ρ_ f).symm) c (ρ_ τ) (Iso.refl q) (by
      intro T x
      change (𝟙 _ ≫ 𝟙 _) ≫ cellAt c.hom T x ≫ 𝟙 _ =
        (f.app T).toFunctor.map (𝟙 _) ≫ cellAt c.hom T x
      simp
      erw [Category.comp_id, Category.id_comp])
    simpa only [Iso.refl_trans] using e
  · exact bigJFixed_loop_paste u₂ c b η H

end HodgeAtoms.Stack
