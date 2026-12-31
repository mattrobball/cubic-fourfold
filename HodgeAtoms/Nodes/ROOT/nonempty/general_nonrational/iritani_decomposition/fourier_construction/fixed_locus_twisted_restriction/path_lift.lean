module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_triple
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_base_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_base_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.base_heq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_square_source_map_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_paste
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
/-- Realize the untwisted composite as a single smooth comparison over
the given restriction cell, keeping the induced identity on the base. -/
theorem bigJFixed_path_lift {X Y S : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hS : IsAlgebraicStack S)
    {f : St X ⟶ St S} {q : St Y ⟶ St S} {τ : St Y ⟶ St X}
    {A B : RelativeDmCotangentPresentation f} {C D : RelativeDmCotangentPresentation q}
    {c : τ ≫ f ≅ q ≫ 𝟙 (St S)}
    (P : RelativeDmCotangentPresentationMap A B (𝟙 _) (𝟙 _) ((λ_ f) ≪≫ (ρ_ f).symm))
    (R : RelativeDmCotangentPresentationMap B C τ (𝟙 _) c)
    (Z : RelativeDmCotangentPresentationMap C D (𝟙 _) (𝟙 _) ((λ_ q) ≪≫ (ρ_ q).symm))
    (ha : representedSmoothCech S hS B.base = representedSmoothCech S hS A.base)
    (hx : HEq (smoothAtlasCechMap (𝟙 (St S)) hS hS A.base B.base P.baseMap P.baseComm)
      (𝟙 (representedSmoothCech S hS A.base)))
    (hb : representedSmoothCech S hS C.base = representedSmoothCech S hS B.base)
    (hy : HEq (smoothAtlasCechMap (𝟙 (St S)) hS hS B.base C.base R.baseMap R.baseComm)
      (𝟙 (representedSmoothCech S hS B.base)))
    (hc : representedSmoothCech S hS D.base = representedSmoothCech S hS C.base)
    (hz : HEq (smoothAtlasCechMap (𝟙 (St S)) hS hS C.base D.base Z.baseMap Z.baseComm)
      (𝟙 (representedSmoothCech S hS C.base)))
    (L : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Str (representedSmoothCech S hS A.base)))))
    (M : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Str (representedSmoothCech S hS B.base)))))
    (N : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Str (representedSmoothCech S hS C.base)))))
    (O : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (Str (representedSmoothCech S hS D.base)))))
    (hm : HEq M L) (hn : HEq N M) (ho : HEq O N)
    {T T' : DerivedCategory (DifferentialStackModules X)}
    {W V : DerivedCategory (DifferentialStackModules Y)}
    (i : T = (unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) A.source hX)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX hS A))).obj L))
    (j : T' = (unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) B.source hX)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX hS B))).obj M))
    (k : W = (unboundedTotalDirectImage (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) C.source hY)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hY hS C))).obj N))
    (l : V = (unboundedTotalDirectImage (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) D.source hY)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hY hS D))).obj O)) :
    let r := bigJFixed_smooth_arrow hX hX hS hS P ha hx L M hm i j
    let s := bigJFixed_smooth_arrow hX hY hS hS R hb hy M N hn j k
    let z := bigJFixed_smooth_arrow hY hY hS hS Z hc hz N O ho k l
    let H := dmStackDerivedPullback τ hX hY
    ∃ (E : RelativeDmCotangentPresentationMap A D τ (𝟙 _) c)
      (ht : HEq (smoothAtlasCechMap (𝟙 (St S)) hS hS A.base D.base E.baseMap E.baseComm)
        (𝟙 (representedSmoothCech S hS A.base))),
      bigJFixed_smooth_arrow hX hY hS hS E (hc.trans (hb.trans ha)) ht L O (ho.trans (hn.trans hm)) i l =
        (dmEtaleDerivedTriangleComparison (𝟙 (St X)) τ τ (ρ_ τ) hX hX hY).inv.app T ≫
          H.map r ≫ s ≫ (dmDerivedPullbackIdentityIso Y hY).inv.app W ≫ z := by
  intro r s z H
  let I := 𝟙 (St S)
  let J := 𝟙 (St Y)
  let α := whiskerLeftIso J (ρ_ τ) ≪≫ (λ_ τ)
  let β := (λ_ (I ≫ I)) ≪≫ (λ_ I)
  have h := bigJFixed_loop_paste ((λ_ f) ≪≫ (ρ_ f).symm) c (ρ_ τ) (Iso.refl q) (by
    intro T x
    change (𝟙 _ ≫ 𝟙 _) ≫ cellAt c.hom T x ≫ 𝟙 _ =
      (f.app T).toFunctor.map (𝟙 _) ≫ cellAt c.hom T x
    simp
    erw [Category.comp_id, Category.id_comp])
  simp only [Iso.refl_trans] at h
  let E := (Z.comp (R.comp P)).transport α β c h
  have hxy := bigJFixed_base_heq ha hb hx hy (sourceMap_comp hX hX hY hS hS hS R P).2.1
  have hxyz := bigJFixed_base_heq (hb.trans ha) hc hxy hz
    (sourceMap_comp hX hY hY hS hS hS Z (R.comp P)).2.1
  have ht := (relativeCechSquareBaseMap_transport hS hS (Z.comp (R.comp P)) α β c h).symm.heq.trans hxyz
  have left := bigJFixed_smooth_triple hX hY hS P R Z α β ha hx hb hy hc hz hxy hxyz
    L M N O hm hn ho i j k l h ht
  exact ⟨E,ht,left.trans (bigJFixed_loop_transport hX hY (ρ_ τ) r s z)⟩
end HodgeAtoms.Stack
