module

import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_atlas_length_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.power_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.equivalence_representable

public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.levelwise_smooth
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.simplicial_smooth_cotangent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation
public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- Smoothness on the represented nerves by base change along the diagonal. -/
theorem verticalCechSmooth {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : HodgeAtoms.Stack.ofPresheafHom (yoneda.map k) ≫ aS.map ≅ aB.map ≫ h)
    (hlift : IsSmoothAtlasLift h aS aB k comm)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) h)
    (n : SemiSimplexCategoryᵒᵖ) :
    smoothSpaceHom ((smoothAtlasCechMap h hB hS aS aB k comm).app n) := by
  obtain ⟨q,hq,⟨eq⟩⟩ := smoothAtlasCechMap_exists_smooth_factor h hB hS aS aB k comm hlift n
  let I := Fin (n.unop.len + 1)
  let r := (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) aS n).1.2
  let t := relativeCechPowerHom I aS.map
  let d := relativeCechPowerDiagonal I S.toSchPseudofunctor
  let g := 𝟙 S.toSchPseudofunctor ≫ d
  let f := h ≫ d
  have ht := ((isRepresentableWith_iff _).mp
    (relativeCechPowerHom_smooth aS.map aS.isSmooth (I := I))).1
  let e : f ≅ h ≫ g := (Bicategory.whiskerLeftIso h (Bicategory.leftUnitor d)).symm
  let a := TauCeti.Stack.twoFiberProduct.swap.{u+1,u} f t
  let b := TauCeti.Stack.twoFiberProduct.swap.{u+1,u} t g
  let m := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} t g
    (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} t f)
    (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} t f ≫ h)
    (TauCeti.Stack.twoFiberProduct.mapRightSquareIso.{u+1,u} t h e)
  have ha : IsRepresentableWith (HoldsViaSome @Smooth) a :=
    isRepresentableWith_holdsViaSome_of_app_isEquivalence
      (twoFibreProduct_isGroupoid f t B.isGroupoid ht)
      (twoFibreProduct_isGroupoid t f ht B.isGroupoid) a
      (fun w => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app _ _ ⟨w⟩) _ (fun _ => inferInstance)
  have hb : IsRepresentableWith (HoldsViaSome @Smooth) b :=
    isRepresentableWith_holdsViaSome_of_app_isEquivalence
      (twoFibreProduct_isGroupoid t g ht S.isGroupoid)
      (twoFibreProduct_isGroupoid g t S.isGroupoid ht) b
      (fun w => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app _ _ ⟨w⟩) _ (fun _ => inferInstance)
  have hm : IsRepresentableWith (HoldsViaSome @Smooth) m :=
    twoFiberProduct_rightMap_isRepresentableWith t h e ht S.isGroupoid B.isGroupoid hs
  let l := a ≫ m ≫ b
  have hl := compositionRepresentableSmooth a (m ≫ b) ha (compositionRepresentableSmooth m b hm hb)
  let v := relativeCechLevelMap.{u+1,u,u,u+1} I h aS.map
  have pt (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (TauCeti.Stack.twoFiberProduct.{u+1,u} f t).obj W) :
      (l.app W).toFunctor.obj x ≅ (v.app W).toFunctor.obj x := by
    refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
    let y := (a.app W).toFunctor.obj x
    have hy : ((m.app W).toFunctor.obj y).iso.hom = y.iso.hom := by
      change ((TauCeti.Stack.twoFiberProduct.mapRightSquareIso.{u+1,u} t h e).hom.as.app W).toNatTrans.app y = _
      rw [TauCeti.Stack.twoFiberProduct.mapRightSquareIso_hom_app]
      change y.iso.hom ≫ 𝟙 _ = _
      exact Category.comp_id _
    have hi := congrArg (fun z => Iso.inv z) (Iso.ext hy :
      ((m.app W).toFunctor.obj y).iso = y.iso)
    simp only [Iso.refl_hom]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact hi.symm
  have iso : q ≫ l ≫ r.hom ≅ q ≫ v ≫ r.hom :=
    Pseudofunctor.StrongTrans.isoMk
      (fun W => Cat.Hom.isoMk (@IsDiscrete.natIso _ _ _ _
        (Pseudofunctor.isDiscrete_ofPresheaf_obj _ _) _ _
        (fun x => (r.hom.app W).toFunctor.mapIso (pt W ((q.app W).toFunctor.obj x)))))
      (fun {_ _} _ => by ext _; exact Subsingleton.elim _ _)
  exact isRepresentableWith_of_iso (iso ≪≫ eq) (compositionRepresentableSmooth q (l ≫ r.hom) hq
    ((isRepresentableWith_vcomp_equivalence_hom_iff _ r l).mp hl))


open Pretriangulated
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory

/-- The smooth relative term has no negative cohomology. -/
theorem verticalCompositePullbackGE
    {X B S : StackInGroupoids.{u}}
    {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B} {hS : IsAlgebraicStack S}
    {pG : RelativeDmCotangentPresentation g} {pF : RelativeDmCotangentPresentation (g.vcomp h)}
    (T : StackCotangentTransitivityForComposite g h hX hB hS pG pF)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) h) :
    T.pullback.IsGE 0 := by
  rw [T.pullback_eq]
  let aS := pF.base
  let k := T.chartComparison.baseMap
  let comm := T.chartComparison.baseComm
  let hlift := T.atlasLift
  unfold smoothRelativeCotangentPullbackToDm cechDerivedPullbackToDm
  rw [smoothRelativeCotangentOnCech_eq]
  dsimp only [Functor.comp_obj]
  let D := smoothAtlasSplitPair h hB hS aS pG.base k comm
  let t := smoothAtlasCechMap h hB hS aS pG.base k comm
  obtain ⟨hAug, hΩt⟩ := simplicial_smooth_cotangent_comparison t
    (verticalCechSmooth h hB hS aS pG.base k comm hlift hs)
  obtain ⟨_, hΩp₁⟩ := simplicial_smooth_cotangent_comparison D.p₁
    (smoothAtlasSplitPair_p1_smooth h hB hS aS pG.base k comm hlift)
  let d := presentationCechMap hX hB pG
  let φd := SimplicialSpaceEtaleSite.ringedToposMorphism d
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
  have hPB : ((Sheaf.ringedToposTotalLeftPullback _ _ φd).obj
      (DerivedCategory.Q.obj
        (cechCotangentCochainSplit t D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht))).IsGE 0 :=
    cechCotangentCochainSplit_pullback_isGE_zero_of_flat t D.p₁ D.p₂ D.d D.hd₁ D.hd₂ D.ht φd
      hAug hΩt hΩp₁
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) pG.source hX
  let _ := _root_.Child1 ε
  have := hPB
  exact isGE_unboundedTotalDirectImage_obj ε _ 0

/-- The smooth relative term contributes no kernel in degree minus one. -/
theorem verticalCompositeCotangentMono
    {X B S : StackInGroupoids.{u}}
    {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B} {hS : IsAlgebraicStack S}
    {pG : RelativeDmCotangentPresentation g} {pF : RelativeDmCotangentPresentation (g.vcomp h)}
    (T : StackCotangentTransitivityForComposite g h hX hB hS pG pF)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) h) :
    Mono ((DerivedCategory.homologyFunctor _ (-1)).map
      (relativeDmCotangentChangeBaseMap h _ T.chartComparison hX hB hS)) := by
  have hg := verticalCompositePullbackGE T hs
  let e := ((DerivedCategory.homologyFunctor _ 0).shiftIso (1 : ℤ) (-2) (-1)
    (by decide)).app T.pullback
  have hz : IsZero ((DerivedCategory.homologyFunctor _ (-2)).obj (T.pullback⟦(1 : ℤ)⟧)) :=
    IsZero.of_iso (DerivedCategory.isZero_of_isGE T.pullback 0 (-1) (by decide)) e
  let c := relativeDmCotangentChangeBaseMap h _ T.chartComparison hX hB hS
  let R := Triangle.mk c T.transitivity T.middle
  have ht : R ∈ distTriang _ := by
    apply (rotate_distinguished_triangle R).mpr
    have hd := T.distinguished
    rw [T.boundary_eq] at hd
    exact hd
  exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff R ht (-2) (-1)
    (by decide)).mpr (hz.eq_of_src _ _)

end HodgeAtoms.Stack
