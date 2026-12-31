module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.rotate_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.descended_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.identity_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.middle_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cech_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack
universe u
attribute [local instance] _root_.Child1
local notation "Ringed" a:arg => SimplicialSpaceEtaleSite.ringedToposMorphism a
  (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

set_option backward.isDefEq.respectTransparency true in
/-- On the common source atlas the immersion arrow is the direct image
of a change of base compatible with the ambient square. -/
theorem chartImmersion_descended
    {X X' S : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford X') (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    (A : RelativeDmCotangentPresentation f) (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (e : g ≫ f ≅ f') (B : RelativeDmCotangentPresentation f')
    (P : RelativeDmCotangentPresentationMap A B g (𝟙 S.toSchPseudofunctor)
      (e ≪≫ (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := S.toSchPseudofunctor) f').symm))
    (hB : B.base = A.base) (hp : P.baseMap = eqToHom (congrArg SmoothAtlas.U hB))
    (cov : ∃ (r : (schemeStack B.source.U).toSchPseudofunctor ⟶
        (twoFibreProductStack g A.source.map).toSchPseudofunctor)
      (ex : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g A.source.map ≅ B.source.map)
      (es : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g A.source.map ≅
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.sourceMap)),
      Bicategory.whiskerRightIso ex g ≪≫ P.sourceComm.symm =
        Bicategory.associator r (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g A.source.map) g ≪≫
          Bicategory.whiskerLeftIso r (twoFibreProductComm.{u, u + 1} g A.source.map) ≪≫
            (Bicategory.associator r (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g A.source.map) A.source.map).symm ≪≫
              Bicategory.whiskerRightIso es A.source.map ∧
      IsRepresentableWith (HoldsViaSome @Etale) r ∧
      IsRepresentableWith (HoldsViaSome @Surjective) r) :
    let u : (SchemeMap (𝟙 A.base.U) :
        (schemeStack A.base.U).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id A.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj A.base.U)
    let ep := Bicategory.whiskerRightIso u A.base.map ≪≫
      (Bicategory.leftUnitor (a := (schemeStack A.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) A.base.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack A.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) A.base.map).symm
    let J : RelativeDmCotangentPresentation (X := X') (S := X)
        g := ⟨A.source, B.source, P.sourceMap, P.sourceComm, cov⟩
    HEq P.baseComm ep →
    let idS := 𝟙 S.toSchPseudofunctor
    let idU := 𝟙 X'.toSchPseudofunctor
    let idX := 𝟙 X.toSchPseudofunctor
    let hId := stackIdentity_isRepresentable S
    let hIU := stackIdentity_isRepresentable X'
    let hIX := stackIdentity_isRepresentable X
    let q := relativeCechSquareSourceMap hS hS idS idS hId hId idS idS
      ((ρ_ idS) ≪≫ (λ_ idS).symm) A.base B.base P.baseMap P.baseComm
    let t := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX hId hIX
      f f ((ρ_ f) ≪≫ (λ_ f).symm) A.base A.source A.chartMap A.chartComm
    let d := relativeCechSquareSourceMap hX.isAlgebraicStack hU.isAlgebraicStack idX idU hIX hIU
      g g ((ρ_ g) ≪≫ (λ_ g).symm) A.source B.source P.sourceMap P.sourceComm
    let s := relativeCechSquareSourceMap hS hU.isAlgebraicStack idS idU hId hIU
      f' f' ((ρ_ f') ≪≫ (λ_ f').symm) B.base B.source B.chartMap B.chartComm
    let ε := relativeCotangentAugmentation hU.isAlgebraicStack idU hIU B.source hU
    let H := P.totalSquares hX hU hS hS
    let m := RingedToposMorphism.squareBaseRingMap (Ringed t) (Ringed s)
      (Ringed q) (Ringed d) H.1.choose_spec.choose
    let b := (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f') ≪≫ e.symm
    letI := cechSiteHasDerivedCategory (representedSmoothCech X' hU.isAlgebraicStack B.source)
    ∃ (z : (ringedInverseImage (Ringed s).geometric).obj
        (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech S hS B.base)) ⟶
        (ringedInverseImage (Ringed d).geometric).obj
        (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech X hX.isAlgebraicStack A.source)))
      (hz : z ≫ (Ringed d).structureMap = (Ringed s).structureMap),
      m.val ≫ z = (ringedInverseImage (Ringed d).geometric).map (Ringed t).structureMap ∧
      HEq ((dmDerivedPullbackIdentityIso X' hU).inv.app (B.cotangentObject hU hS) ≫
        (RelativeDmCotangentDescent hU hU hS hX.isAlgebraicStack f' g idU f b B J).val)
          ((unboundedTotalDirectImage ε).map
            (cotangentIdentityChange (Ringed s).structureMap (Ringed d).structureMap z hz)) := by
  rcases B with ⟨base, src, y, c, cover⟩
  change base = A.base at hB
  subst base
  let B : RelativeDmCotangentPresentation f' := ⟨A.base, src, y, c, cover⟩
  intro u ep J he idS idU idX hId hIU hIX q t d s ε H m b
  let := cechSiteHasDerivedCategory (representedSmoothCech X' hU.isAlgebraicStack B.source)
  obtain ⟨⟨r₁,r₂,r₃,r₄,r₅,r₆⟩,hr₁,hr₂,hr₃,hr₄⟩ :=
    chartRotate_presentation A g e B P rfl hp cov he
  change r₁ = 𝟙 _ at hr₁
  subst r₁
  have h₂ : r₂ = A.chartMap := eq_of_heq hr₂
  subst r₂
  have h₄ : r₄ = A.chartComm := eq_of_heq hr₄
  subst r₄
  let R : RelativeDmCotangentPresentationMap B J idU f b := ⟨𝟙 _, A.chartMap, r₃, A.chartComm, r₅, r₆⟩
  obtain ⟨⟨k₁,k₂,k₃,k₄,k₅,k₆⟩,hk₁,hk₂,hk₃,hk₄⟩ := chartIdentity_presentation B
  change k₁ = 𝟙 _ at hk₁
  change k₂ = 𝟙 _ at hk₂
  subst k₁
  subst k₂
  have h₃ : k₃ = r₃ := eq_of_heq (hk₃.trans hr₃.symm)
  subst k₃
  let b₀ := (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f') ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').symm
  let D : RelativeDmCotangentPresentationMap B B idU idS b₀ := ⟨𝟙 _, 𝟙 _, r₃, k₄, k₅, k₆⟩
  let p := relativeCechSquareSourceMap hU.isAlgebraicStack hU.isAlgebraicStack idU idU hIU hIU
    idU idU ((ρ_ idU) ≪≫ (λ_ idU).symm) B.source B.source (𝟙 _) r₃
  let q₀ := relativeCechSquareSourceMap hS hS idS idS hId hId
    idS idS ((ρ_ idS) ≪≫ (λ_ idS).symm) B.base B.base (𝟙 _) k₄
  have hp' : p = 𝟙 _ := eq_of_heq (relativeCechSquareSourceMap_identityAtlas
    hU.isAlgebraicStack hIU B.source B.source rfl _ rfl r₃ hr₃).1
  have hq₀ : q₀ = 𝟙 _ := eq_of_heq (relativeCechSquareSourceMap_identityAtlas
    hS hId B.base B.base rfl (𝟙 _) rfl k₄ hk₄).1
  have hq : q = 𝟙 _ := eq_of_heq (relativeCechSquareSourceMap_identityAtlas
    hS hId A.base B.base rfl P.baseMap hp P.baseComm he).1
  have hi := isIso_structureMap_identityAtlas hS hId B.base B.base rfl (𝟙 _) rfl k₄ hk₄
  let H₀ := D.totalSquares hU hU hS hS
  let H' := R.totalSquares hU hU hS hX.isAlgebraicStack
  have hp₁ : d = p ≫ d := by rw [hp', Category.id_comp]
  have hp₂ : q = q₀ ≫ q := by rw [hq₀, Category.id_comp]
  have hp₃ : t = t ≫ q := by rw [hq, Category.comp_id]
  have hs := chartMiddle_ring t d s q p q₀ t hp₁ hp₂ hp₃
    (by with_reducible_and_instances exact H.1.choose)
    (by with_reducible_and_instances exact H₀.1.choose)
    (by with_reducible_and_instances exact H'.1.choose)
  have hδ := hs (by with_reducible_and_instances exact H.1.choose_spec.choose)
    (by with_reducible_and_instances exact H₀.1.choose_spec.choose)
    (by with_reducible_and_instances exact H'.1.choose_spec.choose)
  have hβ := hδ (by with_reducible_and_instances exact H.1.choose_spec.choose_spec)
    (by with_reducible_and_instances exact H₀.1.choose_spec.choose_spec)
    (by with_reducible_and_instances exact H'.1.choose_spec.choose_spec)
    (by with_reducible_and_instances exact hi)
  obtain ⟨z, hz, hz₁, hz₂⟩ := hβ
  refine ⟨z, hz, hz₁, ?_⟩
  have hR := (relativeDmCotangent_pasting hU hU hU hS hX.isAlgebraicStack hX.isAlgebraicStack
    idU f idU idX b ((λ_ g) ≪≫ (ρ_ g).symm) B J J).2.2 R
  have hD := (relativeDmCotangent_pasting hU hU hU hS hS hS idU idS idU idS b₀ b₀ B B B).2.2 D
  have hid := dmCotangentIdentitySquareIso_self hU hS f' B
  change (dmDerivedPullbackIdentityIso X' hU).inv.app (B.cotangentObject hU hS) ≫
      (RelativeDmCotangentDescent hU hU hS hS f' f' idU idS b₀ B B).val = _ at hid
  rw [hD, RelativeDmCotangentPresentationMap.cotangentMap_def] at hid
  rw [hR, RelativeDmCotangentPresentationMap.cotangentMap_def]
  dsimp only [RelativeDmCotangentPresentation.cotangentObject,
    relativeCotangentDescentObject.ofRingedTopos, dmStackDerivedPullback, CategoryTheory.Functor.id_obj] at hid ⊢
  have hs₀ := chartDescended_change ε (inducedEtaleRingedToposMorphism idU hU hU)
    (Ringed p) (Ringed q₀) (Ringed t) (Ringed s) (Ringed d)
  have hs₁ := hs₀ (by with_reducible_and_instances exact H₀.2.choose_spec.choose_spec.choose)
  have hs₂ := hs₁ (by with_reducible_and_instances exact H₀.1.choose_spec.choose)
    (by with_reducible_and_instances exact H'.1.choose_spec.choose)
  have hres := hs₂ (by with_reducible_and_instances exact z) (by with_reducible_and_instances exact hz) (by with_reducible_and_instances exact hz₂)
  have hres' := hres
    (by exact (dmDerivedPullbackIdentityIso X' hU).inv.app
              ((unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{u+1} (Ringed s))))
    (by with_reducible_and_instances exact hid)
  dsimp only [ringedToposCotangentComplex] at hres' ⊢
  with_reducible_and_instances exact heq_of_eq hres'

end HodgeAtoms.Stack
