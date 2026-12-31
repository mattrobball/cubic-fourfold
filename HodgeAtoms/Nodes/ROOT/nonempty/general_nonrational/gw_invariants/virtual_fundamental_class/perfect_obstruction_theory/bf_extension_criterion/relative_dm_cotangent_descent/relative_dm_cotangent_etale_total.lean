module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicial_cotangent_base_change_of_levelwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_target_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.alg_space_cotangent_base_change_smooth_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale_total.relative_dm_cotangent_etale_level_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

@[expose] public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace RelativeDmCotangentPresentationMap

/-- For a representable étale map `g : Y → X` of Deligne–Mumford stacks, with
`X` and `Y` Deligne–Mumford and `S` an algebraic stack, and `f : X → S`, the
composite `f ∘ g : Y → S` (in Lean, `g.vcomp f`) is a map over which every
compatible presentation square lifting the source map `g`, the identity on
`S`, and the inverse right unitor cell has invertible cotangent base-change
map on the total étale sites. -/
@[blueprint "relative_dm_cotangent_etale_total"]
theorem totalBaseChangeIsIso_of_etale
    {X Y S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hS : IsAlgebraicStack S) (f : StackInGroupoids.Hom X S)
    (g : StackInGroupoids.Hom Y X) (_ : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) g)
    {A : RelativeDmCotangentPresentation f} {B : RelativeDmCotangentPresentation (g.vcomp f)}
    (P : RelativeDmCotangentPresentationMap A B g (𝟙 S.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := Y.toSchPseudofunctor) (b := S.toSchPseudofunctor)
        (g.vcomp f)).symm) :
    P.TotalBaseChangeIsIso hX hY hS hS := by
  let diagram (Z : StackInGroupoids.{u}) (hZ : IsAlgebraicStack Z)
      (att : SmoothAtlas Z.toSchPseudofunctor) :
      SemiSimplexCategoryᵒᵖ ⥤ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
    let idZ : Z.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := 𝟙 _
    let models := relativeCechAlgebraicSpaceModels hZ idZ (stackIdentity_isRepresentable Z) att
    strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) idZ att.map)
      (fun n => (models n).1.1) (fun n => (models n).1.2)
  let R₁ := TauCeti.SheafOfModules.ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (diagram X hX.isAlgebraicStack A.source))
  let M₁ := SheafOfModules.{u + 1} R₁
  let _ := derivedSheafLocallySmall R₁
  let _ : HasDerivedCategory.{u + 1} M₁ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₁ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₁))
  let R₂ := TauCeti.SheafOfModules.ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (diagram Y hY.isAlgebraicStack B.source))
  let M₂ := SheafOfModules.{u + 1} R₂
  let _ := derivedSheafLocallySmall R₂
  let _ : HasDerivedCategory.{u + 1} M₂ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₂ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₂))
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable X
  let hIdY := stackIdentity_isRepresentable Y
  let hIdS := stackIdentity_isRepresentable S
  let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
  let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (𝟙 S.toSchPseudofunctor)).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (𝟙 S.toSchPseudofunctor)).symm
  let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
  let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g.vcomp f)).symm
  let p := relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack
    idX idY hIdX hIdY g g cellX A.source B.source P.sourceMap P.sourceComm
  let q := relativeCechSquareSourceMap hS hS idS idS hIdS hIdS
    (𝟙 S.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) cellS
    A.base B.base P.baseMap P.baseComm
  let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
    hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
  let d' := relativeCechSquareSourceMap hS hY.isAlgebraicStack idS idY
    hIdS hIdY (g.vcomp f) (g.vcomp f) cellF' B.base B.source B.chartMap B.chartComm
  have hw : p ≫ d = d' ≫ q := by
    rcases (P.totalSquares hX hY hS hS).1 with ⟨w, _⟩
    exact w
  unfold HodgeAtoms.Stack.RelativeDmCotangentPresentationMap.TotalBaseChangeIsIso
  dsimp only
  refine simplicialCotangentBaseChange_isIso_of_levelwise d d' p q hw _ ?_ ?_
  · exact (CategoryTheory.conjugateIsoEquiv _ _).apply_symm_apply _
  · intro n _ _
    dsimp only
    obtain ⟨θ, β, hβ, hθ⟩ :=
      simplicialSpaceEtaleDegreeSquareCoherence d d' p q hw n
    obtain ⟨δn, hδn⟩ :=
      simplicialSpaceEtaleDegreeRingedSquareIso d d' p q hw n θ
    refine ⟨δn, θ, β, hβ, hθ, hδn, ?_⟩
    have hwn : p.app n ≫ d.app n = d'.app n ≫ q.app n :=
      congrArg (fun m => m.app n) hw
    obtain ⟨hπ, r, hr, hrSnd⟩ :=
      relativeDmCotangentPresentation_cechLevel_etale hX hS A n
    have hπ' : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
        (relativeCechSourceAugmentation hS idS hIdS B.base n) :=
      relativeDmCotangentPresentation_cechTarget_smooth hS B.base n
    have hcell := relativeCechSquareSourceAugmentationCell hS hS idS idS hIdS hIdS
      (𝟙 S.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) cellS
      A.base B.base P.baseMap P.baseComm n
    have hq : Nonempty (HodgeAtoms.Stack.ofPresheafHom (q.app n).hom ≫
        relativeCechSourceAugmentation hS idS hIdS A.base n ≅
        relativeCechSourceAugmentation hS idS hIdS B.base n) :=
      ⟨hcell.trans (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) _)⟩
    have hlift := relativeDmCotangentEtale_level_etale hX hY hS ‹_› P n hwn
    refine algSpaceCotangentBaseChange_isIso_of_smoothBase_etaleSource hX hS
      (d.app n) (d'.app n) (p.app n) (q.app n) hwn
      (relativeCechSourceAugmentation hS idS hIdS A.base n)
      (relativeCechSourceAugmentation hS idS hIdS B.base n)
      hπ hπ' hq r hr hrSnd hlift δn ?_
    intro A₁
    obtain ⟨β₂, hβ₂, hα₂⟩ := etaleRingedToposTwoCellIso_toGeometricIso
      (algebraicSpace_isDeligneMumford _) (algebraicSpace_isDeligneMumford _)
      (CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun k => k.hom) hwn))
    have hβeq : β = β₂ := by
      apply Iso.ext
      apply NatTrans.ext
      funext V
      ext W s
      exact (hβ V W.unop s).trans (hβ₂ V W.unop s).symm
    have hαhom : θ.toGeometricIso.alpha.hom.app A₁ =
        (etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford _)
          (algebraicSpace_isDeligneMumford _)
          (CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
            (congrArg (fun k => k.hom) hwn))).toGeometricIso.alpha.hom.app A₁ := by
      have h2 : (etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford _)
            (algebraicSpace_isDeligneMumford _)
            (CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
              (congrArg (fun k => k.hom) hwn))).toGeometricIso.alpha =
          Functor.isoWhiskerLeft _ (uliftYoneda.{u + 1}.lan.mapIso β₂) := by
        rw [hα₂]
        exact (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections _).1
      rw [hθ, h2, hβeq]
      congr
    rw [hδn A₁, hαhom]
    congr

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
