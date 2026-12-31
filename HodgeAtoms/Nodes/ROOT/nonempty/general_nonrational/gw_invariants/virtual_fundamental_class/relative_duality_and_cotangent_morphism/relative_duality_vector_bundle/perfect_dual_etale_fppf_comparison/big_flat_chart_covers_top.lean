module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Limits
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import Mathlib.CategoryTheory.Sites.Equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_site_top_fppf_char
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.pointTrans_schemeStackMap_modification

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The evaluated scheme charts cover the final sheaf on the big fppf site. -/
@[blueprint "big_flat_chart_covers_top"]
theorem bigFlatChartCoversTop
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    K.CoversTop q.obj := by
  intro K q Y
  let e : Pseudofunctor.CoGrothendieck F ≌ AsSmall.{1} (Pseudofunctor.CoGrothendieck F) :=
    AsSmall.equiv
  have hK : K = e.inverse.inducedTopology site.siteTopology := rfl
  rw [hK]
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense (G := e.inverse)]
  have hEq : (Sieve.ofObjects q.obj Y).functorPushforward e.inverse =
      Sieve.ofObjects (schemeChartToBigFlat F).obj (e.inverse.obj Y) := by
    ext Z f
    rw [Sieve.mem_functorPushforward_inverse (e := e)]
    simp only [Sieve.mem_ofObjects_iff]
    constructor
    · rintro ⟨i, ⟨g⟩⟩
      exact ⟨i, ⟨g.down⟩⟩
    · rintro ⟨i, ⟨g⟩⟩
      exact ⟨i, ⟨e.functor.map g⟩⟩
  rw [hEq]
  set Y0 := e.inverse.obj Y
  rw [bigFlatSmallSiteTopFppfChar F hF site]
  -- Each point of the base lies on an étale arrow out of a chart domain.
  have hpt (x : Y0.base.left) :
      ∃ (V : Scheme.{0}) (v : V ⟶ Y0.base.left),
        Etale v ∧ x ∈ Set.range v ∧
        (Sieve.ofObjects (schemeChartToBigFlat F).obj Y0).functorPushforward
          (Pseudofunctor.CoGrothendieck.forget F)
          (Over.homMk (U := Over.mk (v ≫ Y0.base.hom)) (V := Y0.base) v
            (Over.mk_hom _).symm) := by
    obtain ⟨U, p, hpEt, hpSurj⟩ := _hDM.exists_etale_atlas
    let W := (StackOver.ofSlice F hF hStk).X
    let Tsch : Scheme.{0} := Y0.base.left
    let s : Tsch ⟶ S := Y0.base.hom
    have hs : Y0.base = Over.mk s := rfl
    let β : (totalProj F).Fiber Tsch := SliceExtension.mk s Y0.fiber
    let t : StackInGroupoids.Hom (schemeStack Tsch) W :=
      pointTrans W.toSchPseudofunctor Tsch β
    obtain ⟨V, v, u, _, hvEt, hx, ⟨hiso⟩⟩ :=
      exists_affine_etale_lift_through_atlas p hpEt hpSurj t x
    refine ⟨V, v, hvEt, hx, ?_⟩
    let fOver : Over.mk (v ≫ s) ⟶ Y0.base := Over.homMk v (Over.mk_hom _).symm
    let Z := Pseudofunctor.CoGrothendieck.domainCartesianLift Y0.fiber fOver
    let gLift : Z ⟶ Y0 := Pseudofunctor.CoGrothendieck.cartesianLift Y0.fiber fOver
    have hmem : (Sieve.ofObjects (schemeChartToBigFlat F).obj Y0) gLift := by
      let A : SchemeChartEtaleObjectData (sliceExtension F) :=
        { object :=
          { V := AlgSpace.ofScheme.obj U
            v := show (ofAlgSpace (AlgSpace.ofScheme.obj U)).toSchPseudofunctor ⟶
                (sliceExtension F) from p
            isEtale := hpEt }
          U := U
          chart := Iso.refl _ }
      let Q := (schemeChartToBigFlat F).obj A
      let βv := (t.app ⟨op V⟩).toFunctor.obj (ULift.up (Discrete.mk v))
      let βu := (p.app ⟨op V⟩).toFunctor.obj (ULift.up (Discrete.mk u))
      let modt := Classical.choice (pointTrans_schemeStackMap_modification Tsch V v t)
      let modp := Classical.choice (pointTrans_schemeStackMap_modification U V u p)
      let ηt := pointTrans W.toSchPseudofunctor V βv
      let ρt := (HodgeAtoms.schemeStackMap v).vcomp t
      let ηp := pointTrans W.toSchPseudofunctor V βu
      let ρp := (HodgeAtoms.schemeStackMap u).vcomp p
      let : Category (Pseudofunctor.StrongTrans (schemeStack V).toSchPseudofunctor
          W.toSchPseudofunctor) :=
        Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor)
      have : IsGroupoid (Pseudofunctor.StrongTrans (schemeStack V).toSchPseudofunctor
          W.toSchPseudofunctor) :=
        CategoryTheory.Pseudofunctor.isGroupoid_hom
          (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor)
      let ht : ηt ⟶ ρt := ⟨modt⟩
      let hp : ηp ⟶ ρp := ⟨modp⟩
      let et := asIso ht
      let ep := asIso hp
      let eComp := et ≪≫ hiso ≪≫ ep.symm
      let ev := Pseudofunctor.yonedaEvaluation W.toSchPseudofunctor V
      let eSrc := (Pseudofunctor.yonedaCounitIso W.toSchPseudofunctor V).app βv
      let eTgt := (Pseudofunctor.yonedaCounitIso W.toSchPseudofunctor V).app βu
      let eEval := Functor.mapIso ev eComp
      let eFib : βv ≅ βu := eSrc.symm ≪≫ eEval ≪≫ eTgt
      have hβv : βv.1 = Z := rfl
      let idU := ULift.up (Discrete.mk (𝟙 U))
      let βId := (p.app ⟨op U⟩).toFunctor.obj idU
      have hQ : βId.1 = Q := rfl
      let natAt := (p.naturality u.op.toLoc).hom.toNatTrans.app idU
      let gU := SliceExtension.g (F := F) βId
      let fU : Over.mk (u ≫ gU) ⟶ Over.mk gU := Over.homMk u rfl
      let xU := (SliceExtension.base_eq (F := F) βId).symm ▸ βId.1.fiber
      let cLift := Pseudofunctor.CoGrothendieck.cartesianLift xU fU
      have hCod : (⟨Over.mk gU, xU⟩ : Pseudofunctor.CoGrothendieck F) = βId.1 := by
        simpa [SliceExtension.mk] using
          congrArg Subtype.val (SliceExtension.mk_eta (F := F) βId)
      exact ⟨A, ⟨eqToHom hβv.symm ≫ eFib.hom.1 ≫ natAt.1 ≫ cLift ≫
        eqToHom (hCod.trans hQ)⟩⟩
    refine ⟨Z, gLift, 𝟙 Z.base, hmem, ?_⟩
    rw [Category.id_comp]
    rfl
  let Vx (x : Y0.base.left) : Scheme.{0} := (hpt x).choose
  let vx (x : Y0.base.left) : Vx x ⟶ Y0.base.left := (hpt x).choose_spec.choose
  have hvx (x : Y0.base.left) :
      Etale (vx x) ∧ x ∈ Set.range (vx x) ∧
        (Sieve.ofObjects (schemeChartToBigFlat F).obj Y0).functorPushforward
          (Pseudofunctor.CoGrothendieck.forget F)
          (Over.homMk (U := Over.mk (vx x ≫ Y0.base.hom)) (V := Y0.base) (vx x)
            (Over.mk_hom _).symm) :=
    (hpt x).choose_spec.choose_spec
  let big := (Sieve.ofObjects (schemeChartToBigFlat F).obj Y0).functorPushforward
    (Pseudofunctor.CoGrothendieck.forget F)
  rw [Scheme.fppfTopology.mem_over_iff, Sieve.overEquiv_apply]
  refine (Scheme.fppfTopology).superset_covering
    (S := Sieve.ofArrows Vx vx) (R := Sieve.functorPushforward (Over.forget S) big) ?_ ?_
  · intro Z φ hφ
    rw [Sieve.mem_ofArrows_iff] at hφ
    obtain ⟨x, a, rfl⟩ := hφ
    have hgen : (Sieve.functorPushforward (Over.forget S) big) (vx x) := by
      refine ⟨Over.mk (vx x ≫ Y0.base.hom),
        Over.homMk (vx x) (Over.mk_hom _).symm, 𝟙 (Vx x), (hvx x).2.2, ?_⟩
      simp [Over.homMk_left, Category.id_comp]
    exact (Sieve.functorPushforward (Over.forget S) big).downward_closed hgen a
  · rw [Sieve.ofArrows]
    refine Precoverage.generate_mem_toGrothendieck ?_
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨?_, ?_⟩
    · intro x
      exact ⟨x, (hvx x).2.1⟩
    · intro x
      have hE := (Etale.iff_flat_and_formallyUnramified).mp (hvx x).1
      exact ⟨hE.1, hE.2.2⟩

end HodgeAtoms.Stack
