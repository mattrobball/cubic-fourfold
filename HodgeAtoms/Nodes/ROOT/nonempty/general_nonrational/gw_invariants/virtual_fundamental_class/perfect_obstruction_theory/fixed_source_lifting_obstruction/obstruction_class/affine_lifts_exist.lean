module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.edge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.local_lift_sheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.local_lifts_exist
import HodgeAtoms.Nodes.«def».stack_layer.points.basic
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)

variable {S T T' Y : Scheme.{u}}
    (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    (b' : T' ⟶ S)
    (q : Y ⟶ S) [Smooth q]
    {X X' : AlgSpace.{u}} (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (square : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))

open scoped Bicategory Pseudofunctor.StrongTrans

/-- The small étale site of an algebraic space has a covering by affine scheme charts. -/
@[blueprint "algebraic_space_affine_etale_chart_cover"]
theorem existsAffineEtaleChartCover (X : AlgSpace.{u}) :
    ∃ V : FormalCoproduct.{u + 1} (Charts X),
      ((Et X).CoversTop V.obj ∧ ∀ k, IsAffine (V.obj k).U) := by
  let P := (ofAlgSpace X).toSchPseudofunctor
  let Aff : Type (u + 1) := { A : Charts X // IsAffine A.U }
  refine ⟨⟨Aff, fun k => k.1⟩, ?_, fun k => k.2⟩
  intro U
  let 𝒰 := U.U.affineCover
  let φ : ∀ i : 𝒰.I₀, AlgSpace.ofScheme.obj (𝒰.X i) ⟶ U.object.V :=
    fun i => AlgSpace.ofScheme.map (𝒰.f i) ≫ U.chart.inv
  have hiso : IsEtaleSpaceHom U.chart.inv := by
    refine isEtaleSpaceHom_of_isPullback _ (fun T t => ?_)
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ U.chart.hom.hom,
      yoneda.map (𝟙 T), ?_, ?_⟩
    · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2 inferInstance
  have hpiece : ∀ i, IsEtaleSpaceHom (AlgSpace.ofScheme.map (𝒰.f i)) := by
    intro i
    refine isEtaleSpaceHom_of_isPullback _ (fun T t => ?_)
    let g : T ⟶ U.U := yoneda.preimage t
    have hg : yoneda.map g = t := yoneda.map_preimage t
    refine ⟨yoneda.obj (pullback (𝒰.f i) g), IsAlgebraicSpace.yoneda_obj _,
        yoneda.map (pullback.fst (𝒰.f i) g),
        yoneda.map (pullback.snd (𝒰.f i) g), ?_, ?_⟩
    · have hp := (IsPullback.of_hasPullback (𝒰.f i) g).map yoneda
      rw [hg, ← AlgSpace.ofScheme_map_hom] at hp
      exact hp
    · exact (holdsViaSome_etale_iff_scheme_etale_component
        (pullback.snd (𝒰.f i) g)).2 inferInstance
  have hφ : ∀ i, IsEtaleSpaceHom (φ i) :=
    fun i => isEtaleSpaceHom_comp _ _ (hpiece i) hiso
  let W : 𝒰.I₀ → Charts X := fun i => {
    object := {
      V := AlgSpace.ofScheme.obj (𝒰.X i)
      v := (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (φ i).hom).vcomp U.object.v
      isEtale := by
        have hrep : IsRepresentableWith (HoldsViaSome @Etale)
            (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (φ i).hom) :=
          (isEtaleSpaceHom_iff (φ i)).1 (hφ i)
        exact compositionRepresentableEtale _ _ hrep U.object.isEtale
    }
    U := 𝒰.X i
    chart := Iso.refl _
  }
  let a : ∀ i, W i ⟶ U := fun i =>
    InducedCategory.homMk (EtaleSiteHom.mk (φ i) (Iso.refl _))
  let R : Presieve U := Presieve.ofArrows W a
  let forget := inducedFunctor (fun A : SchemeChartEtaleObjectData P => A.object)
  have hRimg : R.map forget ∈ etalePrecoverage P U.object := by
    rw [Presieve.map_ofArrows, etalePrecoverage_mem_iff]
    constructor
    · intro Z f hf
      cases hf with
      | mk i =>
        change IsEtaleSpaceHom (φ i)
        exact hφ i
    · intro x
      have hsurj : ∀ (T : Scheme.{u}) (pt : Points (yoneda.obj T)),
          ∃ t : T, schemePoint T t = pt := by
        intro T pt
        refine Points.ind (fun fp => ?_) pt
        obtain ⟨K, hK, ⟨e⟩⟩ := fp.isSpecOfField
        let _ := hK.toField
        let e : fp.S ≅ Spec (CommRingCat.of K) := e
        let s0 : fp.S := e.inv default
        let φs : fp.S ⟶ T := fp.x
        refine ⟨φs s0, Points.sound ⟨Spec (fp.S.residueField s0),
          ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          Spec.map (φs.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
        exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φs s0
      obtain ⟨p, hp⟩ := hsurj U.U (Points.map U.chart.hom.hom x)
      obtain ⟨q, hq⟩ := 𝒰.covers p
      let idx := 𝒰.idx p
      refine ⟨(W idx).object, forget.map (a idx), Presieve.ofArrows.mk idx,
        schemePoint (𝒰.X idx) q, ?_⟩
      change Points.map (φ idx).hom (schemePoint (𝒰.X idx) q) = x
      have hhom : (φ idx).hom = yoneda.map (𝒰.f idx) ≫ U.chart.inv.hom := rfl
      erw [hhom, pointsMap_comp, schemePoint_map, hq, hp, ← pointsMap_comp]
      have hid : U.chart.hom.hom ≫ U.chart.inv.hom = 𝟙 U.object.V.obj := by
        simp
      erw [hid, pointsMap_id]
  have hgen : Sieve.generate R ∈ (Et X) U := by
    unfold schemeObjectSite
    exact Precoverage.generate_mem_toGrothendieck (by
      rw [Precoverage.mem_comap_iff]
      exact hRimg)
  have hle : Sieve.generate R ≤ Sieve.ofObjects (fun k : Aff => k.1) U := by
    rw [Sieve.generate_le_iff]
    intro Z g hg
    cases hg with
    | mk i =>
      exact ⟨⟨W i, inferInstance⟩, ⟨𝟙 (W i)⟩⟩
  exact (Et X).superset_covering hle hgen

include hi square in
/-- On a given affine étale cover, the sheaf of local lifts has sections on every chart. -/
@[blueprint "square_zero_affine_etale_local_lifts_on_cover"]
private theorem squareZeroAffineEtaleLocalLiftsOnCover :
    let b := AlgSpace.ofScheme.map b'
    let p := AlgSpace.ofScheme.map q
    let X₀ : Over (AlgSpace.ofScheme.obj S) :=
      Over.mk (π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    let X₁ : Over (AlgSpace.ofScheme.obj S) := Over.mk (π' ≫ b)
    let f₀ : X₀ ⟶ Over.mk p := Over.homMk f hf
    let j₀ : X₀ ⟶ X₁ := Over.homMk j (by
      change j ≫ π' ≫ b = π ≫ AlgSpace.ofScheme.map (i ≫ b')
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, square.w])
    let hj := squareZeroBaseChange_nilpotent i hi j π π' square
    let L := algebraicSpaceLocalLiftSheaf p f₀ j₀ hj
    ∀ V : FormalCoproduct.{u + 1} (Charts X),
      (Et X).CoversTop V.obj →
      (∀ k, IsAffine (V.obj k).U) →
      Nonempty (∀ k, L.obj.obj (op (V.obj k))) := by
  intro b p X₀ X₁ f₀ j₀ hj L V _hCover hAff
  exact ⟨fun k => Classical.choice
    (HodgeAtoms.localLiftsExistOverScheme q f₀ j₀ hj (V.obj k) (hAff k))⟩

include hi square in
/-- The actual local-lift sheaf admits sections on an affine étale covering. -/
@[blueprint "square_zero_affine_etale_local_lifts_exist"]
theorem existsSquareZeroAffineEtaleLocalLifts :
    let b := AlgSpace.ofScheme.map b'
    let p := AlgSpace.ofScheme.map q
    let X₀ : Over (AlgSpace.ofScheme.obj S) :=
      Over.mk (π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    let X₁ : Over (AlgSpace.ofScheme.obj S) := Over.mk (π' ≫ b)
    let f₀ : X₀ ⟶ Over.mk p := Over.homMk f hf
    let j₀ : X₀ ⟶ X₁ := Over.homMk j (by
      change j ≫ π' ≫ b = π ≫ AlgSpace.ofScheme.map (i ≫ b')
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, square.w])
    let hj := squareZeroBaseChange_nilpotent i hi j π π' square
    let L := algebraicSpaceLocalLiftSheaf p f₀ j₀ hj
    ∃ V : FormalCoproduct.{u + 1} (Charts X),
      ((Et X).CoversTop V.obj ∧ ∀ k, IsAffine (V.obj k).U) ∧
      Nonempty (∀ k, L.obj.obj (op (V.obj k))) := by
  obtain ⟨V, hV⟩ := existsAffineEtaleChartCover X
  rcases hV with ⟨hCover, hAffine⟩
  refine ⟨V, ⟨hCover, hAffine⟩, ?_⟩
  exact squareZeroAffineEtaleLocalLiftsOnCover
    (i := i) (hi := hi) (b' := b') (q := q) (j := j) (π := π) (π' := π')
    (square := square) (f := f) (hf := hf) (V := V) hCover hAffine

end HodgeAtoms.Stack
