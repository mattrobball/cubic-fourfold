module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.smoothing_target.fibre_degree
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.artinian_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.domain_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.stable_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.degree_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.marked_map_pull_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.map_lift
import StacksFrontier.Deformation.Artin.Obstruction.NaiveVersalityOpenRestriction

/-! # Lifting maps from a given marked curve to projective space over small extensions -/

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open MarkedCurveSections
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (StackInGroupoids.toSchPseudofunctor A).obj ⟨op S⟩

/-- Let `C' ⟶ Spec A'` be a prestable curve of genus zero with marked points, `C` its restriction
along a small extension `Spec A ⟶ Spec A'`, and `ξ` a stable map of class `β` from `C` to a variety
isomorphic to projective space. Then `ξ` is the restriction of a stable map of class `β` from
`C'`. -/
theorem exists_stableMap_on_curve_lift (Y : SmoothProjectiveComplexVariety) (r : ℕ)
    (hY : Nonempty (Y.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (r + 1)) (Spec (CommRingCat.of ℂ))))) (n : ℕ) (β : H₂(Y))
    {A' A : CommRingCat.{0}} (φ : A' ⟶ A) (hφ : Stacks.InfinitesimalLifting.IsSmallExtension φ)
    (b : Spec A' ⟶ Spec (.of ℂ)) (P : PointedPrestableFamily (Spec A') n)
    (hP : GenusZero P.toBase) (ξ : MarkedMapObject Y.structureMap (Spec.map φ ≫ b) n)
    (hξ : (degreeStableMapProperty Y n β).prop ⟨op (Over.mk (Spec.map φ ≫ b))⟩ ξ)
    (p : ξ.of.obj.curve.total ⟶ P.total)
    (hp : IsPullback p ξ.of.obj.curve.toBase P.toBase (Spec.map φ))
    (hm : ∀ i, ξ.of.obj.curve.marking i ≫ p = Spec.map φ ≫ P.marking i) :
    ∃ (μ : P.total ⟶ Y.scheme) (η : MarkedMapObject Y.structureMap b n),
      η.of.obj.curve = P ∧ HEq (η.of.obj.map ≫ pullback.fst Y.structureMap b) μ ∧
      (degreeStableMapProperty Y n β).prop ⟨op (Over.mk b)⟩ η ∧
      p ≫ μ = ξ.of.obj.map ≫ pullback.fst Y.structureMap (Spec.map φ ≫ b) := by
  obtain ⟨a⟩ := hY
  let c : Y.over ≅ (standardProjectiveO1 r).1 :=
    a ≪≫ (Over.isoMk (standardProjectiveComparison r)
      ((Iso.eq_inv_comp _).mp (standardProjectiveComparison_inv_toBase r).symm)).symm
  have hsurj : Surjective (Spec.map φ) := by
    have h1 : IsLocalRing A' := hφ.1
    have h2 : IsLocalRing A := hφ.2.1
    have h3 : IsArtinianRing A' := hφ.2.2.1
    exact ⟨fun y => ⟨IsLocalRing.closedPoint A,
      Stacks.Deformation.Artin.subsingleton_spec_of_isArtinianRing A' _ _⟩⟩
  let ν : ξ.of.obj.curve.total ⟶ Y.scheme :=
    ξ.of.obj.map ≫ pullback.fst Y.structureMap (Spec.map φ ≫ b)
  have hν : ν ≫ Y.structureMap = ξ.of.obj.curve.toBase ≫ Spec.map φ ≫ b := by
    calc ν ≫ Y.structureMap
        = ξ.of.obj.map ≫ (pullback.fst Y.structureMap (Spec.map φ ≫ b) ≫ Y.structureMap) :=
          Category.assoc _ _ _
      _ = ξ.of.obj.map ≫ (pullback.snd Y.structureMap (Spec.map φ ≫ b) ≫ (Spec.map φ ≫ b)) := by
          rw [pullback.condition]
      _ = (ξ.of.obj.map ≫ pullback.snd Y.structureMap (Spec.map φ ≫ b)) ≫ (Spec.map φ ≫ b) :=
          (Category.assoc _ _ _).symm
      _ = ξ.of.obj.curve.toBase ≫ Spec.map φ ≫ b :=
          congrArg (· ≫ (Spec.map φ ≫ b)) ξ.of.obj.w
  obtain ⟨μ₀, hμ₀, hμ₀b⟩ := exists_standardProjective_lift_of_smallExtension r φ hφ hP hp b
    (ν ≫ c.hom.left) (by rw [Category.assoc, Over.w c.hom]; exact hν)
  let μ : P.total ⟶ Y.scheme := μ₀ ≫ c.inv.left
  have hμ : p ≫ μ = ν := by
    change p ≫ μ₀ ≫ c.inv.left = ν
    rw [reassoc_of% hμ₀, ← Over.comp_left, Iso.hom_inv_id]
    exact Category.comp_id ν
  have hμb : μ ≫ Y.structureMap = P.toBase ≫ b := by
    change (μ₀ ≫ c.inv.left) ≫ Y.structureMap = _
    rw [Category.assoc]
    exact (congrArg (μ₀ ≫ ·) (Over.w c.inv)).trans hμ₀b
  let η : MarkedMapObject Y.structureMap b n :=
    ⟨⟨{ curve := P
        map := pullback.lift μ P.toBase hμb
        w := pullback.lift_snd μ P.toBase hμb }, hP⟩⟩
  have hημ : η.of.obj.map ≫ pullback.fst Y.structureMap b = μ := pullback.lift_fst _ _ _
  let g : Over.mk (Spec.map φ ≫ b) ⟶ Over.mk b := Over.homMk (Spec.map φ)
  obtain ⟨e, -, -⟩ := HodgeAtoms.HilbertGraph.exists_markedMapPull_iso Y.structureMap n g η ξ p hp
    hm (by exact (congrArg (p ≫ ·) hημ).trans hμ)
  have : Surjective g.left := hsurj
  have := degreeStableMapProperty_closedUnderIso Y n β ⟨op (Over.mk (Spec.map φ ≫ b))⟩
  refine ⟨μ, η, rfl, heq_of_eq hημ, degreeStableMapProperty_of_surjective Y n β g η
    (((degreeStableMapProperty Y n β).prop _).prop_of_iso e.symm hξ), hμ⟩

namespace PrestableTheory.CurveModel

variable {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
  {T : PrestableTheory Y n β} (m : T.CurveModel)

/-- Let `d` be an object of the stack of prestable curves over an Artinian local ring `A'`, `d₀` its
restriction along a small extension `Spec A ⟶ Spec A'`, and `u` a map from the curve of `d₀` to a
variety isomorphic to projective space which comes from a stable map. Then `u` extends to a map from
the curve of `d` which comes from a stable map. -/
theorem exists_realized_lift (r : ℕ)
    (hY : Nonempty (Y.over ≅
      Over.mk (ProjectiveSpace.toBase (Fin (r + 1)) (Spec (CommRingCat.of ℂ)))))
    {A' A : CommRingCat.{0}} (φ : A' ⟶ A) (hφ : Stacks.InfinitesimalLifting.IsSmallExtension φ)
    (hk : ∀ [IsLocalRing A'], IsAlgClosed (IsLocalRing.ResidueField A'))
    (d : ob(T.B,Spec A')) (d₀ : ob(T.B,Spec A))
    (κ : CoGrothendieck.mk (Spec A) d₀ ⟶ CoGrothendieck.mk (Spec A') d) (hκ : κ.base = Spec.map φ)
    (u : (m.family d₀).space.left.obj ⟶ yoneda.obj Y.scheme) (hu : m.realizesDomainMap d₀ u) :
    ∃ v : (m.family d).space.left.obj ⟶ yoneda.obj Y.scheme, m.realizesDomainMap d v ∧
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map m.b).map κ) ≫ v = u := by
  have hA' : IsLocalRing A' := hφ.1
  have hA : IsArtinianRing A' := hφ.2.2.1
  have := hk
  obtain ⟨P, e, hP, heb, hem⟩ := MarkedCurveFamily.exists_model_of_artinian (m.family d)
    ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op (Spec A')⟩)).obj
      ((ap(m.b,Spec A')).obj d)).property
  have hbase : ((ap(T.theory.b,Spec A)).obj d₀).down.as =
      Spec.map φ ≫ ((ap(T.theory.b,Spec A')).obj d).down.as := by
    rw [← hκ]
    exact Discrete.eq_of_hom ((CoGrothendieck.map T.theory.b).map κ).fiber
  rw [m.realizesDomainMap_iff, hbase] at hu
  obtain ⟨ξ, hξ, hmap⟩ := hu
  rw [isMapOnFamily_iff] at hmap
  obtain ⟨e₀, he₀b, he₀m, he₀u⟩ := hmap
  obtain ⟨hK, hKm⟩ := HodgeAtoms.markedCurveTotalMap_cartesian ((CoGrothendieck.map m.b).map κ)
  let K := HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map m.b).map κ)
  let p : ξ.of.obj.curve.total ⟶ P.total := yoneda.preimage (e₀.hom ≫ K ≫ e.inv)
  have hpy : yoneda.map p = e₀.hom ≫ K ≫ e.inv := yoneda.map_preimage _
  have hH : IsPullback (yoneda.map p) (yoneda.map ξ.of.obj.curve.toBase) (yoneda.map P.toBase)
      (yoneda.map (Spec.map φ)) := by
    refine IsPullback.of_iso hK e₀.symm e.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · rw [hpy]
      exact (Iso.inv_hom_id_assoc e₀ _).symm
    · rw [← he₀b]
      exact (Category.comp_id _).trans (Iso.inv_hom_id_assoc e₀ _).symm
    · rw [← heb]
      exact (Category.comp_id _).trans (Iso.inv_hom_id_assoc e _).symm
    · rw [← hκ]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hp : IsPullback p ξ.of.obj.curve.toBase P.toBase (Spec.map φ) := by
    refine IsPullback.of_map yoneda (yoneda.map_injective ?_) hH
    rw [yoneda.map_comp, yoneda.map_comp]
    exact hH.w
  have hm (i : Fin n) : ξ.of.obj.curve.marking i ≫ p = Spec.map φ ≫ P.marking i := by
    apply yoneda.map_injective
    have h1 : ((m.family d₀).marking i).hom ≫ K =
        yoneda.map (Spec.map φ) ≫ ((m.family d).marking i).hom := by
      rw [← hκ]
      exact hKm i
    have h2 : yoneda.map (P.marking i) = ((m.family d).marking i).hom ≫ e.inv := by
      rw [← hem i]
      exact ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) e.hom_inv_id).trans (Category.comp_id _))).symm
    rw [yoneda.map_comp, yoneda.map_comp, hpy, h2]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ K ≫ e.inv) (he₀m i)).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.inv) h1)).trans (Category.assoc _ _ _)
  obtain ⟨μ, η, hη, hημ, hηd, hμ⟩ := exists_stableMap_on_curve_lift Y r hY n β φ hφ _ P hP ξ hξ p hp hm
  subst hη
  refine ⟨e.inv ≫ yoneda.map μ, (m.realizesDomainMap_iff d _).mpr ⟨η, hηd, ?_⟩, ?_⟩
  · rw [isMapOnFamily_iff]
    refine ⟨e, heb, hem, ?_⟩
    rw [Iso.hom_inv_id_assoc]
    exact congrArg yoneda.map (eq_of_heq hημ).symm
  · rw [← cancel_epi e₀.hom]
    refine Eq.trans ?_ he₀u.symm
    have h1 := congrArg yoneda.map hμ
    rw [yoneda.map_comp, hpy] at h1
    refine Eq.trans ?_ h1
    simp only [Category.assoc]
    rfl

end PrestableTheory.CurveModel
end HodgeAtoms.Stack
