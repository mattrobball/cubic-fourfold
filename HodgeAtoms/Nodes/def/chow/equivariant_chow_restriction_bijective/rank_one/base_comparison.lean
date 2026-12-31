module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.classifying_comparison
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.power_pair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.smooth_finite
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.torsor_map_finite
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.standard
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_smooth
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry.Spaces
open MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))

/-- The total space of the torsor of a stable pair is separated, of finite type and smooth over
the base field. -/
theorem stablePair_total_geometry {v d : ℤ} (c : EdidinGrahamStablePair (K := ℂ) 1 v d) :
    IsSeparated c.pair.torsorObject.E.hom ∧ LocallyOfFiniteType c.pair.torsorObject.E.hom ∧
      QuasiCompact c.pair.torsorObject.E.hom ∧ Smooth c.pair.torsorObject.E.hom := by
  letI := c.pair.action
  let ε : c.pair.torsorObject.E ⟶
      Over.mk (AffineSpace (ULift (Fin c.pair.dimension)) S ↘ S) := c.pair.openTorsor.eps
  have hε : IsOpenImmersion ε.left := c.pair.isOpen
  have hA : SmoothOfRelativeDimension c.pair.dimension
      (AffineSpace (ULift (Fin c.pair.dimension)) S ↘ S) :=
    AffineSpace.smoothOfRelativeDimension_fin _
  have hN : IsLocallyNoetherian (AffineSpace (ULift (Fin c.pair.dimension)) S) :=
    LocallyOfFiniteType.isLocallyNoetherian (AffineSpace (ULift (Fin c.pair.dimension)) S ↘ S)
  have h : ε.left ≫ (AffineSpace (ULift (Fin c.pair.dimension)) S ↘ S) =
    c.pair.torsorObject.E.hom := Over.w ε
  rw [← h]
  have hq : QuasiCompact ε.left :=
    @instQuasiCompactOfIsLocallyNoetherianOfIsOpenImmersion _ _ hN ε.left hε
  have hq' : QuasiCompact (AffineSpace (ULift (Fin c.pair.dimension)) S ↘ S) := inferInstance
  exact ⟨inferInstance, inferInstance, MorphismProperty.comp_mem @QuasiCompact _ _ hq hq',
    inferInstance⟩

/-- A scheme smooth over a field that is the image of an irreducible scheme is integral. -/
theorem isIntegral_of_smooth_of_surjective {X Y : Scheme.{0}} (s : Y ⟶ S) [Smooth s]
    [IsIntegral X] (f : X ⟶ Y) [Surjective f] : IsIntegral Y := by
  have hr : IsReduced Y := isReduced_of_smooth s
  have hi : IrreducibleSpace Y := f.surjective.irreducibleSpace f.continuous
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

/-- For an isogeny `b` of the one-dimensional torus and a standard stable pair `a` of positive
level, the classifying map of `a` followed by the endomorphism `m` of the classifying stack given
by `b` is the classifying map of another stable pair `c` of the same level and dimension
preceded by a finite
locally free map `g`. The torsor of `a` maps to the pullback along `g` of the torsor of `c` by a
finite locally free map over the base of `a`. -/
theorem exists_rankOne_base_comparison (b : T ⟶ T) (hb : TauCeti.GroupScheme.IsIsogeny b)
    (m : StackOver.Hom BT BT)
    (hm : ∀ (X : AffineEquivariantDMStack ℂ 1)
      (c : X.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
        (stackActionQuotientSliceStack T X.stack X.action).val).action),
      IsTorsorQuotientCoconeEvaluationId T X.stack
        (stackActionQuotientSliceStack T X.stack X.action) X.action c (𝟙 _) →
      IsTwoCartesian (stackActionQuotientChangeGroupMap T b X.stack X.action c).left
        (stackActionQuotientForget T X.stack (X.action.restrictGroup (yonedaGrp.map b))).left
        (stackActionQuotientForget T X.stack X.action).left m.left)
    (s : ℕ) (v d v' d' : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ)) (hc' : d' - v' < ((s + 1 : ℕ) : ℤ)) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    ∃ (c : EdidinGrahamStablePair (K := ℂ) 1 v' d') (g : a.pair.quotient ⟶ c.pair.quotient)
      (r : a.pair.torsorObject.E.left ⟶ pullback g.left c.pair.torsorObject.π.left),
      c.codim = s + 1 ∧ c.pair.dimension = a.pair.dimension ∧
      Nonempty (@Iso ((schemeStack a.pair.quotient.left).toSchPseudofunctor ⟶
          (BT).X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
        (a.classifying.left.vcomp m.left) ((schemeStackMap g.left).vcomp c.classifying.left)) ∧
      (IsFinite g.left ∧ Flat g.left ∧
        ∃ n : ℕ, 0 < n ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank g.left n) ∧
      r ≫ pullback.fst g.left c.pair.torsorObject.π.left = a.pair.torsorObject.π.left ∧
      (IsFinite r ∧ Flat r ∧ ∃ n : ℕ, 0 < n ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank r n) := by
  intro a
  letI actU := a.pair.torsorObject.act
  obtain ⟨c, i, g₀, hcod, hdim, hi, -, hif, his⟩ := exists_rankOnePowerPair b hb s v d v' d' hc hc'
  letI actV := c.pair.torsorObject.act
  have torU : IsFppfGTorsor (G := (T).X) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
  have torV : IsFppfGTorsor (G := (T).X) c.pair.torsorObject.π := c.pair.torsorObject.isTorsor
  have hG : Smooth (T).X.hom := splitTorus_smooth 1
  obtain ⟨hU1, hU2, hU3, hU4⟩ := stablePair_total_geometry a
  obtain ⟨hV1, hV2, hV3, hV4⟩ := stablePair_total_geometry c
  obtain ⟨hB1, hB2, hB3⟩ := standardPairBaseGeometry 1 s v d hc
  have hBi : IsIntegral a.pair.quotient.left := hB1
  have hBp : IsProper a.pair.quotient.hom := hB3.isProper
  have hBs : Smooth a.pair.quotient.hom :=
    (pair_quotient_smoothOfRelativeDimension (k := ℂ) (r := 1) a).smooth
  have hCs : Smooth c.pair.quotient.hom :=
    (pair_quotient_smoothOfRelativeDimension (k := ℂ) (r := 1) c).smooth
  have hCsep : IsSeparated c.pair.quotient.hom := c.pair.separated
  obtain ⟨g, i', σ, τ, hi', hg, hiso⟩ := exists_classifying_comparison b m hm
    a.pair.torsorObject c.pair.torsorObject i hi a.classifying c.classifying
    a.classifies c.classifies
  have hif' : IsFinite i'.left := by rw [hi']; infer_instance
  have his' : Surjective i'.left := by rw [hi']; infer_instance
  obtain ⟨hgf, hgs⟩ := torsorMap_base_finite (r := 1) a.pair.torsorObject.π
    c.pair.torsorObject.π i' g hg
  obtain ⟨r, hr1, -, hrf, hrs⟩ := torsorMap_toPullback_finite (r := 1) a.pair.torsorObject.π
    c.pair.torsorObject.π i' g hg
  have hCi : IsIntegral c.pair.quotient.left :=
    isIntegral_of_smooth_of_surjective c.pair.quotient.hom g.left
  have hπs : Surjective a.pair.torsorObject.π.left := IsFppfGTorsor.isSurjective (G := (T).X)
  have hUi : IsIntegral a.pair.torsorObject.E.left := by
    obtain ⟨u, -⟩ := a.pair.torsorObject.π.left.surjective (genericPoint a.pair.quotient.left)
    have : Nonempty a.pair.torsorObject.E.left := ⟨u⟩
    letI := a.pair.action
    let ε : a.pair.torsorObject.E ⟶
        Over.mk (AffineSpace (ULift (Fin a.pair.dimension)) S ↘ S) := a.pair.openTorsor.eps
    have hε : IsOpenImmersion ε.left := a.pair.isOpen
    have hA : IsIntegral (AffineSpace (ULift (Fin a.pair.dimension)) S) := inferInstance
    exact @isIntegral_of_isOpenImmersion _ _ ε.left hε hA ‹_›
  have hρ : Smooth c.pair.torsorObject.π.left := fppfTorsor_smooth (G := (T).X) _
  have hPi : IsIntegral (pullback g.left c.pair.torsorObject.π.left) :=
    isIntegral_of_smooth_of_surjective
      (pullback.fst g.left c.pair.torsorObject.π.left ≫ a.pair.quotient.hom) r
  exact ⟨c, g, r, hcod, hdim, hiso, ⟨hgf, finiteLocallyFree_of_finite_surjective
    a.pair.quotient.hom c.pair.quotient.hom g.left⟩, hr1, hrf,
    finiteLocallyFree_of_finite_surjective a.pair.torsorObject.E.hom
      (pullback.fst g.left c.pair.torsorObject.π.left ≫ a.pair.quotient.hom) r⟩

end HodgeAtoms.Stack
