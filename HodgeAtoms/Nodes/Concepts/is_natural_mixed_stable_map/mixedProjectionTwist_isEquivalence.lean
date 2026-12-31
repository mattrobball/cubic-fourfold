module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses

import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_comparison
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.gluing_field
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.orbit_algebraic
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.unit_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.field_lift
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.gluing_orbit
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.proper_unit_algebraic

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension Opposite CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))


/-- Constancy on one-parameter orbits in a mixed stable map fibre, in arbitrary rank. -/
theorem mixedNaturalUnit_orbit_constant
    (Y : SmoothProjectiveComplexVariety) (G : Grp (Over S)) (hG : IsSplitTorusOver G)
    [ModObj G.X Y.over] {m : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin m)) ⟶ G)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) m v d) :
    let R := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin m))
    let M := stableMapEquivariantChowStack Y G hG n β ρ
    let q := stackActionQuotientForget R M.stack M.action
    let D := (a.mixed q).X.toSchPseudofunctor
    ∀ (z : ∀ V : Scheme.{0}, D.obj ⟨op V⟩ → Γ(V, ⊤)ˣ)
      (_ : ∀ V {x y : D.obj ⟨op V⟩}, (x ⟶ y) → z V x = z V y)
      (_ : ∀ {V U : Scheme.{0}} (k : V ⟶ U) (x : D.obj ⟨op U⟩),
        z V ((D.map k.op.toLoc).toFunctor.obj x) = Units.map k.appTop.hom.toMonoidHom (z U x))
      (K : Type) [Field K],
      let B := Spec (CommRingCat.of K)
      ∀ (x : D.obj ⟨op B⟩)
        (r : ∀ V : Scheme.{0}, (V ⟶ B) → Γ(V, ⊤)ˣ → D.obj ⟨op V⟩),
        (∀ V b u, (r V b u).snd.down.as = b ≫ x.snd.down.as) →
        (∀ {W V : Scheme.{0}} (k : W ⟶ V) (b : V ⟶ B) (u : Γ(V, ⊤)ˣ),
          z W (r W (k ≫ b) (Units.map k.appTop.hom.toMonoidHom u)) =
            Units.map k.appTop.hom.toMonoidHom (z V (r V b u))) →
        ∀ t, z B (r B (𝟙 B) t) = z B (r B (𝟙 B) 1) := by
  intro R M q D z hz hk K inst B x r hs hn t
  let P := a.pair.torsorObject
  obtain ⟨L, hL, i, w, hw, hinj⟩ := Stack.exists_torsor_field_lift_unit_test P.π.left K x.snd.down.as
  let MR := stableMapDMRealization Y n β
  have hclosed : dmFiniteTypeProperStacks.IsUniversallyClosedStack MR :=
    (stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2.2.2
  let U₁ := P.E
  obtain ⟨k, trivialMap, hunit, ht⟩ := stackActionQuotient_unit_isTwoCartesian R M.stack M.action
  obtain ⟨Λ⟩ := torsor_classifyingMap_total_iso R a.pair.torsorObject
    a.classifying.left a.classifies trivialMap ht
  have hE := (stackTwoFibreProductCartesianCell q.left a.classifying.left).1
  have hL := (stackTwoFibreProductCartesianCell
    (StackOver.twoFibreProductSnd q a.classifying).left
    (schemeStackMap a.pair.torsorObject.π.left)).1
  have hR := (stackTwoFibreProductCartesianCell MR.toBase (schemeStackMap U₁.hom)).1
  have hL' := isTwoCartesian_of_iso_bottom Λ (isTwoCartesian_paste_left hE hL rfl rfl)
  have hR' := isTwoCartesian_paste_left hunit hR rfl rfl
  obtain ⟨E, he, ⟨j, _⟩, -⟩ := exists_apex_equivalence_both_edges hL' hR'
  obtain ⟨g, hg, hp, hv⟩ := Stack.naturalUnit_trivialized_fibre MR P.E.hom P.π.left w
    (StackOver.twoFibreProductSnd q a.classifying).left E he j z hz hk
  obtain ⟨f, hf, hval⟩ := Stack.properStack_unit_algebraic_of_fieldPoint MR hclosed L
    (w ≫ P.E.hom) g hg hp
  let G (V : Scheme.{0}) (b : V ⟶ Spec (CommRingCat.of L)) (u : Γ(V, ⊤)ˣ) :=
    z V (r V (b ≫ i) u)
  have nat : ∀ {V W : Scheme.{0}} (k : W ⟶ V) (b : V ⟶ Spec (CommRingCat.of L))
      (u : Γ(V, ⊤)ˣ), G W (k ≫ b) (Units.map k.appTop.hom.toMonoidHom u) =
        Units.map k.appTop.hom.toMonoidHom (G V b u) := by
    intro V W k b u
    unfold G
    rw [Category.assoc, hn]
  have hconst (u) : G _ (𝟙 _) u = G _ (𝟙 _) 1 := by
    refine unitOrbit_algebraic_constant L G nat ⟨f, hf, ?_⟩ u
    intro F hF l v
    let b := Spec.map (CommRingCat.ofHom l)
    obtain ⟨y, hy, hy'⟩ := hv _ (r _ (b ≫ i) v) b (by
      change (r _ (b ≫ i) v).snd.down.as = _
      rw [hs, hw]
      exact Category.assoc b i x.snd.down.as)
    unfold G
    rw [← hy']
    exact hval F l y hy
  apply hinj
  rw [← hn, ← hn, Category.comp_id, map_one]
  simpa only [G, Category.id_comp] using hconst (Units.map i.appTop.hom.toMonoidHom t)

/-- An endomorphism of the separated finite type DM mixed stack of genus-zero stable maps to a smooth projective target for a rank-one stable good pair that preserves the base projection and preserves the action quotient projection up to isomorphism is a fibrewise equivalence. -/
theorem mixedProjectionTwist_isEquivalence
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hT : IsSplitTorusOver T) {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d) :
    let M := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let q := stackActionQuotientForget T M.stack M.action
    let bm := (StackOver.twoFibreProductSnd q a.classifying).left
    ∀ (_ : IsSeparatedDMFiniteType (a.mixed q)) (τ : StackOver.Hom (a.mixed q) (a.mixed q)),
      τ.left.vcomp bm = bm →
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (a.mixed q).X.toSchPseudofunctor)
          (G := (stackActionQuotient T M.stack M.action).X.toSchPseudofunctor))
          (τ.left.vcomp (a.toQuotient q).left) (a.toQuotient q).left) →
      τ.left.IsFiberwiseEquiv := by
  intro M q bm _ τ hb hq
  rw [EdidinGrahamStablePair.toQuotient_def] at hq
  obtain ⟨i₁⟩ := hq
  apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr
  intro U
  refine Stack.isEquivalence_of_gluing_field hT q.left a.classifying.left τ.left i₁
    (eqToIso hb) ?_ U
  intro z hz hk K inst x e
  obtain ⟨r, hs, hn, h1, t, hendpoint⟩ := Stack.gluing_orbit_natural hT q.left a.classifying.left
    z hz hk _ x e
  rw [← hendpoint, ← h1]
  refine mixedNaturalUnit_orbit_constant Y T hT (𝟙 T) n β a z hz hk K x r ?_ hn t
  intro V b u
  rw [hs]
  rfl

end HodgeAtoms
