module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stack_line_descent_of_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Pulling back a representable smooth surjective morphism of stacks `k : Y ⟶ Z` along a
morphism from a scheme `qU : h_U ⟶ Z` produces a scheme `E`, a smooth surjective morphism
`f : E ⟶ U`, and an object `yE ∈ Y(E)` whose image under `k` is isomorphic to `qU(f)`. -/
theorem exists_smooth_surjective_atlas_pullback {Y Z : StackInGroupoids.{u}}
    (k : StackInGroupoids.Hom Y Z)
    (hks : IsRepresentableWith (HoldsViaSome @Smooth) k)
    (hku : IsRepresentableWith (HoldsViaSome @Surjective) k)
    {U : Scheme.{u}} (qU : StackInGroupoids.Hom (schemeStack U) Z) :
    ∃ (E : Scheme.{u}) (f : E ⟶ U) (_ : Smooth f) (_ : Surjective f)
      (yE : Y.toSchPseudofunctor.obj ⟨op E⟩),
      Nonempty ((k.app ⟨op E⟩).toFunctor.obj yE ≅
        (qU.app ⟨op E⟩).toFunctor.obj (ULift.up (Discrete.mk f))) := by
  obtain ⟨R₁, π₁, hf_smooth⟩ := hks.2.2 U qU
  obtain ⟨R₂, π₂, hf₂_surj⟩ := hku.2.2 U qU
  let E : Scheme.{u} := π₁.U
  let f : E ⟶ U := yoneda.preimage (π₁.a ≫ R₁.toBase)
  let f₂ : π₂.U ⟶ U := yoneda.preimage (π₂.a ≫ R₂.toBase)
  have hf_sm : Smooth f := hf_smooth
  have hf₂_su : Surjective f₂ := hf₂_surj
  -- Show `f` is surjective by lifting `π₂.U` into `R₁.space` and then to `π₁.U`.
  let x₂ : R₂.space.obj (op π₂.U) := π₂.a.app (op π₂.U) (𝟙 π₂.U)
  let c₂ := R₂.objOf x₂
  let pt₁ : R₁.space.obj (op π₂.U) := R₁.pointOf c₂
  let s : yoneda.obj π₂.U ⟶ R₁.space := yonedaEquiv.symm pt₁
  have hf₂_eq : R₂.toBase.app (op π₂.U) x₂ = f₂ := by
    have h : (yoneda.map f₂).app (op π₂.U) (𝟙 π₂.U) = (π₂.a ≫ R₂.toBase).app (op π₂.U) (𝟙 π₂.U) :=
      congrArg (fun φ : yoneda.obj π₂.U ⟶ yoneda.obj U => φ.app (op π₂.U) (𝟙 π₂.U))
        (yoneda.map_preimage (π₂.a ≫ R₂.toBase))
    exact h.symm.trans (Category.id_comp f₂)
  have hsBase : s ≫ R₁.toBase = yoneda.map f₂ := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
    obtain ⟨e⟩ := (R₁.pointOf_eq_iff (c := R₁.objOf pt₁) (d := c₂)).1 (R₁.pointOf_objOf pt₁)
    have h1 : R₁.toBase.app (op π₂.U) pt₁ =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op π₂.U) (R₁.objOf pt₁).snd :=
      R₁.toBase_app (op π₂.U) pt₁
    have h2 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op π₂.U) (R₁.objOf pt₁).snd =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op π₂.U) c₂.snd :=
      Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U) e.hom.snd
    have h3 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op π₂.U) c₂.snd =
        R₂.toBase.app (op π₂.U) x₂ :=
      (R₂.toBase_app (op π₂.U) x₂).symm
    exact h1.trans (h2.trans (h3.trans hf₂_eq))
  obtain ⟨W₀, w₀, v₀, -, hw₀_surj, hv₀⟩ := π₁.exists_etale_surjective_lift s
  have hcomp_eq : v₀ ≫ f = w₀ ≫ f₂ := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp, yoneda.map_preimage, ← Category.assoc, hv₀,
      Category.assoc, hsBase]
  have hf_surj : Surjective f := by
    refine ⟨fun pt => ?_⟩
    obtain ⟨z₂, hz₂⟩ := hf₂_su.surj pt
    obtain ⟨z, hz⟩ := hw₀_surj.surj z₂
    refine ⟨v₀ z, ?_⟩
    have h1 : f (v₀ z) = f₂ (w₀ z) := congrArg (fun m : W₀ ⟶ U => m z) hcomp_eq
    rw [hz, hz₂] at h1
    exact h1
  -- Extract `yE` and the comparison isomorphism over `E`.
  let x₁ : R₁.space.obj (op E) := π₁.a.app (op E) (𝟙 E)
  let c₁ := R₁.objOf x₁
  have hf_eq : R₁.toBase.app (op E) x₁ = f := by
    have h : (yoneda.map f).app (op E) (𝟙 E) = (π₁.a ≫ R₁.toBase).app (op E) (𝟙 E) :=
      congrArg (fun φ : yoneda.obj E ⟶ yoneda.obj U => φ.app (op E) (𝟙 E))
        (yoneda.map_preimage (π₁.a ≫ R₁.toBase))
    exact h.symm.trans (Category.id_comp f)
  have hc₁_snd : c₁.snd = ULift.up (Discrete.mk f) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op E)).injective
    exact (R₁.toBase_app (op E) x₁).symm.trans hf_eq
  exact ⟨E, f, hf_sm, hf_surj, c₁.fst,
    ⟨c₁.iso ≪≫ (qU.app ⟨op E⟩).toFunctor.mapIso (eqToIso hc₁_snd)⟩⟩

/-- Given a representable smooth surjective morphism `k : Y ⟶ Q`, a closed substack `V ⊆ Y`
supported on `k⁻¹(C)`, a closed substack `T_Z ⊆ V` supported on `k⁻¹(Z)` with open complement
`U_V = V \ T_Z`, and an integral closed substack `W ⊆ X` of a test `g : X ⟶ Q` mapping into
`C \ Z`, there exist a reduced scheme `E`, a morphism `eU : h_E ⟶ U_V`, an fppf-covering object
`uObj` of `W` with base `E`, and a vertical arrow in `Q` over `𝟙 E` comparing `gW(uObj)` with
`jQ(eU(𝟙 E))`. -/
theorem exists_reduced_openComplement_lift_of_points {S : Scheme.{u}}
    (Y Q : StackOver S) (k : StackInGroupoids.Hom Y.X Q.X)
    (hks : IsRepresentableWith (HoldsViaSome @Smooth) k)
    (hku : IsRepresentableWith (HoldsViaSome @Surjective) k)
    (V : ClosedSubstack Y.X) (T_Z : ClosedSubstack (V.toStackOver Y).X)
    (C Z : Set (dmFiniteTypeProperStacks.points Q.X))
    (hV : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C)
    (hTZ : ∀ a : StackFieldPoint (V.toStackOver Y).X.toSchPseudofunctor,
      T_Z.objects.prop ⟨op a.S⟩ a.x ↔
        stackPointsMap k (V.pointsMap (show dmFiniteTypeProperStacks.points V.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) ∈ Z)
    (X : StackOver S) (g : StackInGroupoids.Hom X.X Q.X)
    (hg : Set.range (stackPointsMap g) ⊆ C \ Z)
    (W : IntegralClosedSubstack X) :
    let U_V := T_Z.openComplement (V.toStackOver Y)
    let jQ : StackInGroupoids.Hom U_V.1.X Q.X :=
      (U_V.2.left.vcomp (V.inclusionOver Y).left).vcomp k
    let gW : StackInGroupoids.Hom (W.W.toStackOver X).X Q.X :=
      (W.W.inclusionOver X).left.vcomp g
    ∃ (E : Scheme.{u}) (_ : IsReduced E)
      (eU : StackInGroupoids.Hom (schemeStack E) U_V.1.X)
      (uFib : (W.W.toStackOver X).X.toSchPseudofunctor.obj ⟨op E⟩),
      let uObj : (W.W.toStackOver X).X.toSchPseudofunctor.CoGrothendieck := ⟨E, uFib⟩
      (∀ y : (W.W.toStackOver X).X.toSchPseudofunctor.CoGrothendieck,
        ∃ (w : (W.W.toStackOver X).X.toSchPseudofunctor.CoGrothendieck) (p : w ⟶ y) (_ : w ⟶ uObj),
          Flat p.base ∧ LocallyOfFinitePresentation p.base ∧ Surjective p.base) ∧
      ∃ γE : (Pseudofunctor.CoGrothendieck.map gW).obj uObj ⟶
          (Pseudofunctor.CoGrothendieck.map jQ).obj
            ((Pseudofunctor.CoGrothendieck.map eU).obj ⟨E, ULift.up (Discrete.mk (𝟙 E))⟩),
        γE.base = 𝟙 E := by
  intro U_V jQ gW
  obtain ⟨U, pU, hpU_et, hpU_surj⟩ := W.etaleAtlas_exists
  have hU_red : IsReduced U := W.etaleAtlases_reduced U pU hpU_et hpU_surj
  let qU : StackInGroupoids.Hom (schemeStack U) Q.X := pU.vcomp gW
  obtain ⟨E, f, hf_sm, hf_surj, yE, ⟨eIso⟩⟩ :=
    exists_smooth_surjective_atlas_pullback k hks hku qU
  have hE_red : IsReduced E := AlgebraicGeometry.Scheme.Hom.isReduced_of_smooth f
  let eY : StackInGroupoids.Hom (schemeStack E) Y.X := pointTrans Y.X.toSchPseudofunctor E yE
  -- Pointwise comparison: for every `h : T' ⟶ E`, `k(eY(h)) ≅ gW(pU(h ≫ f))` in `Q.X(T')`.
  have hptIso : ∀ (T' : Scheme.{u}) (h : T' ⟶ E),
      Nonempty ((k.app ⟨op T'⟩).toFunctor.obj ((eY.app ⟨op T'⟩).toFunctor.obj ⟨⟨h⟩⟩) ≅
        (qU.app ⟨op T'⟩).toFunctor.obj ⟨⟨h ≫ f⟩⟩) := by
    intro T' h
    let i1 : (k.app ⟨op T'⟩).toFunctor.obj ((eY.app ⟨op T'⟩).toFunctor.obj ⟨⟨h⟩⟩) ≅
        (Q.X.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj ((k.app ⟨op E⟩).toFunctor.obj yE) :=
      (Cat.Hom.toNatIso (k.naturality h.op.toLoc)).app yE
    let i2 : (Q.X.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj ((k.app ⟨op E⟩).toFunctor.obj yE) ≅
        (Q.X.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          ((qU.app ⟨op E⟩).toFunctor.obj ⟨⟨f⟩⟩) :=
      (Q.X.toSchPseudofunctor.map h.op.toLoc).toFunctor.mapIso eIso
    let i3 : (Q.X.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          ((qU.app ⟨op E⟩).toFunctor.obj ⟨⟨f⟩⟩) ≅
        (qU.app ⟨op T'⟩).toFunctor.obj ⟨⟨h ≫ f⟩⟩ :=
      ((Cat.Hom.toNatIso (qU.naturality h.op.toLoc)).app ⟨⟨f⟩⟩).symm
    exact ⟨i1 ≪≫ i2 ≪≫ i3⟩
  -- For any field-valued `h : S' ⟶ E`, the image of `eY(h)` under `k` lands in `C \ Z`.
  have hptMem : ∀ (S' : Scheme.{u}) (hS' : IsSpecOfField S') (h : S' ⟶ E),
      stackPointsMap k (show dmFiniteTypeProperStacks.points Y.X from
        Quot.mk _ ⟨S', hS', (eY.app ⟨op S'⟩).toFunctor.obj ⟨⟨h⟩⟩⟩) ∈ C \ Z := by
    intro S' hS' h
    obtain ⟨θ⟩ := hptIso S' h
    let xX : X.X.toSchPseudofunctor.obj ⟨op S'⟩ :=
      (((W.W.inclusionOver X).left).app ⟨op S'⟩).toFunctor.obj
        ((pU.app ⟨op S'⟩).toFunctor.obj ⟨⟨h ≫ f⟩⟩)
    have hq_eq : (qU.app ⟨op S'⟩).toFunctor.obj ⟨⟨h ≫ f⟩⟩ =
        (g.app ⟨op S'⟩).toFunctor.obj xX := rfl
    have heq_pt :
        stackPointsMap k (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨S', hS', (eY.app ⟨op S'⟩).toFunctor.obj ⟨⟨h⟩⟩⟩) =
        stackPointsMap g (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨S', hS', xX⟩) := by
      rw [stackPointsMap_mk, stackPointsMap_mk]
      exact Quot.sound ⟨S', hS', 𝟙 S', 𝟙 S',
        ⟨((Cat.Hom.toNatIso (Q.X.toSchPseudofunctor.mapId ⟨op S'⟩)).app _) ≪≫
          (θ ≪≫ eqToIso hq_eq) ≪≫
          ((Cat.Hom.toNatIso (Q.X.toSchPseudofunctor.mapId ⟨op S'⟩)).app _).symm⟩⟩
    rw [heq_pt]
    exact hg ⟨_, rfl⟩
  -- Step 1: Since `E` is reduced, `eY` factors through `V`.
  have heY_V : ∀ (T' : LocallyDiscrete Scheme.{u}ᵒᵖ) (t : (schemeStack E).toSchPseudofunctor.obj T'),
      V.objects.prop T' ((eY.app T').toFunctor.obj t) := by
    refine ClosedSubstack.map_mem_of_isReduced_of_fieldPoints eY V ?_
    intro S' hS' t
    rcases t with ⟨⟨h⟩⟩
    exact (hV ⟨S', hS', (eY.app ⟨op S'⟩).toFunctor.obj ⟨⟨h⟩⟩⟩).mpr (hptMem S' hS' h).1
  let eV : StackInGroupoids.Hom (schemeStack E) (V.toStackOver Y).X := V.lift eY heY_V
  -- Step 2: Every field-valued pullback of `eV` avoids `T_Z`, so `eV` factors through `U_V`.
  have heV_U : ∀ (T' : LocallyDiscrete Scheme.{u}ᵒᵖ) (t : (schemeStack E).toSchPseudofunctor.obj T'),
      (T_Z.openComplementObjects (V.toStackOver Y).X).prop T' ((eV.app T').toFunctor.obj t) := by
    intro T' t K _ a hTZmem
    rcases t with ⟨⟨h⟩⟩
    let SK := Spec (CommRingCat.of K)
    have hSK : IsSpecOfField SK := ⟨CommRingCat.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩
    have hIsoV : ((V.toStackOver Y).X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj
          ((eV.app T').toFunctor.obj ⟨⟨h⟩⟩) ≅
        (eV.app ⟨op SK⟩).toFunctor.obj ⟨⟨a ≫ h⟩⟩ :=
      ((Cat.Hom.toNatIso (eV.naturality a.op.toLoc)).app ⟨⟨h⟩⟩).symm
    have : (T_Z.objects.prop ⟨op SK⟩).IsClosedUnderIsomorphisms :=
      T_Z.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    have hTZmem' : T_Z.objects.prop ⟨op SK⟩ ((eV.app ⟨op SK⟩).toFunctor.obj ⟨⟨a ≫ h⟩⟩) :=
      (T_Z.objects.prop ⟨op SK⟩).prop_of_iso hIsoV hTZmem
    have hInZ : stackPointsMap k (V.pointsMap (show dmFiniteTypeProperStacks.points V.toStack from
        Quot.mk _ ⟨SK, hSK, (eV.app ⟨op SK⟩).toFunctor.obj ⟨⟨a ≫ h⟩⟩⟩)) ∈ Z :=
      (hTZ ⟨SK, hSK, (eV.app ⟨op SK⟩).toFunctor.obj ⟨⟨a ≫ h⟩⟩⟩).mp hTZmem'
    have hVpt : V.pointsMap (show dmFiniteTypeProperStacks.points V.toStack from
        Quot.mk _ ⟨SK, hSK, (eV.app ⟨op SK⟩).toFunctor.obj ⟨⟨a ≫ h⟩⟩⟩) =
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨SK, hSK, (eY.app ⟨op SK⟩).toFunctor.obj ⟨⟨a ≫ h⟩⟩⟩) := rfl
    rw [hVpt] at hInZ
    exact (hptMem SK hSK (a ≫ h)).2 hInZ
  let eU : StackInGroupoids.Hom (schemeStack E) U_V.1.X :=
    fullSubstackLift (T_Z.openComplementObjects (V.toStackOver Y).X)
      (T_Z.openComplement_isStack (V.toStackOver Y).X) eV heV_U
  -- Step 3: Build `uObj` on `(W.W.toStackOver X).X` and verify it fppf-covers it.
  let uFib : (W.W.toStackOver X).X.toSchPseudofunctor.obj ⟨op E⟩ :=
    (pU.app ⟨op E⟩).toFunctor.obj ⟨⟨f⟩⟩
  let uObj : (W.W.toStackOver X).X.toSchPseudofunctor.CoGrothendieck := ⟨E, uFib⟩
  have hpU_sm : IsRepresentableWith (HoldsViaSome @Smooth) pU :=
    ⟨hpU_et.1, hpU_et.2.1, fun T' a => by
      obtain ⟨R, π, het⟩ := hpU_et.2.2 T' a
      exact ⟨R, π, inferInstance⟩⟩
  have hcov : ∀ y : (W.W.toStackOver X).X.toSchPseudofunctor.CoGrothendieck,
      ∃ (w : (W.W.toStackOver X).X.toSchPseudofunctor.CoGrothendieck) (p : w ⟶ y) (_ : w ⟶ uObj),
        Flat p.base ∧ LocallyOfFinitePresentation p.base ∧ Surjective p.base := by
    intro y
    obtain ⟨V₁, q₁, hq₁_sm, hq₁_surj, u₁, ⟨e₁⟩⟩ :=
      exists_smooth_surjective_atlas_pullback pU hpU_sm hpU_surj
        (pointTrans W.W.toStack.toSchPseudofunctor y.base y.fiber)
    rcases u₁ with ⟨⟨r₁⟩⟩
    let P := Limits.pullback r₁ f
    let pr₁ : P ⟶ V₁ := Limits.pullback.fst r₁ f
    let pr₂ : P ⟶ E := Limits.pullback.snd r₁ f
    have hpr₁_sm : Smooth pr₁ :=
      MorphismProperty.of_isPullback (P := @Smooth)
        (IsPullback.of_hasPullback r₁ f).flip hf_sm
    have hpr₁_surj : Surjective pr₁ :=
      MorphismProperty.of_isPullback (P := @Surjective)
        (IsPullback.of_hasPullback r₁ f).flip hf_surj
    have hp_sm : Smooth (pr₁ ≫ q₁) := inferInstance
    let w : (W.W.toStackOver X).X.toSchPseudofunctor.CoGrothendieck :=
      ⟨P, (W.W.toStack.toSchPseudofunctor.map (pr₁ ≫ q₁).op.toLoc).toFunctor.obj y.fiber⟩
    let p : w ⟶ y := ⟨pr₁ ≫ q₁, 𝟙 _⟩
    let aFib : w.fiber ⟶ (W.W.toStack.toSchPseudofunctor.map pr₂.op.toLoc).toFunctor.obj uFib :=
      (W.W.toStack.toSchPseudofunctor.mapComp q₁.op.toLoc pr₁.op.toLoc).hom.toNatTrans.app y.fiber ≫
        (W.W.toStack.toSchPseudofunctor.map pr₁.op.toLoc).toFunctor.map e₁.inv ≫
        ((Cat.Hom.toNatIso (pU.naturality pr₁.op.toLoc)).inv.app ⟨⟨r₁⟩⟩) ≫
        (pU.app ⟨op P⟩).toFunctor.map (eqToHom (by
          show (ULift.up (Discrete.mk (pr₁ ≫ r₁)) : (schemeStack U).toSchPseudofunctor.obj ⟨op P⟩) =
            ULift.up (Discrete.mk (pr₂ ≫ f))
          rw [Limits.pullback.condition])) ≫
        ((Cat.Hom.toNatIso (pU.naturality pr₂.op.toLoc)).hom.app ⟨⟨f⟩⟩)
    let a : w ⟶ uObj := ⟨pr₂, aFib⟩
    refine ⟨w, p, a, inferInstance, inferInstance, ?_⟩
    change Surjective (pr₁ ≫ q₁)
    infer_instance
  -- Step 4: Vertical arrow `γE` over `𝟙 E` comparing `gW(uObj)` with `jQ(eU(𝟙 E))`.
  obtain ⟨θE⟩ := hptIso E (𝟙 E)
  have hθE_base : (qU.app ⟨op E⟩).toFunctor.obj ⟨⟨𝟙 E ≫ f⟩⟩ =
      (gW.app ⟨op E⟩).toFunctor.obj uFib := by
    change (qU.app ⟨op E⟩).toFunctor.obj ⟨⟨𝟙 E ≫ f⟩⟩ = (qU.app ⟨op E⟩).toFunctor.obj ⟨⟨f⟩⟩
    rw [Category.id_comp]
  have hjQ_eq : ((Pseudofunctor.CoGrothendieck.map jQ).obj
      ((Pseudofunctor.CoGrothendieck.map eU).obj ⟨E, ULift.up (Discrete.mk (𝟙 E))⟩)).fiber =
      (k.app ⟨op E⟩).toFunctor.obj ((eY.app ⟨op E⟩).toFunctor.obj ⟨⟨𝟙 E⟩⟩) := rfl
  let γE : (Pseudofunctor.CoGrothendieck.map gW).obj uObj ⟶
      (Pseudofunctor.CoGrothendieck.map jQ).obj
        ((Pseudofunctor.CoGrothendieck.map eU).obj ⟨E, ULift.up (Discrete.mk (𝟙 E))⟩) :=
    ⟨𝟙 E, eqToHom hθE_base.symm ≫ θE.inv ≫ eqToHom hjQ_eq.symm ≫
      (Q.X.toSchPseudofunctor.mapId ⟨op E⟩).inv.toNatTrans.app _⟩
  exact ⟨E, hE_red, eU, uFib, hcov, γE, rfl⟩

/-- If a rank-one `StackFiniteLocallyFreeModule` `L` on `Q` admits a natural, `Q`-invariant,
nowhere-vanishing section on the open substack `U_V = V \ T_Z` of `V ⊆ Y` (where `k : Y ⟶ Q` is
representable smooth surjective, `V` is supported on `k⁻¹(C)`, and `T_Z` is supported on
`k⁻¹(Z)`), then for every test `g : X ⟶ Q` with image in `C \ Z` and every integral closed
substack `W ⊆ X`, the pullback of `L` to `W` is trivial on the big fppf site. -/
theorem stackFiniteLocallyFree_pullback_trivial_of_invariant_open_section {S : Scheme.{u}}
    (Y Q : StackOver S) (k : StackInGroupoids.Hom Y.X Q.X)
    (hks : IsRepresentableWith (HoldsViaSome @Smooth) k)
    (hku : IsRepresentableWith (HoldsViaSome @Surjective) k)
    (V : ClosedSubstack Y.X) (T_Z : ClosedSubstack (V.toStackOver Y).X)
    (C Z : Set (dmFiniteTypeProperStacks.points Q.X))
    (hV : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C)
    (hTZ : ∀ a : StackFieldPoint (V.toStackOver Y).X.toSchPseudofunctor,
      T_Z.objects.prop ⟨op a.S⟩ a.x ↔
        stackPointsMap k (V.pointsMap (show dmFiniteTypeProperStacks.points V.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩)) ∈ Z)
    (L : StackFiniteLocallyFreeModule Q.X)
    (hL : ∀ (x : Q.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1) :
    let U_V := T_Z.openComplement (V.toStackOver Y)
    let jQ : StackInGroupoids.Hom U_V.1.X Q.X :=
      (U_V.2.left.vcomp (V.inclusionOver Y).left).vcomp k
    ∀ (s : ∀ u : U_V.1.X.toSchPseudofunctor.CoGrothendieck,
        L.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map jQ).obj u))),
      (∀ {u₁ u₂ : U_V.1.X.toSchPseudofunctor.CoGrothendieck} (b : u₁ ⟶ u₂),
        L.carrier.val.map ((Pseudofunctor.CoGrothendieck.map jQ).map b).op (s u₂) = s u₁) →
      (∀ {u₁ u₂ : U_V.1.X.toSchPseudofunctor.CoGrothendieck}
        (θ : (Pseudofunctor.CoGrothendieck.map jQ).obj u₁ ⟶
          (Pseudofunctor.CoGrothendieck.map jQ).obj u₂)
        (h : u₁.base = u₂.base),
        θ.base = eqToHom h → L.carrier.val.map θ.op (s u₂) = s u₁) →
      (∀ (K : Type u) [Field K]
        (x : U_V.1.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
        s ⟨Spec (CommRingCat.of K), x⟩ ≠ 0) →
    ∀ (X : StackOver S) (g : StackInGroupoids.Hom X.X Q.X),
      Set.range (stackPointsMap g) ⊆ C \ Z →
      ∀ W : IntegralClosedSubstack X,
        Nonempty ((stackFiniteLocallyFree_pullback (W.W.inclusionOver X).left
          (stackFiniteLocallyFree_pullback g L)).carrier ≅
          (stackFiniteLocallyFree_unit (W.W.toStackOver X).X).carrier) := by
  intro U_V jQ s hnat hinv hnz X g hg W
  let Wst : StackInGroupoids.{u} := (W.W.toStackOver X).X
  let gW : StackInGroupoids.Hom Wst Q.X := (W.W.inclusionOver X).left.vcomp g
  obtain ⟨E, -, eU, uFib, hcov, γE, hγE_base⟩ :=
    exists_reduced_openComplement_lift_of_points Y Q k hks hku V T_Z C Z hV hTZ X g hg W
  let uObj : Wst.toSchPseudofunctor.CoGrothendieck := ⟨E, uFib⟩
  let uE : U_V.1.X.toSchPseudofunctor.CoGrothendieck :=
    (Pseudofunctor.CoGrothendieck.map eU).obj ⟨E, ULift.up (Discrete.mk (𝟙 E))⟩
  let LW : StackFiniteLocallyFreeModule Wst := stackFiniteLocallyFree_pullback gW L
  let F : Q.X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type u :=
    L.carrier.val.presheaf ⋙ forget AddCommGrpCat
  have hFcomp : ∀ {x y z : Q.X.toSchPseudofunctor.CoGrothendieck} (a : x ⟶ y) (b : y ⟶ z)
      (v : L.carrier.val.obj (op z)),
      L.carrier.val.map a.op (L.carrier.val.map b.op v) = L.carrier.val.map (a ≫ b).op v :=
    fun a b v => (ConcreteCategory.congr_hom (F.map_comp b.op a.op) v).symm
  have hFid : ∀ {x : Q.X.toSchPseudofunctor.CoGrothendieck} (v : L.carrier.val.obj (op x)),
      L.carrier.val.map (𝟙 x).op v = v :=
    fun v => ConcreteCategory.congr_hom (F.map_id (op _)) v
  let sU : LW.carrier.val.obj (op uObj) := L.carrier.val.map γE.op (s uE)
  -- Helper: any arrow `α : w ⟶ uObj` pulls `sU` back to `L.map δ.op (s u_α)` via a vertical arrow `δ`.
  have hpull_eq : ∀ {w : Wst.toSchPseudofunctor.CoGrothendieck} (α : w ⟶ uObj),
      let uα : U_V.1.X.toSchPseudofunctor.CoGrothendieck :=
        (Pseudofunctor.CoGrothendieck.map eU).obj ⟨w.base, ULift.up (Discrete.mk α.base)⟩
      ∃ δ : (Pseudofunctor.CoGrothendieck.map gW).obj w ⟶
          (Pseudofunctor.CoGrothendieck.map jQ).obj uα,
        δ.base = 𝟙 w.base ∧
        LW.carrier.val.map α.op sU = L.carrier.val.map δ.op (s uα) := by
    intro w α uα
    let bSch : (⟨w.base, ULift.up (Discrete.mk α.base)⟩ :
        (schemeStack E).toSchPseudofunctor.CoGrothendieck) ⟶
        ⟨E, ULift.up (Discrete.mk (𝟙 E))⟩ :=
      ⟨α.base, eqToHom (by
        show ULift.up (Discrete.mk α.base) = ULift.up (Discrete.mk (α.base ≫ 𝟙 E))
        exact congrArg (fun m : w.base ⟶ E => ULift.up (Discrete.mk m))
          (Category.comp_id (α.base : w.base ⟶ E)).symm)⟩
    let bU : uα ⟶ uE := (Pseudofunctor.CoGrothendieck.map eU).map bSch
    have hcomp_base : 𝟙 w.base ≫ ((Pseudofunctor.CoGrothendieck.map jQ).map bU).base =
        ((Pseudofunctor.CoGrothendieck.map gW).map α ≫ γE).base := by
      change 𝟙 w.base ≫ (α.base : w.base ⟶ E) = (α.base : w.base ⟶ E) ≫ γE.base
      rw [hγE_base]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    obtain ⟨δ, hδ_base, hδ_comp⟩ :=
      StackBigFlatSite.factor_over Q.X.toSchPseudofunctor Q.X.isGroupoid
        ((Pseudofunctor.CoGrothendieck.map gW).map α ≫ γE)
        ((Pseudofunctor.CoGrothendieck.map jQ).map bU) (𝟙 w.base) hcomp_base
    refine ⟨δ, hδ_base, ?_⟩
    change L.carrier.val.map ((Pseudofunctor.CoGrothendieck.map gW).map α).op
        (L.carrier.val.map γE.op (s uE)) = _
    rw [hFcomp, ← hδ_comp, ← hFcomp, hnat bU]
  -- Overlap compatibility of `sU` on `Wst`.
  have hcompat : ∀ (w : Wst.toSchPseudofunctor.CoGrothendieck) (a₁ a₂ : w ⟶ uObj),
      LW.carrier.val.map a₁.op sU = LW.carrier.val.map a₂.op sU := by
    intro w a₁ a₂
    obtain ⟨δ₁, hδ₁_base, h1⟩ := hpull_eq a₁
    obtain ⟨δ₂, hδ₂_base, h2⟩ := hpull_eq a₂
    obtain ⟨δ₁_inv, hδ₁_inv_base, hδ₁_inv_comp⟩ :=
      StackBigFlatSite.factor_over Q.X.toSchPseudofunctor Q.X.isGroupoid
        (𝟙 ((Pseudofunctor.CoGrothendieck.map jQ).obj
          ((Pseudofunctor.CoGrothendieck.map eU).obj ⟨w.base, ULift.up (Discrete.mk a₁.base)⟩)))
        δ₁ (𝟙 w.base) (by
          change 𝟙 w.base ≫ δ₁.base = 𝟙 w.base
          rw [hδ₁_base]
          exact Category.id_comp (𝟙 w.base))
    have hδ₁_right : δ₁ ≫ δ₁_inv = 𝟙 ((Pseudofunctor.CoGrothendieck.map gW).obj w) := by
      obtain ⟨δ₁', -, hδ₁'_comp⟩ :=
        StackBigFlatSite.factor_over Q.X.toSchPseudofunctor Q.X.isGroupoid
          (𝟙 ((Pseudofunctor.CoGrothendieck.map gW).obj w))
          δ₁_inv (𝟙 w.base) (by
            change 𝟙 w.base ≫ δ₁_inv.base = 𝟙 w.base
            rw [hδ₁_inv_base]
            exact Category.id_comp (𝟙 w.base))
      have heq : δ₁' = δ₁ := by
        calc δ₁' = δ₁' ≫ 𝟙 _ := (Category.comp_id _).symm
          _ = δ₁' ≫ (δ₁_inv ≫ δ₁) := by rw [hδ₁_inv_comp]
          _ = (δ₁' ≫ δ₁_inv) ≫ δ₁ := (Category.assoc _ _ _).symm
          _ = 𝟙 _ ≫ δ₁ := by rw [hδ₁'_comp]
          _ = δ₁ := Category.id_comp _
      rw [← heq]
      exact hδ₁'_comp
    let ψ := δ₁_inv ≫ δ₂
    have hψ_base : ψ.base = eqToHom (rfl : w.base = w.base) := by
      change δ₁_inv.base ≫ δ₂.base = 𝟙 w.base
      rw [hδ₁_inv_base, hδ₂_base]
      exact Category.id_comp (𝟙 w.base)
    have hδ₁_ψ : δ₁ ≫ ψ = δ₂ := by
      dsimp only [ψ]
      rw [← Category.assoc, hδ₁_right, Category.id_comp]
    rw [h1, h2, ← hδ₁_ψ, ← hFcomp, hinv ψ rfl hψ_base]
  -- Nonvanishing of `sU` at all field-valued points of `E`.
  have hnz_U : ∀ (K : Type u) [Field K] (fK : Spec (CommRingCat.of K) ⟶ uObj.base),
      LW.carrier.val.map
        (Quiver.Hom.op (⟨fK, 𝟙 _⟩ : (⟨Spec (CommRingCat.of K),
          (Wst.toSchPseudofunctor.map fK.op.toLoc).toFunctor.obj uObj.fiber⟩ :
            Wst.toSchPseudofunctor.CoGrothendieck) ⟶ uObj)) sU ≠ 0 := by
    intro K _ fK hzero
    let wK : Wst.toSchPseudofunctor.CoGrothendieck :=
      ⟨Spec (CommRingCat.of K),
        (Wst.toSchPseudofunctor.map fK.op.toLoc).toFunctor.obj uObj.fiber⟩
    let jK : wK ⟶ uObj := ⟨fK, 𝟙 _⟩
    let uK : U_V.1.X.toSchPseudofunctor.CoGrothendieck :=
      (Pseudofunctor.CoGrothendieck.map eU).obj ⟨Spec (CommRingCat.of K), ULift.up (Discrete.mk fK)⟩
    obtain ⟨δK, hδK_base, hKeq⟩ := hpull_eq jK
    obtain ⟨δK_inv, -, hδK_inv_comp⟩ :=
      StackBigFlatSite.factor_over Q.X.toSchPseudofunctor Q.X.isGroupoid
        (𝟙 ((Pseudofunctor.CoGrothendieck.map jQ).obj uK))
        δK (𝟙 (Spec (CommRingCat.of K))) (by
          change 𝟙 (Spec (CommRingCat.of K)) ≫ δK.base = 𝟙 (Spec (CommRingCat.of K))
          rw [hδK_base]
          exact Category.id_comp (𝟙 (Spec (CommRingCat.of K))))
    have h0 : L.carrier.val.map δK.op (s uK) = 0 := hKeq.symm.trans hzero
    have h1 : s uK = 0 := by
      rw [← hFid (s uK), ← hδK_inv_comp, ← hFcomp δK_inv δK (s uK), h0]
      exact map_zero (L.carrier.val.presheaf.map δK_inv.op).hom
    exact hnz K ((eU.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj ⟨⟨fK⟩⟩) h1
  -- Conclude by fppf descent and pullback composition isomorphism.
  have hLW_rank : ∀ (x : Wst.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (LW.pullback x).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank gW L 1 hL
  obtain ⟨eW⟩ :=
    stackFiniteLocallyFree_iso_unit_of_fppf_cover_section LW hLW_rank uObj hcov sU hcompat hnz_U
  let eComp := stackFiniteLocallyFree_pullbackCompIso (W := Wst) (Z := X.X) (Y := Q.X)
    (W.W.inclusionOver X).left g L
  exact ⟨eComp ≪≫ eW⟩

end HodgeAtoms.Stack
