module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.EquivariantConeChartRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_common_extension

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
/-- If a point of a presheaf maps to the scheme point `ξ` of `U0`, then over a common
field spectrum there is a point of the presheaf whose image is the scheme map
classifying `ξ` at every point. -/
theorem pointsYonedaCommonField {U0 : Scheme.{0}} {F : SchemePresheaf.{0}}
    (φ : F ⟶ yoneda.obj U0) {ξ : U0} (y : Points F)
    (hy : Points.map φ y = schemePoint U0 ξ) :
    ∃ (K : Scheme.{0}) (_ : IsSpecOfField K) (x : F.obj (op K)) (s : K ⟶ U0),
      φ.app (op K) x = s ∧ ∀ k : K, s k = ξ := by
  classical
  have hcollapse : ∀ {b c : FieldPoint (yoneda.obj U0)}, Relation.EqvGen Points.Rel b c →
      Points.Rel b c := by
    intro b c h
    induction h with
    | rel x y hxy => exact hxy
    | refl x => exact ⟨x.S, x.isSpecOfField, 𝟙 x.S, 𝟙 x.S, by simp⟩
    | symm x y _ ih =>
      obtain ⟨L, hL, i, j, hij⟩ := ih
      exact ⟨L, hL, j, i, hij.symm⟩
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨L₁, hL₁, i₁, j₁, h1⟩ := ih1
      obtain ⟨L₂, hL₂, i₂, j₂, h2⟩ := ih2
      obtain ⟨k₀, hk₀, ⟨eb⟩⟩ := y.isSpecOfField
      obtain ⟨k₁, hk₁, ⟨eL₁⟩⟩ := hL₁
      obtain ⟨k₂, hk₂, ⟨eL₂⟩⟩ := hL₂
      letI : Field k₀ := hk₀.toField
      letI : Field k₁ := hk₁.toField
      letI : Field k₂ := hk₂.toField
      obtain ⟨L, hLf, _, q₁, q₂, hq⟩ := glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_commonExtension k₀ k₁ k₂
        (eL₁.inv ≫ j₁ ≫ eb.hom) (eL₂.inv ≫ i₂ ≫ eb.hom)
      letI : Field L := hLf
      let K : Scheme.{0} := Spec (CommRingCat.of L)
      have hK : IsSpecOfField K :=
        ⟨CommRingCat.of L, Field.toIsField L, ⟨Iso.refl K⟩⟩
      let p₁ : K ⟶ L₁ := q₁ ≫ eL₁.inv
      let p₂ : K ⟶ L₂ := q₂ ≫ eL₂.inv
      have hp_sq : p₁ ≫ j₁ = p₂ ≫ i₂ := by
        rw [← cancel_mono eb.hom]
        simp only [p₁, p₂, Category.assoc]
        exact hq
      have e1' : i₁ ≫ x.x = j₁ ≫ y.x := h1
      have e2' : i₂ ≫ y.x = j₂ ≫ z.x := h2
      refine ⟨K, hK, p₁ ≫ i₁, p₂ ≫ j₂, ?_⟩
      calc (p₁ ≫ i₁) ≫ x.x = p₁ ≫ (j₁ ≫ y.x) := by rw [Category.assoc, e1']
        _ = (p₂ ≫ i₂) ≫ y.x := by rw [← Category.assoc, hp_sq]
        _ = (p₂ ≫ j₂) ≫ z.x := by rw [Category.assoc, e2', ← Category.assoc]
  obtain ⟨a, rfl⟩ := Points.exists_rep y
  rw [Points.map_mk, schemePoint_eq] at hy
  obtain ⟨K, hK, i, j, hij⟩ := hcollapse (Points.eqvGen_of_mk_eq hy)
  refine ⟨K, hK, F.map i.op a.x, i ≫ φ.app (op a.S) a.x, ?_, ?_⟩
  · rw [NatTrans.naturality_apply]
    rfl
  · intro k
    have hseq : i ≫ φ.app (op a.S) a.x = j ≫ U0.fromSpecResidueField ξ := hij
    calc (i ≫ φ.app (op a.S) a.x) k = U0.fromSpecResidueField ξ (j k) := by
          rw [hseq]; rfl
      _ = ξ := U0.fromSpecResidueField_apply ξ (j k)

set_option cleanup.letToHave false in
/-- A point of a presheaf over a field spectrum lifts through an étale atlas after a
field extension. -/
theorem etaleAtlasLiftFieldPoint {F : SchemePresheaf.{0}} {V : Scheme.{0}}
    {aV : yoneda.obj V ⟶ F} (haV : EtaleAtlas aV) {K : Scheme.{0}} (hK : IsSpecOfField K)
    (x : F.obj (op K)) :
    ∃ (W : Scheme.{0}) (_ : IsSpecOfField W) (i : W ⟶ K) (t : W ⟶ V),
      aV.app (op W) t = F.map i.op x := by
  classical
  have hKne : Nonempty K := by
    obtain ⟨R, hR, ⟨e⟩⟩ := hK
    letI : Field R := hR.toField
    exact ⟨e.inv ⟨⊥, Ideal.isPrime_bot⟩⟩
  obtain ⟨k₁⟩ := hKne
  let g : yoneda.obj K ⟶ F := CategoryTheory.yonedaEquiv.symm x
  let rep := haV.relativelyRepresentable
  obtain ⟨w, hw⟩ := (haV.surjective_snd g).surj k₁
  let W : Scheme.{0} := Spec ((rep.pullback g).residueField w)
  have hW : IsSpecOfField W :=
    ⟨CommRingCat.of ((rep.pullback g).residueField w), Field.toIsField _, ⟨Iso.refl W⟩⟩
  refine ⟨W, hW, (rep.pullback g).fromSpecResidueField w ≫ rep.snd g,
    (rep.pullback g).fromSpecResidueField w ≫ yoneda.preimage (rep.fst g), ?_⟩
  have hfstapp : (rep.fst g).app (op W) ((rep.pullback g).fromSpecResidueField w) =
      (rep.pullback g).fromSpecResidueField w ≫ yoneda.preimage (rep.fst g) := by
    conv_lhs => rw [← yoneda.map_preimage (rep.fst g)]
    rfl
  have h1 : aV.app (op W)
        ((rep.pullback g).fromSpecResidueField w ≫ yoneda.preimage (rep.fst g)) =
      ((rep.fst g ≫ aV).app (op W)) ((rep.pullback g).fromSpecResidueField w) := by
    show aV.app (op W) _ = aV.app (op W) ((rep.fst g).app (op W) _)
    rw [hfstapp]
  rw [h1, rep.w g]
  have h2 : ((yoneda.map (rep.snd g) ≫ g).app (op W))
        ((rep.pullback g).fromSpecResidueField w) =
      g.app (op W) ((rep.pullback g).fromSpecResidueField w ≫ rep.snd g) := rfl
  rw [h2]
  simp [g, CategoryTheory.yonedaEquiv]



end HodgeAtoms.Stack
