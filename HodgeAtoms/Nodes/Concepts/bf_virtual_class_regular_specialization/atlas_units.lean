module

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_units
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_local_lift
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- For an étale atlas of a separated DM stack of finite type, the only
descent condition on residue units is invariance on field-valued overlaps. -/
theorem regularSpecialization_atlasUnits {K : Type} [Field K]
    (X : StackOver (Spec (.of K))) (hX : IsSeparatedDMFiniteType X)
    (ξ : StackPoints X.X) {U : Scheme.{0}} [IsLocallyNoetherian U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t) :
    let E := {x : U | StackPoints.ofScheme t x = ξ}
    let A := {a : (T : Scheme.{0}) × X.X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ z : a.1, StackPoints.ofObj a.2 z = ξ}
    let obj := fun {T : Scheme.{0}} (g : T ⟶ U) => (t.app (.mk (op T))).toFunctor.obj
      (show ULift.{1} (Discrete (T ⟶ U)) from ⟨⟨g⟩⟩)
    ∀ s : ∀ x : E, (U.residueField x.val)ˣ,
      let w := fun x : E => (Scheme.ΓSpecIso (U.residueField x.val)).inv (s x).val
      (∀ (L : Type) [Field L] (x y : E) (i : Spec (.of L) ⟶ Spec (U.residueField x.val))
        (j : Spec (.of L) ⟶ Spec (U.residueField y.val)),
        Nonempty (obj (i ≫ U.fromSpecResidueField x.val) ≅ obj (j ≫ U.fromSpecResidueField y.val)) →
        i.appTop (w x) = j.appTop (w y)) →
      ∃ f : (functionField X.X ξ)ˣ, ∀ (a : A) (x : E) (j : a.val.1 ⟶ Spec (U.residueField x.val)),
        Nonempty (obj (j ≫ U.fromSpecResidueField x.val) ≅ a.val.2) →
          f.val.1 a = j.appTop (w x) := by
  classical
  let F := X.X.toSchPseudofunctor
  let M := (t.app (.mk (op U))).toFunctor.obj
    (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  have he : {x : U | StackPoints.ofScheme t x = ξ} = {x : U | StackPoints.ofObj M x = ξ} := by
    ext x
    exact iff_of_eq (congrArg (· = ξ) (StackPoints.ofScheme_eq_ofObj t x))
  rw [he]
  intro E A obj s w hs
  have ho {T : Scheme.{0}} (g : T ⟶ U) : Nonempty
      (obj g ≅ (F.map g.op.toLoc).toFunctor.obj M) := by
    have h : ((schemeStack U).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) =
        (show ULift.{1} (Discrete (T ⟶ U)) from ⟨⟨g⟩⟩) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op T)).injective
      exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj g.op.toLoc
        (P := yoneda.obj U) (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)).trans
          (show (yoneda.obj U).map g.op (𝟙 U) = g by simp)
    unfold obj
    rw [← h]
    exact ⟨(Cat.Hom.toNatIso (t.naturality g.op.toLoc)).app _⟩
  have hE (x y : E) (hxy : x.val ⤳ y.val) : x.val = y.val := by
    apply etaleChart_eq_of_specializes_of_map_eq X hX t ht _ _ hxy
    rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
    exact x.property.trans y.property.symm
  have sm : IsRepresentableWith (HoldsViaSome @Smooth) t := by
    refine ⟨ht.1, ht.2.1, fun T a => ?_⟩
    obtain ⟨R, π, hπ⟩ := ht.2.2 T a
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  have lift (a : A) : ∃ (V : Scheme.{0}) (p : V ⟶ a.1.1) (r : V ⟶ U),
      Etale p ∧ Surjective p ∧ Nonempty ((F.map r.op.toLoc).toFunctor.obj M ≅
        (F.map p.op.toLoc).toFunctor.obj a.1.2) := by
    obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_contains a.val.1
    obtain ⟨V, p, r, _, hp, hsur, ⟨e⟩⟩ := StacksBridge.exists_etale_local_lift_atlas B
      (show SmoothAtlas F from ⟨U, t, sm, hts⟩) hB (pointTrans F _ a.val.2)
    exact ⟨V, p, r, hp, hsur, ⟨(ho r).some.symm ≪≫ e.symm⟩⟩
  obtain ⟨f, hf⟩ := regularSpecialization_chartUnits X.X ξ M hE lift s
    (fun L _ x y i j e => hs L x y i j ⟨(ho _).some ≪≫ e.some ≪≫ (ho _).some.symm⟩)
  exact ⟨f, fun a x j e => hf a x j ⟨(ho _).some.symm ≪≫ e.some⟩⟩

end HodgeAtoms.Stack
