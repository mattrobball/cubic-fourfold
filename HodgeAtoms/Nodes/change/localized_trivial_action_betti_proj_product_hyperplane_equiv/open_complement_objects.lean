module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_open_affine
public import HodgeAtoms.Nodes.def.chow.eg_pair_pullbacks_bijective.common_open_bundle.open_complement_fibre
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.def.chow.eg_pair_pullbacks_bijective.common_open_bundle.scheme_fibre
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.closed_substack_open_complement

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The open complement of the inverse image of a scheme hyperplane: a test object lies in
the open complement if and only if its image in projective space has image inside the last
standard chart. -/
theorem openComplement_schemeHyperplane_iff
    {K : Type u} [Field K] (n : ℕ) {Y : StackInGroupoids.{u}}
    (W : ClosedSubstack
      (schemeStack (AlgebraicGeometry.ProjectiveSpace (n + 1) K)))
    (hW : ∀ (S : Scheme.{u}) (g : S ⟶ AlgebraicGeometry.ProjectiveSpace (n + 1) K),
      W.objects.prop ⟨op S⟩ ⟨⟨g⟩⟩ ↔
        ∃ h : S ⟶ AlgebraicGeometry.ProjectiveSpace n K,
          h ≫ AlgebraicGeometry.ProjectiveSpace.hyperplane n K = g)
    (fst : StackInGroupoids.Hom Y
      (schemeStack (AlgebraicGeometry.ProjectiveSpace (n + 1) K)))
    (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩) :
    let Proj := AlgebraicGeometry.ProjectiveSpace (n + 1) K
    let Ω : Proj.Opens := AlgebraicGeometry.ProjectiveSpace.U (n + 1) K (Fin.last (n + 1))
    ((W.inverseImage fst).openComplementObjects Y).prop ⟨op T⟩ y ↔
      Set.range ((fst.app ⟨op T⟩).toFunctor.obj y).down.as.base ⊆ (Ω : Set Proj) := by
  intro Proj Ω
  let fT : T ⟶ Proj := ((fst.app ⟨op T⟩).toFunctor.obj y).down.as
  have hΩdef : (Ω : Set Proj) =
      ((AlgebraicGeometry.ProjectiveSpace.U (n + 1) K (Fin.last (n + 1)) :
        Set (AlgebraicGeometry.ProjectiveSpace (n + 1) K))) := rfl
  have hUcompl :
      ((AlgebraicGeometry.ProjectiveSpace.U (n + 1) K (Fin.last (n + 1)) :
        Set (AlgebraicGeometry.ProjectiveSpace (n + 1) K))) =
        (Set.range (AlgebraicGeometry.ProjectiveSpace.hyperplane n K).base)ᶜ := by
    rw [projectiveSpace_range_hyperplane_eq_compl_U_last, compl_compl]
  have hmem : ∀ (S : Scheme.{u}) (f : S ⟶ T),
      (W.inverseImage fst).objects.prop ⟨op S⟩
          ((Y.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y) ↔
        ∃ g : S ⟶ AlgebraicGeometry.ProjectiveSpace n K,
          g ≫ AlgebraicGeometry.ProjectiveSpace.hyperplane n K = f ≫ fT := by
    intro S f
    let z : (schemeStack (AlgebraicGeometry.ProjectiveSpace (n + 1) K)).toSchPseudofunctor.obj
        ⟨op S⟩ :=
      (fst.app ⟨op S⟩).toFunctor.obj
        ((Y.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y)
    have hzmap : z.down.as = f ≫ fT := by
      dsimp only [z, fT]
      simpa using schemeStackHom_pt_map fst f.op.toLoc y
    have hobj : z = (⟨⟨f ≫ fT⟩⟩ :
        (schemeStack (AlgebraicGeometry.ProjectiveSpace (n + 1) K)).toSchPseudofunctor.obj
          ⟨op S⟩) :=
      ULift.ext (Discrete.ext hzmap)
    have hmemS : (W.inverseImage fst).objects.prop ⟨op S⟩
        ((Y.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y) ↔
        W.objects.prop ⟨op S⟩ z :=
      ClosedSubstack.mem_inverseImage_iff W fst ⟨op S⟩
        ((Y.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y)
    have hprop : W.objects.prop ⟨op S⟩ z ↔ W.objects.prop ⟨op S⟩ ⟨⟨f ≫ fT⟩⟩ := by
      simp only [hobj]
    exact hmemS.trans (hprop.trans (hW S (f ≫ fT)))
  have hpoint : ((W.inverseImage fst).openComplementObjects Y).prop ⟨op T⟩ y ↔
      ∀ (L : Type u) [Field L] (x : Spec (CommRingCat.of L) ⟶ T),
        ¬ ∃ g : Spec (CommRingCat.of L) ⟶ AlgebraicGeometry.ProjectiveSpace n K,
          g ≫ AlgebraicGeometry.ProjectiveSpace.hyperplane n K = x ≫ fT := by
    dsimp only [ClosedSubstack.openComplementObjects]
    constructor
    · intro h L _ x hx
      exact h L x ((hmem (Spec (CommRingCat.of L)) x).mpr hx)
    · intro h L _ x hx
      exact h L x ((hmem (Spec (CommRingCat.of L)) x).mp hx)
  have hrange_avoids : Set.range fT.base ⊆ (Ω : Set Proj) ↔
      ∀ (L : Type u) [Field L] (x : Spec (CommRingCat.of L) ⟶ T),
        ¬ ∃ g : Spec (CommRingCat.of L) ⟶ AlgebraicGeometry.ProjectiveSpace n K,
          g ≫ AlgebraicGeometry.ProjectiveSpace.hyperplane n K = x ≫ fT := by
    constructor
    · intro hsub L _ x hx
      obtain ⟨g, hg⟩ := hx
      obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of L)) := inferInstance
      have hinH : fT.base (x.base p) ∈
          Set.range (AlgebraicGeometry.ProjectiveSpace.hyperplane n K).base := by
        refine ⟨g.base p, ?_⟩
        have hp := congrArg (fun φ => φ.base p) hg
        simpa using hp
      have hinU : fT.base (x.base p) ∈ (Ω : Set Proj) :=
        hsub ⟨x.base p, rfl⟩
      rw [hΩdef, hUcompl] at hinU
      exact hinU hinH
    · intro havoid
      have hlift :=
        (projectiveSpace_exists_lift_chart_last_iff_avoids_hyperplane n K fT).mp havoid
      obtain ⟨h, hh⟩ := hlift
      have hchartEq :
          Set.range (AlgebraicGeometry.ProjectiveSpace.chart (n := n + 1) (R := K)
              (Fin.last (n + 1))).base =
            ((AlgebraicGeometry.ProjectiveSpace.U (n + 1) K (Fin.last (n + 1)) :
              Set (AlgebraicGeometry.ProjectiveSpace (n + 1) K))) := by
        rw [projectiveSpace_range_chart_last_eq_compl_hyperplane,
          projectiveSpace_range_hyperplane_eq_compl_U_last, compl_compl]
      intro z hz
      rw [hΩdef, ← hchartEq]
      obtain ⟨t, rfl⟩ := hz
      exact ⟨h.base t, by simpa using congrArg (fun φ => φ.base t) hh⟩
  exact hpoint.trans hrange_avoids.symm

end HodgeAtoms.Stack
