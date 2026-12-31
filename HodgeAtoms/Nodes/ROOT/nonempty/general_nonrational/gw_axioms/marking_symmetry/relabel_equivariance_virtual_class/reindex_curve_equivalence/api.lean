module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_families_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex.api

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.MarkedCurveSections

universe u

/-- Relabelling the markings is an equivalence also for families carrying an extra section. -/
theorem reindexCurveFunctor_isEquivalence {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Scheme.{u}) :
    (reindexCurveFunctor σ T).IsEquivalence := by
  have h := markedCurveFamiliesReindex_isEquivalence n σ T
  rw [markedCurveFamiliesReindex_app] at h
  have : (reindexFibreFunctor σ T).IsEquivalence := h
  let F := reindexFamilyFunctor σ T
  have : F.IsEquivalence := by
    let e := ShrinkHoms.equivalence.{u} ((markedCurveFamilies n).obj ⟨op T⟩)
    exact (e.symm.trans ((reindexFibreFunctor σ T).asEquivalence.trans e)).isEquivalence_functor
  let G := reindexCurveFunctor σ T
  have : G.Faithful := by
    constructor
    intro X Y f g hfg
    apply Functor.Elements.hom_ext
    apply F.map_injective
    exact congrArg (fun k : G.obj X ⟶ G.obj Y => k.hom) hfg
  have : G.Full := by
    constructor
    intro X Y f
    let g : X.obj ⟶ Y.obj := F.preimage f.hom
    have hg : F.map g = f.hom := F.map_preimage f.hom
    have hval : (sections n T).map g X.val = Y.val := by
      have h' : (sections n T).map (F.map g) (G.obj X).val = (G.obj Y).val := by
        rw [hg]
        exact f.map_val
      apply SplitEpi.ext
      apply InducedCategory.hom_ext
      have hmap : familyHom (F.map g) = familyHom g := by
        have hm : (ShrinkHoms.inverse _).map (F.map g) =
            (reindexFibreFunctor σ T).map ((ShrinkHoms.inverse _).map g) :=
          shrinkHoms_inverse_map_functor_map _
        exact congrArg (fun k => k.hom.iso.hom.1) hm
      have hh : X.val.section_.hom ≫ (familyHom (F.map g)).left.hom = Y.val.section_.hom :=
        congrArg (fun s => s.section_.hom) h'
      rw [hmap] at hh
      exact hh
    exact ⟨Functor.Elements.homMk g hval, Functor.Elements.hom_ext hg⟩
  have : G.EssSurj := by
    constructor
    intro Y
    let e := F.objObjPreimageIso Y.obj
    let X : Curve n T := (sections n T).elementsMk (F.objPreimage Y.obj)
      ((sections n T).map e.inv Y.val)
    refine ⟨X, ⟨Functor.Elements.isoMk e ?_⟩⟩
    change (sections n T).map e.hom ((sections n T).map e.inv Y.val) = Y.val
    rw [← Functor.map_comp_apply, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    rfl
  exact ⟨inferInstanceAs G.Faithful, inferInstanceAs G.Full, inferInstanceAs G.EssSurj⟩

end HodgeAtoms.Stack.MarkedCurveSections
