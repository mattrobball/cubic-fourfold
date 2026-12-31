module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.invertible_sheaf_projective_bundle_pi_is_iso
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import StacksFrontier.AlgebraicGeometry.Descent.FlatBaseChangeComparison
import StacksFrontier.CategoryTheory.Adjunction.MateOfUnitSquare

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- Evaluation after a change of base gives the restriction of the original map
to the projective bundle. -/
@[blueprint "projective_evaluation_base_change"]
theorem projectiveEvaluationBaseChange {S B C X : Scheme}
    (s : B ⟶ S) (c : X ⟶ B) (p : X ⟶ C) (π : C ⟶ S)
    (h : p ≫ π = c ≫ s) (A : InvertibleSheaf C)
    [((Scheme.Modules.pushforward π).obj A.obj).IsQuasicoherent]
    [IsIso A.obj.projectiveBundleπ]
    [Epi ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app A.obj)] :
    let E := (Scheme.Modules.pushforward π).obj A.obj
    let F := (Scheme.Modules.pullback s).obj E
    let L := (InvertibleSheaf.pullback p).obj A
    let ev := (Scheme.Modules.pullbackPushforwardAdjunction π).counit.app A.obj
    let β := (Scheme.Modules.pushforwardBaseChange (CommSq.mk h)).app A.obj
    let ψ := (Scheme.Modules.pullback c).map β ≫
      (Scheme.Modules.pullbackPushforwardAdjunction c).counit.app L.obj
    ∃ (_ : IsIso L.obj.projectiveBundleπ) (_ : Epi ψ),
      (inv L.obj.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap c F L.obj ψ) ≫
          Scheme.Modules.projectiveBundleMap s E F (𝟙 F) =
        p ≫ inv A.obj.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap π E A.obj ev := by
  intro E F L ev β ψ
  let : E.IsQuasicoherent := ‹_›
  let : Epi ev := ‹_›
  let : IsIso A.obj.projectiveBundleπ := ‹_›
  have hLπ : IsIso L.obj.projectiveBundleπ := invertibleSheaf_projectiveBundleπ_isIso L
  -- Unit square for the vertical adjunctions characterizes the base-change mate.
  have hunit : ∀ N : S.Modules,
      (Scheme.Modules.pullbackPushforwardAdjunction c).unit.app
          ((Scheme.Modules.pullback s).obj N) ≫
        (Scheme.Modules.pushforward c).map
          ((Stacks.Modules.pullbackSquareIso π c s p h).hom.app N) =
        (Scheme.Modules.pullback s).map
          ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app N) ≫
        (Scheme.Modules.pushforwardBaseChange (CommSq.mk h)).app
          ((Scheme.Modules.pullback π).obj N) := by
    intro N
    exact (Scheme.Modules.pullback_map_unit_comp_pushforwardBaseChange_app
      (CommSq.mk h) N).symm
  -- Hence the left adjunct of β is the pullback-square comparison then p^*(ev).
  have hψ_raw :=
    Stacks.CategoryTheory.map_counit_comp_of_unit
      (Scheme.Modules.pullbackPushforwardAdjunction π)
      (Scheme.Modules.pullbackPushforwardAdjunction c)
      (Stacks.Modules.pullbackTwoSquare π c s p h)
      (Scheme.Modules.pushforwardBaseChange (CommSq.mk h)) hunit A.obj
  -- L.obj is definitionally p^* A (InvertibleSheaf.pullback_obj_obj is rfl under expose).
  have hψ_eq :
      ψ =
        (Stacks.Modules.pullbackSquareIso π c s p h).hom.app E ≫
          (Scheme.Modules.pullback p).map ev := by
    dsimp only [ψ, β, E, ev, L] at hψ_raw ⊢
    dsimp only [Stacks.Modules.pullbackTwoSquare] at hψ_raw
    exact hψ_raw
  have hpull_epi : Epi ((Scheme.Modules.pullback p).map ev) := by
    have : (Scheme.Modules.pullback p).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_adjunction
        (Scheme.Modules.pullbackPushforwardAdjunction p)
    exact Functor.PreservesEpimorphisms.preserves ev
  have hψ : Epi ψ := by
    have h₁ : Epi ((Stacks.Modules.pullbackSquareIso π c s p h).hom.app E) :=
      IsIso.epi_of_iso _
    rw [hψ_eq]
    exact epi_comp
      ((Stacks.Modules.pullbackSquareIso π c s p h).hom.app E)
      ((Scheme.Modules.pullback p).map ev)
  refine ⟨hLπ, hψ, ?_⟩
  -- Iso case: L.obj is defeq to p^*A (pullback_obj_obj is rfl); use Iso.refl.
  let e : (Scheme.Modules.pullback p).obj A.obj ≅ L.obj := Iso.refl _
  have : Epi e.hom := IsIso.epi_of_iso e.hom
  have hsec :
      inv L.obj.projectiveBundleπ ≫
          Scheme.Modules.projectiveBundleMap p A.obj L.obj e.hom =
        p ≫ inv A.obj.projectiveBundleπ := by
    have hπ :=
      Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ p A.obj L.obj e.hom
    calc
      inv L.obj.projectiveBundleπ ≫
          Scheme.Modules.projectiveBundleMap p A.obj L.obj e.hom =
        inv L.obj.projectiveBundleπ ≫
          (Scheme.Modules.projectiveBundleMap p A.obj L.obj e.hom ≫
            A.obj.projectiveBundleπ) ≫ inv A.obj.projectiveBundleπ := by
          simp [Category.assoc]
      _ = inv L.obj.projectiveBundleπ ≫ (L.obj.projectiveBundleπ ≫ p) ≫
            inv A.obj.projectiveBundleπ := by
          rw [hπ]
      _ = p ≫ inv A.obj.projectiveBundleπ := by
          simp [Category.assoc]
  -- Module maps: keep e.hom so the codomain is definitionally L.obj.
  set φp :
      (Scheme.Modules.pullback (p ≫ π)).obj E ⟶ L.obj :=
    (Scheme.Modules.pullbackComp p π).inv.app E ≫
      (Scheme.Modules.pullback p).map ev ≫ e.hom
  set φc :
      (Scheme.Modules.pullback (c ≫ s)).obj E ⟶ L.obj :=
    (Scheme.Modules.pullbackComp c s).inv.app E ≫
      (Scheme.Modules.pullback c).map (𝟙 F) ≫ ψ
  have : Epi φp := by
    dsimp [φp]
    have : Epi ((Scheme.Modules.pullback p).map ev) := hpull_epi
    infer_instance
  have hφc_id :
      (Scheme.Modules.pullback c).map (𝟙 F) ≫ ψ = ψ := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  have : Epi φc := by
    dsimp [φc]
    rw [hφc_id]
    infer_instance
  have hreassoc_p :
      Scheme.Modules.projectiveBundleMap p A.obj L.obj e.hom ≫
          Scheme.Modules.projectiveBundleMap π E A.obj ev =
        Scheme.Modules.projectiveBundleMap (p ≫ π) E L.obj φp :=
    projectiveBundleMap_comp_pullback p π E A.obj L.obj ev e.hom
  have hreassoc_c :
      Scheme.Modules.projectiveBundleMap c F L.obj ψ ≫
          Scheme.Modules.projectiveBundleMap s E F (𝟙 F) =
        Scheme.Modules.projectiveBundleMap (c ≫ s) E L.obj φc :=
    projectiveBundleMap_comp_pullback c s E F L.obj (𝟙 F) ψ
  -- φc = pullbackCongr(h.symm) ≫ φp, so the projective-bundle maps agree.
  have hmods :
      (Scheme.Modules.pullbackCongr h.symm).hom.app E ≫ φp = φc := by
    dsimp only [φp, φc]
    rw [hφc_id, hψ_eq]
    have hsq :
        (Stacks.Modules.pullbackSquareIso π c s p h).hom.app E =
          (Scheme.Modules.pullbackComp c s).hom.app E ≫
            (Scheme.Modules.pullbackCongr h.symm).hom.app E ≫
              (Scheme.Modules.pullbackComp p π).inv.app E := by
      simp only [Stacks.Modules.pullbackSquareIso, Iso.trans_hom, Iso.symm_hom,
        NatTrans.comp_app]
    -- Equality of the p^*A-valued cores (no e.hom).
    have hcore :
        (Scheme.Modules.pullbackCongr h.symm).hom.app E ≫
            (Scheme.Modules.pullbackComp p π).inv.app E ≫
              (Scheme.Modules.pullback p).map ev =
          (Scheme.Modules.pullbackComp c s).inv.app E ≫
            ((Scheme.Modules.pullbackComp c s).hom.app E ≫
                (Scheme.Modules.pullbackCongr h.symm).hom.app E ≫
                  (Scheme.Modules.pullbackComp p π).inv.app E) ≫
              (Scheme.Modules.pullback p).map ev := by
      -- RHS → (inv ≫ hom) ≫ rest → 𝟙 ≫ rest → rest
      have hid := Iso.inv_hom_id_app (Scheme.Modules.pullbackComp c s) E
      simp only [← Category.assoc, hid, Category.id_comp]
    rw [hsq]
    -- Drop e.hom = 𝟙 on a Hom typed at L.obj (comp_id needs that ascription).
    have hdrop :
        ((Scheme.Modules.pullbackComp c s).inv.app E ≫
            ((Scheme.Modules.pullbackComp c s).hom.app E ≫
                (Scheme.Modules.pullbackCongr h.symm).hom.app E ≫
                  (Scheme.Modules.pullbackComp p π).inv.app E) ≫
              (Scheme.Modules.pullback p).map ev) ≫
            e.hom =
          (Scheme.Modules.pullbackComp c s).inv.app E ≫
            ((Scheme.Modules.pullbackComp c s).hom.app E ≫
                (Scheme.Modules.pullbackCongr h.symm).hom.app E ≫
                  (Scheme.Modules.pullbackComp p π).inv.app E) ≫
              (Scheme.Modules.pullback p).map ev := by
      dsimp [e]
      exact Category.comp_id _
    have hassoc :
        (Scheme.Modules.pullbackCongr h.symm).hom.app E ≫
            (Scheme.Modules.pullbackComp p π).inv.app E ≫
              (Scheme.Modules.pullback p).map ev ≫ e.hom =
          ((Scheme.Modules.pullbackCongr h.symm).hom.app E ≫
              (Scheme.Modules.pullbackComp p π).inv.app E ≫
                (Scheme.Modules.pullback p).map ev) ≫
            e.hom := by
      simp only [Category.assoc]
    rw [hassoc, hcore]
    exact hdrop
  have hmaps :
      Scheme.Modules.projectiveBundleMap (p ≫ π) E L.obj φp =
        Scheme.Modules.projectiveBundleMap (c ≫ s) E L.obj φc :=
    projectiveBundleMap_congr_pullback h.symm φp φc hmods
  -- Assemble LHS = RHS.
  calc
    (inv L.obj.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap c F L.obj ψ) ≫
        Scheme.Modules.projectiveBundleMap s E F (𝟙 F) =
      inv L.obj.projectiveBundleπ ≫
        (Scheme.Modules.projectiveBundleMap c F L.obj ψ ≫
          Scheme.Modules.projectiveBundleMap s E F (𝟙 F)) := by
      rw [Category.assoc]
    _ = inv L.obj.projectiveBundleπ ≫
        Scheme.Modules.projectiveBundleMap (c ≫ s) E L.obj φc := by
      rw [hreassoc_c]
    _ = inv L.obj.projectiveBundleπ ≫
        Scheme.Modules.projectiveBundleMap (p ≫ π) E L.obj φp := by
      rw [← hmaps]
    _ = inv L.obj.projectiveBundleπ ≫
        (Scheme.Modules.projectiveBundleMap p A.obj L.obj e.hom ≫
          Scheme.Modules.projectiveBundleMap π E A.obj ev) := by
      rw [← hreassoc_p]
    _ = (inv L.obj.projectiveBundleπ ≫
          Scheme.Modules.projectiveBundleMap p A.obj L.obj e.hom) ≫
        Scheme.Modules.projectiveBundleMap π E A.obj ev := by
      rw [Category.assoc]
    _ = (p ≫ inv A.obj.projectiveBundleπ) ≫
        Scheme.Modules.projectiveBundleMap π E A.obj ev := by
      rw [hsec]
    _ = p ≫ inv A.obj.projectiveBundleπ ≫
        Scheme.Modules.projectiveBundleMap π E A.obj ev := by
      rw [Category.assoc]

end HodgeAtoms
