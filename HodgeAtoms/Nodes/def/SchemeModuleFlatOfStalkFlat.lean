module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Stalk
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.Flat.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.inverse_image_preserves_flat
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Tactic.Choose

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A module sheaf on a scheme is flat when every stalk is a flat module. -/
@[blueprint "scheme_module_flat_of_stalk_flat"]
theorem schemeModuleFlatOfStalkFlat {X : Scheme.{u}} (M : X.Modules)
    (h : ∀ x : X,
      Module.Flat (↑(TopCat.Presheaf.stalk X.sheaf.obj x))
        (↑(TopCat.Presheaf.stalk M.val.presheaf x))) :
    _root_.Flat.{u} X.sheaf M := by
  refine CategoryTheory.Sheaf.flat_of_equationalFlat X.sheaf M ?_
  unfold CategoryTheory.Sheaf.EquationalFlat
  intro U n a s hsum
  rw [Opens.mem_grothendieckTopology]
  intro p hpU
  have hstalk : ∑ i, TopCat.Presheaf.germ X.sheaf.obj U p hpU (a i) •
      TopCat.Presheaf.germ M.val.presheaf U p hpU (s i) = 0 := by
    let g := (TopCat.Presheaf.germ M.val.presheaf U p hpU).hom
    have hg : g (∑ i, a i • s i) = ∑ i, g (a i • s i) := map_sum g _ _
    rw [hsum, map_zero g] at hg
    have hterm : ∀ i, g (a i • s i) =
        TopCat.Presheaf.germ X.sheaf.obj U p hpU (a i) •
          TopCat.Presheaf.germ M.val.presheaf U p hpU (s i) :=
      fun i => M.val.germ_smul (R := X.sheaf.obj) p U hpU (a i) (s i)
    simp_rw [← hterm]
    exact hg.symm
  obtain ⟨k, b, t, hb, ha⟩ :=
    (Module.Flat.iff_forall_isTrivialRelation.mp (h p)) hstalk
  classical
  have hbRep (i : Fin n) (j : Fin k) :=
    TopCat.Presheaf.exists_le_germ_eq X.sheaf.obj (b i j) hpU
  have htRep (j : Fin k) :=
    TopCat.Presheaf.exists_le_germ_eq M.val.presheaf (t j) hpU
  choose Wb hWbU hpb β hβ using hbRep
  choose Wt hWtU hpt τ hτ using htRep
  let carrier : Set X :=
    (⋂ i : Fin n, ⋂ j : Fin k, (Wb i j : Set X)) ∩
      (⋂ j : Fin k, (Wt j : Set X)) ∩ (U : Set X)
  have hopen : IsOpen carrier :=
    ((isOpen_iInter_of_finite fun i =>
        isOpen_iInter_of_finite fun j => (Wb i j).isOpen).inter
        (isOpen_iInter_of_finite fun j => (Wt j).isOpen)).inter U.isOpen
  let W0 : X.Opens := ⟨carrier, hopen⟩
  have hpW : p ∈ W0 := by
    simp only [W0, TopologicalSpace.Opens.mem_mk, carrier, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨⟨fun i j => hpb i j, fun j => hpt j⟩, hpU⟩
  have hW0U : W0 ≤ U := by
    rw [IsConcreteLE.le_iff]
    intro q hq
    simp only [W0, TopologicalSpace.Opens.mem_mk, carrier, Set.mem_inter_iff,
      Set.mem_iInter] at hq
    exact hq.2
  have hW0Wb (i : Fin n) (j : Fin k) : W0 ≤ Wb i j := by
    rw [IsConcreteLE.le_iff]
    intro q hq
    simp only [W0, TopologicalSpace.Opens.mem_mk, carrier, Set.mem_inter_iff,
      Set.mem_iInter] at hq
    exact hq.1.1 i j
  have hW0Wt (j : Fin k) : W0 ≤ Wt j := by
    rw [IsConcreteLE.le_iff]
    intro q hq
    simp only [W0, TopologicalSpace.Opens.mem_mk, carrier, Set.mem_inter_iff,
      Set.mem_iInter] at hq
    exact hq.1.2 j
  let β0 (i : Fin n) (j : Fin k) : ↑(X.sheaf.obj.obj (op W0)) :=
    X.sheaf.obj.map (homOfLE (hW0Wb i j)).op (β i j)
  let τ0 (j : Fin k) : ↑(M.val.obj (op W0)) :=
    M.val.map (homOfLE (hW0Wt j)).op (τ j)
  let a0 (i : Fin n) : ↑(X.sheaf.obj.obj (op W0)) :=
    X.sheaf.obj.map (homOfLE hW0U).op (a i)
  let s0 (i : Fin n) : ↑(M.val.obj (op W0)) :=
    M.val.map (homOfLE hW0U).op (s i)
  let rhs (i : Fin n) := ∑ j, β0 i j • τ0 j
  let coeff (j : Fin k) := ∑ i, a0 i * β0 i j
  have hβgerm (i : Fin n) (j : Fin k) :
      TopCat.Presheaf.germ X.sheaf.obj W0 p hpW (β0 i j) = b i j := by
    have h :=
      TopCat.Presheaf.germ_res_apply X.sheaf.obj (homOfLE (hW0Wb i j)) p hpW (β i j)
    have hmem : ((homOfLE (hW0Wb i j)).le hpW) = hpb i j := proof_irrel _ _
    rw [hmem] at h
    simpa [β0] using h.trans (hβ i j)
  have hτgerm (j : Fin k) :
      TopCat.Presheaf.germ M.val.presheaf W0 p hpW (τ0 j) = t j := by
    have h :=
      TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE (hW0Wt j)) p hpW (τ j)
    have hmem : ((homOfLE (hW0Wt j)).le hpW) = hpt j := proof_irrel _ _
    rw [hmem] at h
    have harg :=
      PresheafOfModules.presheaf_map_apply_coe M.val (homOfLE (hW0Wt j)).op (τ j)
    have hτ0 : M.val.map (homOfLE (hW0Wt j)).op (τ j) = τ0 j := rfl
    have harg' :
        (M.val.presheaf.map (homOfLE (hW0Wt j)).op).hom (τ j) = τ0 j :=
      harg.trans hτ0
    change
      TopCat.Presheaf.germ M.val.presheaf W0 p hpW
          ((M.val.presheaf.map (homOfLE (hW0Wt j)).op).hom (τ j)) =
        TopCat.Presheaf.germ M.val.presheaf (Wt j) p (hpt j) (τ j) at h
    exact (harg' ▸ h).trans (hτ j)
  have ha0 (i : Fin n) :
      TopCat.Presheaf.germ X.sheaf.obj W0 p hpW (a0 i) =
        TopCat.Presheaf.germ X.sheaf.obj U p hpU (a i) := by
    have h := TopCat.Presheaf.germ_res_apply X.sheaf.obj (homOfLE hW0U) p hpW (a i)
    have hmem : ((homOfLE hW0U).le hpW) = hpU := proof_irrel _ _
    rw [hmem] at h
    simpa [a0] using h
  have hs0germ (i : Fin n) :
      TopCat.Presheaf.germ M.val.presheaf W0 p hpW (s0 i) =
        TopCat.Presheaf.germ M.val.presheaf U p hpU (s i) := by
    have h := TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE hW0U) p hpW (s i)
    have hmem : ((homOfLE hW0U).le hpW) = hpU := proof_irrel _ _
    rw [hmem] at h
    have harg :=
      PresheafOfModules.presheaf_map_apply_coe M.val (homOfLE hW0U).op (s i)
    have hs0def : M.val.map (homOfLE hW0U).op (s i) = s0 i := rfl
    have harg' :
        (M.val.presheaf.map (homOfLE hW0U).op).hom (s i) = s0 i :=
      harg.trans hs0def
    change
      TopCat.Presheaf.germ M.val.presheaf W0 p hpW
          ((M.val.presheaf.map (homOfLE hW0U).op).hom (s i)) =
        TopCat.Presheaf.germ M.val.presheaf U p hpU (s i) at h
    exact harg' ▸ h
  have hsGerm (i : Fin n) :
      TopCat.Presheaf.germ M.val.presheaf W0 p hpW (s0 i) =
        TopCat.Presheaf.germ M.val.presheaf W0 p hpW (rhs i) := by
    let g := (TopCat.Presheaf.germ M.val.presheaf W0 p hpW).hom
    calc
      TopCat.Presheaf.germ M.val.presheaf W0 p hpW (s0 i)
          = TopCat.Presheaf.germ M.val.presheaf U p hpU (s i) := hs0germ i
      _ = ∑ j, b i j • t j := hb i
      _ = ∑ j, TopCat.Presheaf.germ X.sheaf.obj W0 p hpW (β0 i j) •
            TopCat.Presheaf.germ M.val.presheaf W0 p hpW (τ0 j) := by
          simp_rw [← hβgerm i, ← hτgerm]
      _ = ∑ j, TopCat.Presheaf.germ M.val.presheaf W0 p hpW (β0 i j • τ0 j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact (M.val.germ_smul (R := X.sheaf.obj) p W0 hpW (β0 i j) (τ0 j)).symm
      _ = ∑ j, g (β0 i j • τ0 j) := by
          rfl
      _ = g (rhs i) := by
          simpa [rhs] using (map_sum g (fun j => β0 i j • τ0 j) Finset.univ).symm
      _ = TopCat.Presheaf.germ M.val.presheaf W0 p hpW (rhs i) := rfl
  have hcGerm (j : Fin k) :
      TopCat.Presheaf.germ X.sheaf.obj W0 p hpW (coeff j) =
        TopCat.Presheaf.germ X.sheaf.obj W0 p hpW 0 := by
    let g := (TopCat.Presheaf.germ X.sheaf.obj W0 p hpW).hom
    have hg0 : g 0 = 0 := map_zero g
    have hg : g (coeff j) = ∑ i, g (a0 i) * g (β0 i j) := by
      have h1 : g (∑ i, a0 i * β0 i j) = ∑ i, g (a0 i * β0 i j) :=
        map_sum g (fun i => a0 i * β0 i j) Finset.univ
      simp_rw [map_mul g] at h1
      simpa [coeff] using h1
    have hterms : ∀ i, g (a0 i) * g (β0 i j) =
        TopCat.Presheaf.germ X.sheaf.obj U p hpU (a i) * b i j := by
      intro i
      rw [ha0 i, hβgerm i j]
    simp_rw [hterms] at hg
    rw [ha j] at hg
    rw [← hg0] at hg
    exact hg
  have hsRep (i : Fin n) :=
    TopCat.Presheaf.germ_eq M.val.presheaf p hpW hpW (s0 i) (rhs i) (hsGerm i)
  choose Ws hpWs iUs iVs hsWs using hsRep
  have hcRep (j : Fin k) :=
    TopCat.Presheaf.germ_eq X.sheaf.obj p hpW hpW (coeff j) 0 (hcGerm j)
  choose Wc hpWc iUc iVc hcWc using hcRep
  have hsWs' (i : Fin n) :
      M.val.map (iUs i).op (s0 i) = M.val.map (iUs i).op (rhs i) := by
    have hi : iVs i = iUs i := Subsingleton.elim _ _
    have h := hsWs i
    rw [hi] at h
    have hs0map :=
      PresheafOfModules.presheaf_map_apply_coe M.val (iUs i).op (s0 i)
    have hrhsmap :=
      PresheafOfModules.presheaf_map_apply_coe M.val (iUs i).op (rhs i)
    change (M.val.presheaf.map (iUs i).op).hom (s0 i) =
      (M.val.presheaf.map (iUs i).op).hom (rhs i) at h
    exact hs0map.symm.trans h |>.trans hrhsmap
  have hcWc' (j : Fin k) :
      X.sheaf.obj.map (iUc j).op (coeff j) = 0 := by
    have hi : iVc j = iUc j := Subsingleton.elim _ _
    have h := hcWc j
    rw [hi] at h
    rw [map_zero (X.sheaf.obj.map (iUc j).op).hom] at h
    exact h
  let carrierV : Set X :=
    (⋂ i : Fin n, (Ws i : Set X)) ∩ (⋂ j : Fin k, (Wc j : Set X)) ∩ (W0 : Set X)
  have hopenV : IsOpen carrierV :=
    ((isOpen_iInter_of_finite fun i => (Ws i).isOpen).inter
        (isOpen_iInter_of_finite fun j => (Wc j).isOpen)).inter W0.isOpen
  let V : X.Opens := ⟨carrierV, hopenV⟩
  have hpV : p ∈ V := by
    simp only [V, TopologicalSpace.Opens.mem_mk, carrierV, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨⟨fun i => hpWs i, fun j => hpWc j⟩, hpW⟩
  have hVW0 : V ≤ W0 := by
    rw [IsConcreteLE.le_iff]
    intro q hq
    simp only [V, TopologicalSpace.Opens.mem_mk, carrierV, Set.mem_inter_iff,
      Set.mem_iInter] at hq
    exact hq.2
  have hVWs (i : Fin n) : V ≤ Ws i := by
    rw [IsConcreteLE.le_iff]
    intro q hq
    simp only [V, TopologicalSpace.Opens.mem_mk, carrierV, Set.mem_inter_iff,
      Set.mem_iInter] at hq
    exact hq.1.1 i
  have hVWc (j : Fin k) : V ≤ Wc j := by
    rw [IsConcreteLE.le_iff]
    intro q hq
    simp only [V, TopologicalSpace.Opens.mem_mk, carrierV, Set.mem_inter_iff,
      Set.mem_iInter] at hq
    exact hq.1.2 j
  have hVU : V ≤ U := hVW0.trans hW0U
  let βV (i : Fin n) (j : Fin k) : ↑(X.sheaf.obj.obj (op V)) :=
    X.sheaf.obj.map (homOfLE hVW0).op (β0 i j)
  let τV (j : Fin k) : ↑(M.val.obj (op V)) :=
    M.val.map (homOfLE hVW0).op (τ0 j)
  have hsec (i : Fin n) :
      M.val.map (homOfLE hVU).op (s i) = ∑ j, βV i j • τV j := by
    have hVU_comp : homOfLE hVU = homOfLE hVW0 ≫ homOfLE hW0U :=
      Subsingleton.elim _ _
    rw [hVU_comp, op_comp, M.val.map_comp_apply]
    have hs0def : M.val.map (homOfLE hW0U).op (s i) = s0 i := rfl
    rw [hs0def]
    have hW_comp : homOfLE hVW0 = homOfLE (hVWs i) ≫ iUs i :=
      Subsingleton.elim _ _
    rw [hW_comp, op_comp, M.val.map_comp_apply, hsWs' i]
    rw [← M.val.map_comp_apply, ← op_comp, ← hW_comp]
    simp only [rhs, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [M.val.map_smul (homOfLE hVW0).op (β0 i j) (τ0 j)]
    rfl
  have hcoeff (j : Fin k) :
      ∑ i, X.sheaf.obj.map (homOfLE hVU).op (a i) * βV i j = 0 := by
    have hprod (i : Fin n) :
        X.sheaf.obj.map (homOfLE hVU).op (a i) * βV i j =
          X.sheaf.obj.map (homOfLE hVW0).op (a0 i * β0 i j) := by
      have hVU_comp : homOfLE hVU = homOfLE hVW0 ≫ homOfLE hW0U :=
        Subsingleton.elim _ _
      have ha_res : X.sheaf.obj.map (homOfLE hVU).op (a i) =
          X.sheaf.obj.map (homOfLE hVW0).op (a0 i) := by
        rw [hVU_comp, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      rw [ha_res]
      have hb_res : βV i j = X.sheaf.obj.map (homOfLE hVW0).op (β0 i j) := rfl
      rw [hb_res]
      exact (map_mul (X.sheaf.obj.map (homOfLE hVW0).op).hom (a0 i) (β0 i j)).symm
    simp_rw [hprod]
    rw [← map_sum (X.sheaf.obj.map (homOfLE hVW0).op).hom]
    have hcoeff_def : (∑ i, a0 i * β0 i j) = coeff j := rfl
    rw [hcoeff_def]
    have hW_comp : homOfLE hVW0 = homOfLE (hVWc j) ≫ iUc j :=
      Subsingleton.elim _ _
    rw [hW_comp, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hcWc' j]
    exact map_zero (X.sheaf.obj.map (homOfLE (hVWc j)).op).hom
  refine ⟨V, homOfLE hVU, ?_, hpV⟩
  exact ⟨k, βV, τV, hsec, hcoeff⟩

end AlgebraicGeometry.Scheme.Modules
