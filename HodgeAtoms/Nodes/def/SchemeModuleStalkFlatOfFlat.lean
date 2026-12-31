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

/-- A flat module sheaf on a scheme has flat stalks. -/
@[blueprint "scheme_module_stalk_flat_of_flat"]
theorem schemeModuleStalkFlatOfFlat {X : Scheme.{u}} (M : X.Modules)
    (hM : _root_.Flat.{u} X.sheaf M) (x : X) :
    Module.Flat (↑(TopCat.Presheaf.stalk X.sheaf.obj x))
      (↑(TopCat.Presheaf.stalk M.val.presheaf x)) := by
  have hEq := CategoryTheory.Sheaf.equationalFlat_of_flat X.sheaf M hM
  unfold CategoryTheory.Sheaf.EquationalFlat at hEq
  refine Module.Flat.of_forall_isTrivialRelation ?_
  intro l f s hrel
  classical
  have hfRep (i : Fin l) := TopCat.Presheaf.exists_germ_eq X.sheaf.obj (f i)
  have hsRep (i : Fin l) := TopCat.Presheaf.exists_germ_eq M.val.presheaf (s i)
  choose Uf hxf af haf using hfRep
  choose Us hxs ss hss using hsRep
  let carrier : Set X := (⋂ i : Fin l, (Uf i : Set X)) ∩ (⋂ i : Fin l, (Us i : Set X))
  have hopen : IsOpen carrier :=
    (isOpen_iInter_of_finite fun i => (Uf i).isOpen).inter
      (isOpen_iInter_of_finite fun i => (Us i).isOpen)
  let W : X.Opens := ⟨carrier, hopen⟩
  have hxW : x ∈ W := by
    simp only [W, TopologicalSpace.Opens.mem_mk, carrier, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun i => hxf i, fun i => hxs i⟩
  have hWUf (i : Fin l) : W ≤ Uf i := by
    rw [IsConcreteLE.le_iff]
    intro q hq
    simp only [W, TopologicalSpace.Opens.mem_mk, carrier, Set.mem_inter_iff,
      Set.mem_iInter] at hq
    exact hq.1 i
  have hWUs (i : Fin l) : W ≤ Us i := by
    rw [IsConcreteLE.le_iff]
    intro q hq
    simp only [W, TopologicalSpace.Opens.mem_mk, carrier, Set.mem_inter_iff,
      Set.mem_iInter] at hq
    exact hq.2 i
  let aW (i : Fin l) : ↑(X.sheaf.obj.obj (op W)) :=
    X.sheaf.obj.map (homOfLE (hWUf i)).op (af i)
  let sW (i : Fin l) : ↑(M.val.obj (op W)) :=
    M.val.map (homOfLE (hWUs i)).op (ss i)
  have haW (i : Fin l) :
      TopCat.Presheaf.germ X.sheaf.obj W x hxW (aW i) = f i := by
    have h := TopCat.Presheaf.germ_res_apply X.sheaf.obj (homOfLE (hWUf i)) x hxW (af i)
    have hmem : ((homOfLE (hWUf i)).le hxW) = hxf i := proof_irrel _ _
    rw [hmem] at h
    simpa [aW] using h.trans (haf i)
  have hsW (i : Fin l) :
      TopCat.Presheaf.germ M.val.presheaf W x hxW (sW i) = s i := by
    have h :=
      TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE (hWUs i)) x hxW (ss i)
    have hmem : ((homOfLE (hWUs i)).le hxW) = hxs i := proof_irrel _ _
    rw [hmem] at h
    have harg :=
      PresheafOfModules.presheaf_map_apply_coe M.val (homOfLE (hWUs i)).op (ss i)
    have hsWdef : M.val.map (homOfLE (hWUs i)).op (ss i) = sW i := rfl
    have harg' :
        (M.val.presheaf.map (homOfLE (hWUs i)).op).hom (ss i) = sW i :=
      harg.trans hsWdef
    change
      TopCat.Presheaf.germ M.val.presheaf W x hxW
          ((M.val.presheaf.map (homOfLE (hWUs i)).op).hom (ss i)) =
        TopCat.Presheaf.germ M.val.presheaf (Us i) x (hxs i) (ss i) at h
    exact (harg' ▸ h).trans (hss i)
  let sumW : ↑(M.val.obj (op W)) := ∑ i, aW i • sW i
  have hsumGerm :
      TopCat.Presheaf.germ M.val.presheaf W x hxW sumW = 0 := by
    let g := (TopCat.Presheaf.germ M.val.presheaf W x hxW).hom
    have hg : g sumW = ∑ i, g (aW i • sW i) := by
      simpa [sumW] using map_sum g (fun i => aW i • sW i) Finset.univ
    have hsmul : ∀ i, g (aW i • sW i) =
        TopCat.Presheaf.germ X.sheaf.obj W x hxW (aW i) •
          TopCat.Presheaf.germ M.val.presheaf W x hxW (sW i) :=
      fun i => M.val.germ_smul (R := X.sheaf.obj) x W hxW (aW i) (sW i)
    simp_rw [hsmul, haW, hsW, hrel] at hg
    exact hg
  have hsum0 :
      TopCat.Presheaf.germ M.val.presheaf W x hxW sumW =
        TopCat.Presheaf.germ M.val.presheaf W x hxW 0 := by
    rw [hsumGerm]
    exact (map_zero (TopCat.Presheaf.germ M.val.presheaf W x hxW).hom).symm
  have hRep :=
    TopCat.Presheaf.germ_eq M.val.presheaf x hxW hxW sumW 0 hsum0
  choose Z hxZ iZ jZ hZ using hRep
  have hZW : Z ≤ W := leOfHom iZ
  have hiZ : jZ = iZ := Subsingleton.elim _ _
  have hZ' :
      (M.val.presheaf.map iZ.op).hom sumW = 0 := by
    rw [hiZ] at hZ
    change (M.val.presheaf.map iZ.op).hom sumW =
      (M.val.presheaf.map iZ.op).hom 0 at hZ
    exact hZ.trans (map_zero (M.val.presheaf.map iZ.op).hom)
  have hbridge :=
    PresheafOfModules.presheaf_map_apply_coe M.val iZ.op sumW
  have hsumMap : M.val.map iZ.op sumW = 0 := hbridge.symm.trans hZ'
  let aZ (i : Fin l) : ↑(X.sheaf.obj.obj (op Z)) :=
    X.sheaf.obj.map (homOfLE hZW).op (aW i)
  let sZ (i : Fin l) : ↑(M.val.obj (op Z)) :=
    M.val.map (homOfLE hZW).op (sW i)
  have hiZhom : iZ = homOfLE hZW := (homOfLE_leOfHom iZ).symm
  have hsumZ : ∑ i, aZ i • sZ i = 0 := by
    have hpush :
        M.val.map (homOfLE hZW).op (∑ i, aW i • sW i) = ∑ i, aZ i • sZ i := by
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [M.val.map_smul (homOfLE hZW).op (aW i) (sW i)]
      rfl
    have hsumEq : sumW = ∑ i, aW i • sW i := rfl
    have hop : (homOfLE hZW).op = iZ.op := congr_arg Opposite.op hiZhom.symm
    have hcong : M.val.map (homOfLE hZW).op sumW = M.val.map iZ.op sumW :=
      PresheafOfModules.congr_map_apply M.val hop sumW
    exact hpush.symm.trans ((hsumEq ▸ hcong).trans hsumMap)
  have hcov := hEq Z l aZ sZ hsumZ
  rw [Opens.mem_grothendieckTopology] at hcov
  obtain ⟨V, g, hg, hxV⟩ := hcov x hxZ
  obtain ⟨m, b, t, hb, ha⟩ := hg
  refine ⟨m,
    fun i j => TopCat.Presheaf.germ X.sheaf.obj V x hxV (b i j),
    fun j => TopCat.Presheaf.germ M.val.presheaf V x hxV (t j), ?_, ?_⟩
  · intro i
    have hsZgerm :
        TopCat.Presheaf.germ M.val.presheaf Z x hxZ (sZ i) = s i := by
      have hres :=
        TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE hZW) x hxZ (sW i)
      have hmem : ((homOfLE hZW).le hxZ) = hxW := proof_irrel _ _
      rw [hmem] at hres
      have harg :=
        PresheafOfModules.presheaf_map_apply_coe M.val (homOfLE hZW).op (sW i)
      have hsZdef : M.val.map (homOfLE hZW).op (sW i) = sZ i := rfl
      have harg' :
          (M.val.presheaf.map (homOfLE hZW).op).hom (sW i) = sZ i :=
        harg.trans hsZdef
      change
        TopCat.Presheaf.germ M.val.presheaf Z x hxZ
            ((M.val.presheaf.map (homOfLE hZW).op).hom (sW i)) =
          TopCat.Presheaf.germ M.val.presheaf W x hxW (sW i) at hres
      exact (harg' ▸ hres).trans (hsW i)
    have hbgerm :
        TopCat.Presheaf.germ M.val.presheaf V x hxV (∑ j, b i j • t j) =
          ∑ j, TopCat.Presheaf.germ X.sheaf.obj V x hxV (b i j) •
            TopCat.Presheaf.germ M.val.presheaf V x hxV (t j) := by
      let gv := (TopCat.Presheaf.germ M.val.presheaf V x hxV).hom
      have hsum : gv (∑ j, b i j • t j) = ∑ j, gv (b i j • t j) :=
        map_sum gv (fun j => b i j • t j) Finset.univ
      have hterm : ∀ j, gv (b i j • t j) =
          TopCat.Presheaf.germ X.sheaf.obj V x hxV (b i j) •
            TopCat.Presheaf.germ M.val.presheaf V x hxV (t j) :=
        fun j => M.val.germ_smul (R := X.sheaf.obj) x V hxV (b i j) (t j)
      rw [hsum]
      refine Finset.sum_congr rfl fun j _ => hterm j
    have hresS :
        TopCat.Presheaf.germ M.val.presheaf V x hxV (M.val.map g.op (sZ i)) =
          TopCat.Presheaf.germ M.val.presheaf Z x hxZ (sZ i) := by
      have h := TopCat.Presheaf.germ_res_apply M.val.presheaf g x hxV (sZ i)
      have hmem : (g.le hxV) = hxZ := proof_irrel _ _
      rw [hmem] at h
      have harg := PresheafOfModules.presheaf_map_apply_coe M.val g.op (sZ i)
      change
        TopCat.Presheaf.germ M.val.presheaf V x hxV
            ((M.val.presheaf.map g.op).hom (sZ i)) =
          TopCat.Presheaf.germ M.val.presheaf Z x hxZ (sZ i) at h
      exact harg ▸ h
    calc
      s i = TopCat.Presheaf.germ M.val.presheaf Z x hxZ (sZ i) := hsZgerm.symm
      _ = TopCat.Presheaf.germ M.val.presheaf V x hxV (M.val.map g.op (sZ i)) :=
        hresS.symm
      _ = TopCat.Presheaf.germ M.val.presheaf V x hxV (∑ j, b i j • t j) := by
        rw [hb i]
      _ = ∑ j, TopCat.Presheaf.germ X.sheaf.obj V x hxV (b i j) •
            TopCat.Presheaf.germ M.val.presheaf V x hxV (t j) := hbgerm
  · intro j
    let gr := (TopCat.Presheaf.germ X.sheaf.obj V x hxV).hom
    have hcoeff :
        gr (∑ i, X.sheaf.obj.map g.op (aZ i) * b i j) =
          ∑ i, gr (X.sheaf.obj.map g.op (aZ i)) * gr (b i j) := by
      have h1 := map_sum gr (fun i => X.sheaf.obj.map g.op (aZ i) * b i j) Finset.univ
      simp_rw [map_mul gr] at h1
      exact h1
    have hzero : gr (∑ i, X.sheaf.obj.map g.op (aZ i) * b i j) = 0 := by
      rw [ha j, map_zero gr]
    have hterms : ∀ i, gr (X.sheaf.obj.map g.op (aZ i)) *
        TopCat.Presheaf.germ X.sheaf.obj V x hxV (b i j) = f i *
          TopCat.Presheaf.germ X.sheaf.obj V x hxV (b i j) := by
      intro i
      have hres :=
        TopCat.Presheaf.germ_res_apply X.sheaf.obj g x hxV (aZ i)
      have hmem : (g.le hxV) = hxZ := proof_irrel _ _
      rw [hmem] at hres
      have haZgerm :
          TopCat.Presheaf.germ X.sheaf.obj Z x hxZ (aZ i) = f i := by
        have hW :=
          TopCat.Presheaf.germ_res_apply X.sheaf.obj (homOfLE hZW) x hxZ (aW i)
        have hmemW : ((homOfLE hZW).le hxZ) = hxW := proof_irrel _ _
        rw [hmemW] at hW
        simpa [aZ] using hW.trans (haW i)
      have hgr : gr (X.sheaf.obj.map g.op (aZ i)) =
          TopCat.Presheaf.germ X.sheaf.obj V x hxV
            (X.sheaf.obj.map g.op (aZ i)) := rfl
      rw [hgr, hres, haZgerm]
    have hconv :
        ∑ i, gr (X.sheaf.obj.map g.op (aZ i)) * gr (b i j) =
          ∑ i, f i * TopCat.Presheaf.germ X.sheaf.obj V x hxV (b i j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hbgr : gr (b i j) =
          TopCat.Presheaf.germ X.sheaf.obj V x hxV (b i j) := rfl
      rw [hbgr, hterms i]
    exact hconv.symm.trans (hcoeff.symm.trans hzero)

end AlgebraicGeometry.Scheme.Modules
