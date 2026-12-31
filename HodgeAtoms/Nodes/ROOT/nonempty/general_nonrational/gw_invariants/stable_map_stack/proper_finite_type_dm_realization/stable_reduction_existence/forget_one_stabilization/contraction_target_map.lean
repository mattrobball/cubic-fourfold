module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import HodgeAtoms.Nodes.def.stack_layer.special_point_count
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.Descent.Contraction
import TauCeti.AlgebraicGeometry.ResidueField
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import StacksFrontier.AlgebraicGeometry.RelativeProj.ChartStructureSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.contraction_fibre_nodal

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- **The map to the target descends along the contraction.** Let `F` be a genus-zero prestable
map with `n + 1` markings and `(Y, p, c)` a contraction of its source curve over `S` (proper,
flat, locally finitely presented, surjective, an isomorphism on sections after every base change),
whose contracted components on each geometric fibre are precisely the contracted ones containing
the last marking and having three special points (and never the entire fibre), as produced for the
forgetful stabilization. Then the map `F.map` to the target `V` factors through `c`, and the
descended map `g : Y ⟶ V` lies over the base: `g ≫ q = p`. -/
theorem exists_map_target_of_contraction {S V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (hgenus : Stack.GenusZero F.curve.toBase)
    {Y : Scheme.{u}} (p : Y ⟶ S) (c : F.curve.total ⟶ Y) (hc : c ≫ p = F.curve.toBase)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p] [Surjective c]
    (hcapp : ∀ {T : Scheme.{u}} (g : T ⟶ S) (W : (pullback p g).Opens),
      IsIso ((pullback.map F.curve.toBase g p g c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp)).app W))
    (hchar : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
      (v : Set ↥(F.pullback t).curve.total) (hv : v ∈ irreducibleComponents ↥(F.pullback t).curve.total),
      ((pullback.map F.curve.toBase t p t c (𝟙 _) (𝟙 _)
          (by simpa using hc.symm) (by simp)) '' v).Subsingleton ↔
        ((F.pullback t).IsContractedComponent v ∧
          {(F.pullback t).curve.marking (Fin.last n) (IsLocalRing.closedPoint K)} ⊆ v ∧
          specialPointCount (F.pullback t).curve hv.1.genericPoint = 3))
    (hnotall : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
      (v : Set ↥(F.pullback t).curve.total), v ∈ irreducibleComponents ↥(F.pullback t).curve.total →
      ((pullback.map F.curve.toBase t p t c (𝟙 _) (𝟙 _)
          (by simpa using hc.symm) (by simp)) '' v).Subsingleton →
        ∃ w ∈ irreducibleComponents ↥(F.pullback t).curve.total, w ≠ v) :
    ∃ g : Y ⟶ V, c ≫ g = F.map ∧ g ≫ q = p := by
  have hdich := (contraction_forgotten_mark_fibre_properties F hgenus p c hc hcapp hchar hnotall).2
  -- Isomorphism on sections for `c`, obtained by base-changing along `𝟙 S`.
  have hci : ∀ U : Y.Opens, IsIso (c.app U) := by
    intro U
    set c1 : pullback F.curve.toBase (𝟙 S) ⟶ pullback p (𝟙 S) :=
      pullback.map F.curve.toBase (𝟙 S) p (𝟙 S) c (𝟙 _) (𝟙 _)
        (by simpa using hc.symm) (by simp) with hc1_def
    have : IsIso (pullback.fst F.curve.toBase (𝟙 S)) :=
      ⟨⟨pullback.lift (𝟙 _) F.curve.toBase (by simp),
        by ext <;> simp [pullback.condition], by simp⟩⟩
    have : IsIso (pullback.fst p (𝟙 S)) :=
      ⟨⟨pullback.lift (𝟙 _) p (by simp),
        by ext <;> simp [pullback.condition], by simp⟩⟩
    have hcomm : c1 ≫ pullback.fst p (𝟙 S) = pullback.fst F.curve.toBase (𝟙 S) ≫ c := by
      simp [hc1_def]
    have hcomp : c = inv (pullback.fst F.curve.toBase (𝟙 S)) ≫ c1 ≫ pullback.fst p (𝟙 S) := by
      rw [hcomm, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    rw [hcomp, Scheme.Hom.comp_app, Scheme.Hom.comp_app]
    have h1 : IsIso ((pullback.fst p (𝟙 S)).app U) :=
      Stacks.AlgebraicGeometry.Scheme.Hom.isIso_app_of_le_opensRange (pullback.fst p (𝟙 S))
        (fun y _ => ⟨(inv (pullback.fst p (𝟙 S))) y, by
          rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩)
    have h2 : IsIso (c1.app (pullback.fst p (𝟙 S) ⁻¹ᵁ U)) := hcapp (𝟙 S) _
    have h3 : IsIso ((inv (pullback.fst F.curve.toBase (𝟙 S))).app
        ((c1 ≫ pullback.fst p (𝟙 S)) ⁻¹ᵁ U)) :=
      Stacks.AlgebraicGeometry.Scheme.Hom.isIso_app_of_le_opensRange
        (inv (pullback.fst F.curve.toBase (𝟙 S)))
        (fun y _ => ⟨(inv (inv (pullback.fst F.curve.toBase (𝟙 S)))) y, by
          rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩)
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (@IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2) h3
  -- The set-theoretic factorization property: `c a = c b → F.map a = F.map b`.
  have hh : Function.FactorsThrough ⇑F.map ⇑c := by
    intro a b hab
    obtain ⟨w, hwfst, hwsnd⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback a b hab
    set K := AlgebraicClosure ((Limits.pullback c c).residueField w) with hKdef
    set ua : Spec (.of K) ⟶ F.curve.total :=
      (Limits.pullback c c).fromSpecAlgebraicClosure w ≫ Limits.pullback.fst c c with huadef
    set ub : Spec (.of K) ⟶ F.curve.total :=
      (Limits.pullback c c).fromSpecAlgebraicClosure w ≫ Limits.pullback.snd c c with hubdef
    have hua : ua (IsLocalRing.closedPoint K) = a := by
      have h2 : (Limits.pullback c c).fromSpecAlgebraicClosure w (IsLocalRing.closedPoint K) = w :=
        Scheme.fromSpecAlgebraicClosure_apply _ w _
      calc ua (IsLocalRing.closedPoint K)
          = Limits.pullback.fst c c
              ((Limits.pullback c c).fromSpecAlgebraicClosure w (IsLocalRing.closedPoint K)) := rfl
        _ = Limits.pullback.fst c c w := congrArg (⇑(Limits.pullback.fst c c)) h2
        _ = a := hwfst
    have hub : ub (IsLocalRing.closedPoint K) = b := by
      have h2 : (Limits.pullback c c).fromSpecAlgebraicClosure w (IsLocalRing.closedPoint K) = w :=
        Scheme.fromSpecAlgebraicClosure_apply _ w _
      calc ub (IsLocalRing.closedPoint K)
          = Limits.pullback.snd c c
              ((Limits.pullback c c).fromSpecAlgebraicClosure w (IsLocalRing.closedPoint K)) := rfl
        _ = Limits.pullback.snd c c w := congrArg (⇑(Limits.pullback.snd c c)) h2
        _ = b := hwsnd
    set t : Spec (.of K) ⟶ S := ua ≫ F.curve.toBase with htdef
    have hcond : ua ≫ c = ub ≫ c := by
      rw [huadef, hubdef, Category.assoc, Category.assoc, Limits.pullback.condition]
    have hubase : ub ≫ F.curve.toBase = t := by
      rw [htdef]
      calc ub ≫ F.curve.toBase = (ub ≫ c) ≫ p := by rw [← hc, ← Category.assoc]
        _ = (ua ≫ c) ≫ p := by rw [← hcond]
        _ = ua ≫ F.curve.toBase := by rw [Category.assoc, hc]
    set uaT : Spec (.of K) ⟶ Limits.pullback F.curve.toBase t :=
      Limits.pullback.lift ua (𝟙 _) (by rw [Category.id_comp, htdef]) with huaTdef
    set ubT : Spec (.of K) ⟶ Limits.pullback F.curve.toBase t :=
      Limits.pullback.lift ub (𝟙 _) (by rw [Category.id_comp]; exact hubase) with hubTdef
    set aT : ↥(Limits.pullback F.curve.toBase t) := uaT (IsLocalRing.closedPoint K) with haTdef
    set bT : ↥(Limits.pullback F.curve.toBase t) := ubT (IsLocalRing.closedPoint K) with hbTdef
    have haTfst : Limits.pullback.fst F.curve.toBase t aT = a := by
      have h : (uaT ≫ Limits.pullback.fst F.curve.toBase t) (IsLocalRing.closedPoint K) = a := by
        rw [huaTdef, Limits.pullback.lift_fst]
        exact hua
      exact (Scheme.Hom.comp_apply uaT (Limits.pullback.fst F.curve.toBase t)
        (IsLocalRing.closedPoint K)).symm.trans h
    have hbTfst : Limits.pullback.fst F.curve.toBase t bT = b := by
      have h : (ubT ≫ Limits.pullback.fst F.curve.toBase t) (IsLocalRing.closedPoint K) = b := by
        rw [hubTdef, Limits.pullback.lift_fst]
        exact hub
      exact (Scheme.Hom.comp_apply ubT (Limits.pullback.fst F.curve.toBase t)
        (IsLocalRing.closedPoint K)).symm.trans h
    set rt : Limits.pullback F.curve.toBase t ⟶ Limits.pullback p t :=
      pullback.map F.curve.toBase t p t c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp) with hrtdef
    have hga : uaT ≫ rt = ubT ≫ rt := by
      apply Limits.pullback.hom_ext (f := p) (g := t)
      · have e1 : (uaT ≫ rt) ≫ Limits.pullback.fst p t = ua ≫ c := by
          rw [Category.assoc, hrtdef, Stacks.CategoryTheory.Limits.pullback.map_fst,
            ← Category.assoc, huaTdef, Limits.pullback.lift_fst]
        have e2 : (ubT ≫ rt) ≫ Limits.pullback.fst p t = ub ≫ c := by
          rw [Category.assoc, hrtdef, Stacks.CategoryTheory.Limits.pullback.map_fst,
            ← Category.assoc, hubTdef, Limits.pullback.lift_fst]
        rw [e1, e2]
        exact hcond
      · have e1 : (uaT ≫ rt) ≫ Limits.pullback.snd p t = 𝟙 _ := by
          rw [Category.assoc, hrtdef, Stacks.CategoryTheory.Limits.pullback.map_snd,
            ← Category.assoc, huaTdef, Limits.pullback.lift_snd]
          simp
        have e2 : (ubT ≫ rt) ≫ Limits.pullback.snd p t = 𝟙 _ := by
          rw [Category.assoc, hrtdef, Stacks.CategoryTheory.Limits.pullback.map_snd,
            ← Category.assoc, hubTdef, Limits.pullback.lift_snd]
          simp
        rw [e1, e2]
    have hrt : rt aT = rt bT := by
      have h := congrArg (fun φ : Spec (.of K) ⟶ Limits.pullback p t =>
        φ (IsLocalRing.closedPoint K)) hga
      exact (Scheme.Hom.comp_apply uaT rt (IsLocalRing.closedPoint K)).symm.trans
        (h.trans (Scheme.Hom.comp_apply ubT rt (IsLocalRing.closedPoint K)))
    -- The fibre-level statement: `(F.pullback t).map aT = (F.pullback t).map bT`.
    have hmapT : (F.pullback t).map aT = (F.pullback t).map bT := by
      have hdichₜ := hdich K t
      dsimp only at hdichₜ
      rcases hdichₜ with ⟨hcase, -, hthird⟩
      rcases hcase with hiso | ⟨E, hE, hEmark, hEspec⟩
      · -- `rₜ` is an isomorphism; then `aT = bT`.
        have : IsIso rt := hiso
        have hinj : Function.Injective rt := (Scheme.homeoOfIso (asIso rt)).injective
        have habT : aT = bT := hinj hrt
        rw [habT]
      · -- Exceptional component `E`: get the point `p₀` and the complement isomorphism.
        obtain ⟨p₀, hp₀, hpre, hsub, hisoU⟩ := hthird E hE hEmark hEspec
        have hpre' : ⇑rt ⁻¹' {p₀} = E := hpre
        by_cases hz : rt aT = p₀
        · -- Both points lie in `E`: `Fₜ.map` is constant there.
          have haE : aT ∈ E := by
            rw [← hpre']
            change rt aT ∈ ({p₀} : Set ↥(Limits.pullback p t))
            rw [hz]
            exact Set.mem_singleton _
          have hbE : bT ∈ E := by
            rw [← hpre']
            change rt bT ∈ ({p₀} : Set ↥(Limits.pullback p t))
            rw [← hrt, hz]
            exact Set.mem_singleton _
          exact hE.subsingleton_image (Set.mem_image_of_mem _ haE) (Set.mem_image_of_mem _ hbE)
        · -- Both points avoid `{p₀}`: `rₜ` is an isomorphism there, so `aT = bT`.
          have h1U : rt aT ∈ ({p₀}ᶜ : Set ↥(Limits.pullback p t)) := hz
          have h2U : rt bT ∈ ({p₀}ᶜ : Set ↥(Limits.pullback p t)) := by
            rw [← hrt]
            exact h1U
          let U : (Limits.pullback p t).Opens := ⟨{p₀}ᶜ, hp₀.isOpen_compl⟩
          have : IsIso (pullback.snd rt U.ι) := hisoU
          have hfac : rt ∣_ U =
              (pullbackRestrictIsoRestrict rt U).inv ≫ pullback.snd rt U.ι := by
            rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict rt U, ← Category.assoc,
              Iso.inv_hom_id, Category.id_comp]
          have : IsIso (rt ∣_ U) := by rw [hfac]; infer_instance
          let a₁ : (rt ⁻¹ᵁ U).toScheme := ⟨aT, h1U⟩
          let a₂ : (rt ⁻¹ᵁ U).toScheme := ⟨bT, h2U⟩
          have himg12 : (rt ∣_ U) a₁ = (rt ∣_ U) a₂ := Subtype.ext (by
            simpa [morphismRestrict_base_coe] using hrt)
          have habT : aT = bT :=
            congrArg Subtype.val ((Scheme.homeoOfIso (asIso (rt ∣_ U))).injective himg12)
          rw [habT]
    -- Transport back to `F.map a = F.map b`.
    have e1 : F.map a = Limits.pullback.fst q t ((F.pullback t).map aT) := by
      have h := congrArg (fun φ : (F.pullback t).curve.total ⟶ V => φ aT) (F.pullback_map_fst t)
      exact (congrArg (⇑F.map) haTfst.symm).trans
        ((Scheme.Hom.comp_apply (Limits.pullback.fst F.curve.toBase t) F.map aT).symm.trans
          (h.symm.trans (Scheme.Hom.comp_apply (F.pullback t).map (Limits.pullback.fst q t) aT)))
    have e2 : F.map b = Limits.pullback.fst q t ((F.pullback t).map bT) := by
      have h := congrArg (fun φ : (F.pullback t).curve.total ⟶ V => φ bT) (F.pullback_map_fst t)
      exact (congrArg (⇑F.map) hbTfst.symm).trans
        ((Scheme.Hom.comp_apply (Limits.pullback.fst F.curve.toBase t) F.map bT).symm.trans
          (h.symm.trans (Scheme.Hom.comp_apply (F.pullback t).map (Limits.pullback.fst q t) bT)))
    rw [e1, e2, hmapT]
  -- Universally closed (proper) and surjective: descent applies.
  have : IsProper (c ≫ p) := by
    rw [hc]
    infer_instance
  have : IsProper c := IsProper.of_comp c p
  have : UniversallyClosed c := inferInstance
  set hq : Topology.IsQuotientMap ⇑c :=
    (Scheme.Hom.isClosedMap c).isQuotientMap c.continuous c.surjective
  set g := c.descOfIsQuotientMap hq hci F.map hh
  refine ⟨g, AlgebraicGeometry.Scheme.Hom.comp_descOfIsQuotientMap c hq hci F.map hh, ?_⟩
  have e : F.map ≫ q = c ≫ p := by
    rw [F.w]
    exact hc.symm
  exact AlgebraicGeometry.Scheme.Hom.descOfIsQuotientMap_comp_eq c hq hci F.map hh e

end HodgeAtoms
