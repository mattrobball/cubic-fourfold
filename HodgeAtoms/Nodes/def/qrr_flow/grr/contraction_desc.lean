module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
import TauCeti.AlgebraicGeometry.Descent.Contraction
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api

import StacksFrontier.AlgebraicGeometry.F6Rank147.ContractionUniversalProperty
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Pullback.Carrier
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A morphism constant on the exceptional component is constant on fibres of the contraction over a geometric point. -/
theorem qrrFiberConstant {V S Z : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    {F : PrestableMap q n} {G : PrestableMap q m} {x : Fin n}
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    (f : F.curve.total ⟶ Z)
    (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
    (he : ∃ (E : Set (F.pullback t).curve.total) (h : (F.pullback t).IsContractedComponent E),
        {(F.pullback t).curve.marking x (IsLocalRing.closedPoint K)} ⊆ E ∧
        specialPointCount (F.pullback t).curve h.mem_irreducibleComponents.1.genericPoint = 3 ∧
        Set.Subsingleton ((pullback.fst F.curve.toBase t ≫ f) '' E)) :
    Function.FactorsThrough (pullback.fst F.curve.toBase t ≫ f)
      (pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
        (by simpa using hρ.symm) (by simp)) := by
  obtain ⟨E,h,hx,hn,hc⟩ := he
  obtain ⟨p,hp,hpre,-,hi⟩ := ((isForgottenMarkFiberContraction_iff F G x ρ hρ).mp
    hfiber K t).2.2 E h hx hn
  let rt : (F.pullback t).curve.total ⟶ (G.pullback t).curve.total := pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
    (by simpa using hρ.symm) (by simp)
  let U : (G.pullback t).curve.total.Opens := ⟨{p}ᶜ,hp.isOpen_compl⟩
  apply Stacks.AlgebraicGeometry.factorsThrough_of_isIso_morphismRestrict_compl rt _ p hp
  · have : IsIso (pullback.snd rt U.ι) := hi
    show IsIso ((pullbackRestrictIsoRestrict rt U).inv ≫ pullback.snd rt U.ι)
    infer_instance
  · refine ⟨_,fun z hz => hc (Set.mem_image_of_mem _ ?_) (Set.mem_image_of_mem _ (hx rfl))⟩
    rw [← hpre]
    exact hz

/-- A morphism constant on the exceptional component of each geometric fibre descends along a genus-zero contraction. -/
theorem qrrContractionDesc {V S Z : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    {F : PrestableMap q n} {G : PrestableMap q m} {x : Fin n}
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    (f : F.curve.total ⟶ Z)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (hcst : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S),
      ∃ (E : Set (F.pullback t).curve.total) (h : (F.pullback t).IsContractedComponent E),
        {(F.pullback t).curve.marking x (IsLocalRing.closedPoint K)} ⊆ E ∧
        specialPointCount (F.pullback t).curve h.mem_irreducibleComponents.1.genericPoint = 3 ∧
        Set.Subsingleton ((pullback.fst F.curve.toBase t ≫ f) '' E)) :
    ∃! g : G.curve.total ⟶ Z, ρ ≫ g = f := by
  have hh : Function.FactorsThrough f ρ := by
    intro a b hab
    obtain ⟨w, hwfst, hwsnd⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback a b hab
    set K := AlgebraicClosure ((Limits.pullback ρ ρ).residueField w) with hKdef
    set u : Spec (.of K) ⟶ Limits.pullback ρ ρ :=
      (Limits.pullback ρ ρ).fromSpecAlgebraicClosure w with hudef
    set ua : Spec (.of K) ⟶ F.curve.total := u ≫ Limits.pullback.fst ρ ρ with huadef
    set ub : Spec (.of K) ⟶ F.curve.total := u ≫ Limits.pullback.snd ρ ρ with hubdef
    have hua : ua (IsLocalRing.closedPoint K) = a := by
      have h2 : u (IsLocalRing.closedPoint K) = w := by
        rw [hudef]
        exact Scheme.fromSpecAlgebraicClosure_apply _ w _
      calc ua (IsLocalRing.closedPoint K)
          = Limits.pullback.fst ρ ρ (u (IsLocalRing.closedPoint K)) := rfl
        _ = Limits.pullback.fst ρ ρ w := congrArg (⇑(Limits.pullback.fst ρ ρ)) h2
        _ = a := hwfst
    have hub : ub (IsLocalRing.closedPoint K) = b := by
      have h2 : u (IsLocalRing.closedPoint K) = w := by
        rw [hudef]
        exact Scheme.fromSpecAlgebraicClosure_apply _ w _
      calc ub (IsLocalRing.closedPoint K)
          = Limits.pullback.snd ρ ρ (u (IsLocalRing.closedPoint K)) := rfl
        _ = Limits.pullback.snd ρ ρ w := congrArg (⇑(Limits.pullback.snd ρ ρ)) h2
        _ = b := hwsnd
    set t : Spec (.of K) ⟶ S := ua ≫ F.curve.toBase with htdef
    have hcond : ua ≫ ρ = ub ≫ ρ := by
      rw [huadef, hubdef, Category.assoc, Category.assoc, Limits.pullback.condition]
    have hubase : ub ≫ F.curve.toBase = t := by
      have h1 : ub ≫ F.curve.toBase = (ub ≫ ρ) ≫ G.curve.toBase :=
        ((CategoryTheory.Category.assoc ub ρ G.curve.toBase).trans
          (congrArg (ub ≫ ·) hρ)).symm
      have h2 : ua ≫ F.curve.toBase = (ua ≫ ρ) ≫ G.curve.toBase :=
        ((CategoryTheory.Category.assoc ua ρ G.curve.toBase).trans
          (congrArg (ua ≫ ·) hρ)).symm
      rw [htdef, h2, hcond]
      exact h1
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
      exact h
    have hbTfst : Limits.pullback.fst F.curve.toBase t bT = b := by
      have h : (ubT ≫ Limits.pullback.fst F.curve.toBase t) (IsLocalRing.closedPoint K) = b := by
        rw [hubTdef, Limits.pullback.lift_fst]
        exact hub
      exact h
    set rt : Limits.pullback F.curve.toBase t ⟶ Limits.pullback G.curve.toBase t :=
      pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
        (by simpa using hρ.symm) (by simp) with hrtdef
    have hga : uaT ≫ rt = ubT ≫ rt := by
      apply Limits.pullback.hom_ext (f := G.curve.toBase) (g := t)
      · have e1 : (uaT ≫ rt) ≫ Limits.pullback.fst G.curve.toBase t = ua ≫ ρ := by
          rw [Category.assoc, hrtdef, Stacks.CategoryTheory.Limits.pullback.map_fst, ← Category.assoc, huaTdef,
            Limits.pullback.lift_fst]
        have e2 : (ubT ≫ rt) ≫ Limits.pullback.fst G.curve.toBase t = ub ≫ ρ := by
          rw [Category.assoc, hrtdef, Stacks.CategoryTheory.Limits.pullback.map_fst, ← Category.assoc, hubTdef,
            Limits.pullback.lift_fst]
        rw [e1, e2]
        exact hcond
      · have e1 : (uaT ≫ rt) ≫ Limits.pullback.snd G.curve.toBase t = 𝟙 _ := by
          rw [Category.assoc, hrtdef, Stacks.CategoryTheory.Limits.pullback.map_snd, ← Category.assoc, huaTdef,
            Limits.pullback.lift_snd]
          simp
        have e2 : (ubT ≫ rt) ≫ Limits.pullback.snd G.curve.toBase t = 𝟙 _ := by
          rw [Category.assoc, hrtdef, Stacks.CategoryTheory.Limits.pullback.map_snd, ← Category.assoc, hubTdef,
            Limits.pullback.lift_snd]
          simp
        rw [e1, e2]
    have hrt : rt aT = rt bT := by
      have h := congrArg (fun φ : Spec (.of K) ⟶ Limits.pullback G.curve.toBase t =>
        φ (IsLocalRing.closedPoint K)) hga
      exact h
    have h := qrrFiberConstant hfiber f K t (hcst K t) hrt
    change f (pullback.fst F.curve.toBase t aT) = f (pullback.fst F.curve.toBase t bT) at h
    rwa [haTfst,hbTfst] at h
  have : IsProper ρ := by
    have : IsProper (ρ ≫ G.curve.toBase) := by rw [hρ]; infer_instance
    exact IsProper.of_comp ρ G.curve.toBase
  have hsurj : Function.Surjective ρ := isForgottenMarkFiberContraction_surjective hfiber
  have : Surjective ρ := ⟨hsurj⟩
  have hIso : IsIso (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit ρ) :=
    isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfiber hF hG
  have hc : ∀ U, IsIso (ρ.app U) :=
    fun U => Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit ρ hIso U
  have hq : Topology.IsQuotientMap ρ := ρ.isClosedMap.isQuotientMap ρ.continuous ρ.surjective
  exact ⟨_, Scheme.Hom.comp_descOfIsQuotientMap ρ hq hc f hh,
    fun _ e => Scheme.Hom.eq_descOfIsQuotientMap ρ hq hc f hh e⟩

end HodgeAtoms
