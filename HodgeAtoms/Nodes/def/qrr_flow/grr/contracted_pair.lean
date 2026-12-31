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
import HodgeAtoms.Nodes.«def».qrr_flow.grr.contraction_desc
public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Distinct markings with the same contracted image force an exceptional component on each geometric fibre. -/
theorem qrrExceptionalMark {V S : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    {F : PrestableMap q n} {G : PrestableMap q m} {x : Fin n}
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    {y : Fin n} (hne : x ≠ y) (hxy : F.curve.marking x ≫ ρ = F.curve.marking y ≫ ρ)
    (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S) :
    ∃ (E : Set (F.pullback t).curve.total) (h : (F.pullback t).IsContractedComponent E),
        {(F.pullback t).curve.marking x (IsLocalRing.closedPoint K)} ⊆ E ∧
        specialPointCount (F.pullback t).curve h.mem_irreducibleComponents.1.genericPoint = 3 := by
  apply ((isForgottenMarkFiberContraction_iff F G x ρ hρ).mp hfiber K t).2.1.mpr
  let rt : (F.pullback t).curve.total ⟶ (G.pullback t).curve.total :=
    pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
      (by simpa using hρ.symm) (by simp)
  intro hi
  have : IsIso rt := hi
  have hmaps_fst :
      rt ≫ pullback.fst G.curve.toBase t =
        pullback.fst F.curve.toBase t ≫ ρ := by
    change pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
        (by simpa using hρ.symm) (by simp) ≫ pullback.fst G.curve.toBase t =
      pullback.fst F.curve.toBase t ≫ ρ
    exact Limits.pullback.lift_fst _ _ _
  have hmaps_snd :
      rt ≫ pullback.snd G.curve.toBase t = pullback.snd F.curve.toBase t := by
    change pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
        (by simpa using hρ.symm) (by simp) ≫ pullback.snd G.curve.toBase t =
      pullback.snd F.curve.toBase t
    exact Limits.pullback.lift_snd _ _ _
  have hrt_marks : ∀ c d : Fin n, F.curve.marking c ≫ ρ = F.curve.marking d ≫ ρ →
      (F.pullback t).curve.marking c ≫ rt =
        (F.pullback t).curve.marking d ≫ rt := by
    intro c d hcd
    apply Limits.pullback.hom_ext (f := G.curve.toBase) (g := t)
    · refine (Category.assoc ((F.pullback t).curve.marking c) rt
          (pullback.fst G.curve.toBase t)).trans ?_
      refine (congrArg (fun k => (F.pullback t).curve.marking c ≫ k) hmaps_fst).trans ?_
      refine (Category.assoc ((F.pullback t).curve.marking c)
          (pullback.fst F.curve.toBase t) ρ).symm.trans ?_
      refine (congrArg (fun k => k ≫ ρ)
        (PointedPrestableFamily.pullback_marking_fst (P := F.curve) t c)).trans ?_
      refine (Category.assoc t (F.curve.marking c) ρ).trans ?_
      refine (congrArg (fun k => t ≫ k) hcd).trans ?_
      refine (Category.assoc t (F.curve.marking d) ρ).symm.trans ?_
      refine (congrArg (fun k => k ≫ ρ)
        (PointedPrestableFamily.pullback_marking_fst (P := F.curve) t d).symm).trans ?_
      refine (Category.assoc ((F.pullback t).curve.marking d)
          (pullback.fst F.curve.toBase t) ρ).trans ?_
      exact ((Category.assoc ((F.pullback t).curve.marking d) rt
          (pullback.fst G.curve.toBase t)).trans
        (congrArg (fun k => (F.pullback t).curve.marking d ≫ k) hmaps_fst)).symm
    · refine (Category.assoc ((F.pullback t).curve.marking c) rt
          (pullback.snd G.curve.toBase t)).trans ?_
      refine (congrArg (fun k => (F.pullback t).curve.marking c ≫ k) hmaps_snd).trans ?_
      refine (PointedPrestableFamily.pullback_marking_snd (P := F.curve) t c).trans ?_
      refine (PointedPrestableFamily.pullback_marking_snd (P := F.curve) t d).symm.trans ?_
      refine (congrArg (fun k => (F.pullback t).curve.marking d ≫ k) hmaps_snd.symm).trans ?_
      exact (Category.assoc ((F.pullback t).curve.marking d) rt
          (pullback.snd G.curve.toBase t)).symm
  have eq := (cancel_mono rt).mp (hrt_marks x y hxy)
  exact (F.pullback t).curve.marking_apply_ne hne (IsLocalRing.closedPoint K)
    (congrArg (fun a : Spec (.of K) ⟶ (F.pullback t).curve.total => a (IsLocalRing.closedPoint K)) eq)

/-- The contraction of a family is constant on an exceptional component of a geometric fibre after projection to the original target. -/
theorem qrrExceptionalConstant {V S : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    {F : PrestableMap q n} {G : PrestableMap q m} {x : Fin n}
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    {K : Type u} [Field K] [IsAlgClosed K] {t : Spec (.of K) ⟶ S}
    {E : Set (F.pullback t).curve.total} (h : (F.pullback t).IsContractedComponent E)
    (hx : {(F.pullback t).curve.marking x (IsLocalRing.closedPoint K)} ⊆ E)
    (hn : specialPointCount (F.pullback t).curve h.mem_irreducibleComponents.1.genericPoint = 3) :
    Set.Subsingleton ((pullback.fst F.curve.toBase t ≫ ρ) '' E) := by
  obtain ⟨_,_,_,hs,_⟩ := ((isForgottenMarkFiberContraction_iff F G x ρ hρ).mp
    hfiber K t).2.2 E h hx hn
  rw [← Stacks.CategoryTheory.Limits.pullback.map_fst F.curve.toBase t G.curve.toBase t
    ρ (𝟙 _) (𝟙 _) (by simpa using hρ.symm) (by simp)]
  exact (Set.image_image _ _ _ ▸ hs.image (pullback.fst G.curve.toBase t) :
    Set.Subsingleton (_ '' E))

/-- A map of curves identifying the exceptional components induces a map of contractions and detects descent through the larger contraction. -/
theorem qrrContractedPair {V S : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    {F : PrestableMap q n} {G : PrestableMap q m} {x : Fin n}
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    {y : Fin n} (hne : x ≠ y) (hxy : F.curve.marking x ≫ ρ = F.curve.marking y ≫ ρ)
    {k l : ℕ} {P : PrestableMap q k} {Q : PrestableMap q l} {w : Fin k}
    {σ : P.curve.total ⟶ Q.curve.total} {hσ : σ ≫ Q.curve.toBase = P.curve.toBase}
    (hσf : IsForgottenMarkFiberContraction P Q w σ hσ)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (hP : Stack.GenusZero P.curve.toBase) (hQ : Stack.GenusZero Q.curve.toBase)
    (j : F.curve.total ⟶ P.curve.total)
    (he : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
      (E : Set (F.pullback t).curve.total) (h : (F.pullback t).IsContractedComponent E),
      {(F.pullback t).curve.marking x (IsLocalRing.closedPoint K)} ⊆ E →
      specialPointCount (F.pullback t).curve h.mem_irreducibleComponents.1.genericPoint = 3 →
      ∃ (D : Set (P.pullback t).curve.total) (hd : (P.pullback t).IsContractedComponent D),
        {(P.pullback t).curve.marking w (IsLocalRing.closedPoint K)} ⊆ D ∧
        specialPointCount (P.pullback t).curve hd.mem_irreducibleComponents.1.genericPoint = 3 ∧
        pullback.fst P.curve.toBase t '' D = (pullback.fst F.curve.toBase t ≫ j) '' E) :
    (∃! g : G.curve.total ⟶ Q.curve.total, ρ ≫ g = j ≫ σ) ∧
    ∀ (Z : Scheme.{u}) (f : P.curve.total ⟶ Z) (a : G.curve.total ⟶ Z), j ≫ f = ρ ≫ a →
      ∃! g : Q.curve.total ⟶ Z, σ ≫ g = f := by
  constructor
  · apply qrrContractionDesc hfiber _ hF hG
    intro K _ _ t
    obtain ⟨E,h,hx,hn⟩ := qrrExceptionalMark hfiber hne hxy K t
    obtain ⟨D,d,hw,hm,eq⟩ := he K t E h hx hn
    refine ⟨E,h,hx,hn,?_⟩
    have hsub := qrrExceptionalConstant hσf (t := t) d hw hm
    rw [← Category.assoc]
    have key (u) (hu : u ∈ E) :
        ((pullback.fst F.curve.toBase t ≫ j) ≫ σ) u ∈ (pullback.fst P.curve.toBase t ≫ σ) '' D := by
      have hm := Set.mem_image_of_mem (⇑(pullback.fst F.curve.toBase t ≫ j)) hu
      rw [← eq] at hm
      obtain ⟨v,hv,e⟩ := hm
      exact ⟨v,hv,congrArg (⇑σ) e⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    exact hsub (key u hu) (key v hv)
  · intro Z f a ha
    apply qrrContractionDesc hσf _ hP hQ
    intro K _ _ t
    obtain ⟨E,h,hx,hn⟩ := qrrExceptionalMark hfiber hne hxy K t
    obtain ⟨D,d,hw,hm,eq⟩ := he K t E h hx hn
    refine ⟨D,d,hw,hm,?_⟩
    have aux := (qrrExceptionalConstant hfiber (t := t) h hx hn).image a
    have key (u) (hu : u ∈ D) :
        (pullback.fst P.curve.toBase t ≫ f) u ∈ a '' ((pullback.fst F.curve.toBase t ≫ ρ) '' E) := by
      have hm := Set.mem_image_of_mem (⇑(pullback.fst P.curve.toBase t)) hu
      rw [eq] at hm
      obtain ⟨v,hv,e⟩ := hm
      refine ⟨_,⟨v,hv,rfl⟩,?_⟩
      have k := congrArg (⇑f) e
      change ((pullback.fst F.curve.toBase t ≫ j) ≫ f) v = _ at k
      rw [Category.assoc,ha,← Category.assoc] at k
      exact k
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    exact aux (key u hu) (key v hv)

end HodgeAtoms
