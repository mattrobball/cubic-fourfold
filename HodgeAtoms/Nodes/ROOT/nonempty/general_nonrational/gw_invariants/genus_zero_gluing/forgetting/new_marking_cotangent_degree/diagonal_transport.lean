module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkGeometricFiberDescription
import HodgeAtoms.Nodes.«def».concept.gw.irreducible_component_iso_of_scheme_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.SmoothAtIso
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BaseChangeTower
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Change the source of a geometric contraction by a pointed isomorphism. -/
@[blueprint "HodgeAtoms.Stack.extraMarkGeometricFiberDescription_precomp_iso"]
theorem extraMarkGeometricFiberDescription_precomp_iso
    {K : Type} [Field K] {n : ℕ}
    {X X' : PointedPrestableFamily (Spec (.of K)) (n+1)}
    {Y : PointedPrestableFamily (Spec (.of K)) n}
    {r : X.total ⟶ Y.total} {δ : Spec (.of K) ⟶ Y.total}
    (f : X'.total ≅ X.total) (hf : f.hom ≫ X.toBase = X'.toBase)
    (hm : ∀ i, X'.marking i ≫ f.hom = X.marking i)
    (h : ExtraMarkGeometricFiberDescription X Y r δ 0 Fin.succ
      (fun _ {_Z} e A => e ≫ r = e ≫ X.toBase ≫ δ ∧
        (δ (IsLocalRing.closedPoint K) ∉ Y.toBase.smoothLocus →
          ∃ (a b : X.total), a ≠ b ∧ A = {a,b} ∧
            a ∉ X.toBase.smoothLocus ∧ b ∉ X.toBase.smoothLocus))) :
    ExtraMarkGeometricFiberDescription X' Y (f.hom ≫ r) δ 0 Fin.succ
      (fun _ {_Z} e A => e ≫ f.hom ≫ r = e ≫ X'.toBase ≫ δ ∧
        (δ (IsLocalRing.closedPoint K) ∉ Y.toBase.smoothLocus →
          ∃ (a b : X'.total), a ≠ b ∧ A = {a,b} ∧
            a ∉ X'.toBase.smoothLocus ∧ b ∉ X'.toBase.smoothLocus)) := by
  refine ⟨fun hp => by have := h.isIso_of_smooth_unmarked hp; infer_instance, ?_⟩
  intro k p hp
  have := X.prestableFamily
  have := X'.prestableFamily
  have := isNoetherian_of_finiteType X.toBase
  have := isNoetherian_of_finiteType X'.toBase
  have := isReduced_of_prestableFamily_field K X.toBase
  have := isReduced_of_prestableFamily_field K X'.toBase
  obtain ⟨E,hE,hcl,⟨u,hu⟩,hm0,hpre,hi,hrem,hn,he,hpair⟩ := h.exceptional hp
  let D := f.hom ⁻¹' E
  have hD : D ∈ irreducibleComponents X'.total :=
    Stacks.AlgebraicGeometry.preimage_mem_irreducibleComponents_of_iso f hE
  have inj : Function.Injective f.hom := (Scheme.homeoOfIso f).injective
  have sur : Function.Surjective f.hom := (Scheme.homeoOfIso f).surjective
  have him : f.hom '' D = E := Set.image_preimage_eq E sur
  have red {V : Scheme.{0}} [IsNoetherian V] [IsReduced V]
      {Z : Set V} (hz : Z ∈ irreducibleComponents V) :
      IsReduced (V.irreducibleComponent Z hz) := by
    unfold Scheme.irreducibleComponent
    rw [Scheme.irreducibleComponentIdeal_def]
    exact Scheme.Hom.isReduced_image _
  obtain ⟨j,hj⟩ := irreducibleComponentIso_of_scheme_iso f ⟨D,hD⟩ ⟨E,hE⟩
    him.symm (red hD) (red hE)
  let A := E ∩ ⋃ Z : {Z : Set X.total // Z ∈ irreducibleComponents X.total ∧ Z ≠ E}, Z.1
  let B := D ∩ ⋃ Z : {Z : Set X'.total // Z ∈ irreducibleComponents X'.total ∧ Z ≠ D}, Z.1
  have hBA : B = f.hom ⁻¹' A := by
    ext x
    refine and_congr_right fun _ => ?_
    constructor
    · intro hx
      obtain ⟨⟨Z,hZ,hne⟩,hx⟩ := Set.mem_iUnion.mp hx
      have hz : f.hom '' Z ≠ E := fun eq => hne ((Set.preimage_image_eq Z inj).symm.trans
        (congrArg (fun s => f.hom ⁻¹' s) eq))
      exact Set.mem_iUnion.mpr ⟨⟨f.hom '' Z,
        Stacks.AlgebraicGeometry.image_mem_irreducibleComponents_of_iso f hZ,hz⟩, x,hx,rfl⟩
    · intro hx
      obtain ⟨⟨Z,hZ,hne⟩,hx⟩ := Set.mem_iUnion.mp hx
      have hz : f.hom ⁻¹' Z ≠ D := fun eq => hne ((Set.image_preimage_eq Z sur).symm.trans
        ((congrArg (fun s => f.hom '' s) eq).trans him))
      exact Set.mem_iUnion.mpr ⟨⟨f.hom ⁻¹' Z,
        Stacks.AlgebraicGeometry.preimage_mem_irreducibleComponents_of_iso f hZ,hz⟩, hx⟩
  have hc : B.ncard = A.ncard := by
    rw [← Set.ncard_image_of_injective B inj, hBA, Set.image_preimage_eq A sur]
  have mark (i : Fin (n+1)) (h : X.marking i k ∈ E) : X'.marking i k ∈ D := by
    change f.hom (X'.marking i k) ∈ E
    change (X'.marking i ≫ f.hom) k ∈ E
    rw [hm]
    exact h
  refine ⟨D,hD,hcl,⟨j ≪≫ u,?_⟩,mark _ hm0,?_,?_,?_,fun h => hc.trans (hn h),?_,?_⟩
  · rw [Iso.trans_hom, Category.assoc, hu, ← Category.assoc, hj, Category.assoc _ f.hom X.toBase, hf]
  · exact congrArg (fun s => f.hom ⁻¹' s) hpre
  · let U : Y.total.Opens := ⟨{p}ᶜ,hcl.isOpen_compl⟩
    let m := pullback.map (f.hom ≫ r) U.ι r U.ι f.hom (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id]) (by simp)
    have eq : m ≫ pullback.snd r U.ι = pullback.snd (f.hom ≫ r) U.ι := by
      unfold m
      rw [Stacks.CategoryTheory.Limits.pullback.map_snd, Category.comp_id]
    change IsIso (pullback.snd (f.hom ≫ r) U.ι)
    rw [← eq]
    have : IsIso (pullback.snd r U.ι) := hi
    infer_instance
  · intro i h
    exact ⟨mark _ (hrem i h).1, hc.trans (hrem i h).2⟩
  · rw [← Category.assoc, ← hj, Category.assoc, he, ← Category.assoc, ← Category.assoc,
      hj, Category.assoc _ f.hom X.toBase, hf, Category.assoc]
  · intro hns
    obtain ⟨a,b,hab,ha,ha',hb'⟩ := hpair hns
    have hs := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso
      f (Iso.refl _) X'.toBase X.toBase (by simpa using hf)
    have ns (x : X.total) (hx : x ∉ X.toBase.smoothLocus) :
        f.inv x ∉ X'.toBase.smoothLocus := by
      rw [hs]
      change f.hom (f.inv x) ∉ X.toBase.smoothLocus
      rwa [Scheme.inv_hom_apply]
    refine ⟨f.inv a, f.inv b, (Scheme.homeoOfIso f.symm).injective.ne hab, ?_, ns a ha', ns b hb'⟩
    change A = {a,b} at ha
    change B = _
    rw [hBA, ha]
    ext x
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← inj.eq_iff (a := x) (b := f.inv a), ← inj.eq_iff (a := x) (b := f.inv b),
      Scheme.inv_hom_apply, Scheme.inv_hom_apply]

end HodgeAtoms.Stack
