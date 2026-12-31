module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

/-- A free and transitive action over `Q` of a flat, locally finitely presented group, with
local sections for the Zariski topology of `Q`, makes `E ⟶ Q` an fppf torsor. -/
theorem isFppfGTorsor_of_local_sections {S : Scheme.{u}} {G Q E : Over S} [GrpObj G]
    [ModObj G E] (π : E ⟶ Q) [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (actOver : γ[G, E] ≫ π = snd G E ≫ π)
    (free : ∀ (X : Over S) (v w : X ⟶ E), v ≫ π = w ≫ π → ∃! g : X ⟶ G, lift g v ≫ γ[G, E] = w)
    (hsec : ∀ q : Q.left, ∃ V : Q.left.Opens, q ∈ V ∧
      ∃ σ : V.toScheme ⟶ E.left, σ ≫ π.left = V.ι) :
    IsFppfGTorsor (G := G) π := by
  choose V hqV σ hσ using hsec
  have hcover : ⨆ q, V q = ⊤ :=
    eq_top_iff.mpr fun q _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨q, hqV q⟩
  have hsurj : Surjective π.left := ⟨fun q => by
    exact ⟨σ q ⟨q, hqV q⟩,
      congrArg (fun k : (V q).toScheme ⟶ Q.left => k ⟨q, hqV q⟩) (hσ q)⟩⟩
  have hlocal : ∀ q, Flat (π.left ∣_ V q) ∧ LocallyOfFinitePresentation (π.left ∣_ V q) := by
    intro q
    let W : Over S := Over.mk ((V q).ι ≫ Q.hom)
    let j : W ⟶ Q := Over.homMk (V q).ι rfl
    let s : W ⟶ E := Over.homMk (σ q) (by
      change σ q ≫ E.hom = (V q).ι ≫ Q.hom
      rw [← hσ q, Category.assoc, Over.w π])
    have hs : s ≫ π = j := Over.OverMorphism.ext (hσ q)
    let a : G ⊗ W ⟶ E := lift (fst G W) (snd G W ≫ s) ≫ γ[G, E]
    have ha : a ≫ π = snd G W ≫ j := by
      simp only [a, Category.assoc, actOver, lift_snd_assoc, hs]
    have huniv (t : PullbackCone π j) :
        ∃ m : t.pt ⟶ G ⊗ W, m ≫ a = t.fst ∧ m ≫ snd G W = t.snd ∧
          ∀ m' : t.pt ⟶ G ⊗ W, m' ≫ a = t.fst → m' ≫ snd G W = t.snd → m' = m := by
      have hv : (t.snd ≫ s) ≫ π = t.fst ≫ π := by
        rw [Category.assoc, hs, t.condition]
      obtain ⟨g, hg, huniq⟩ := free t.pt (t.snd ≫ s) t.fst hv
      have hact : ∀ m' : t.pt ⟶ G ⊗ W,
          m' ≫ a = lift (m' ≫ fst G W) ((m' ≫ snd G W) ≫ s) ≫ γ[G, E] := fun m' => by
        simp only [a, ← Category.assoc, comp_lift]
      refine ⟨lift g t.snd, ?_, lift_snd _ _, fun m' h1 h2 => ?_⟩
      · rw [hact, lift_fst, lift_snd]
        exact hg
      · refine CartesianMonoidalCategory.hom_ext _ _ ?_ (h2.trans (lift_snd _ _).symm)
        rw [lift_fst]
        refine huniq _ ?_
        change lift (m' ≫ fst G W) (t.snd ≫ s) ≫ γ[G, E] = t.fst
        rw [← h2, ← hact, h1]
    have hpb : IsPullback a (snd G W) π j :=
      ⟨⟨ha⟩, ⟨PullbackCone.IsLimit.mk _ (fun t => (huniv t).choose)
        (fun t => (huniv t).choose_spec.1) (fun t => (huniv t).choose_spec.2.1)
        (fun t m h1 h2 => (huniv t).choose_spec.2.2 m h1 h2)⟩⟩
    have hpb' : IsPullback a.left (snd G W).left π.left (V q).ι := hpb.map (Over.forget S)
    obtain ⟨e, he⟩ : ∃ e : (G ⊗ W).left ≅ (π.left ⁻¹ᵁ V q).toScheme,
        e.hom ≫ π.left ∣_ V q = (snd G W).left :=
      ⟨_, IsPullback.isoIsPullback_hom_snd _ _ hpb'
        (isPullback_morphismRestrict π.left (V q)).flip⟩
    have hflat : Flat (snd G W).left := by
      rw [Over.snd_left]
      infer_instance
    have hlfp : LocallyOfFinitePresentation (snd G W).left := by
      rw [Over.snd_left]
      infer_instance
    have h' : π.left ∣_ V q = e.inv ≫ (snd G W).left := by
      rw [← he, e.inv_hom_id_assoc]
    constructor
    · rw [h']
      infer_instance
    · rw [h']
      infer_instance
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @Flat.{u}
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u}
  refine ⟨actOver, ?_, hsurj, ?_, ?_⟩
  · exact IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Flat) V hcover fun q => (hlocal q).1
  · exact IsZariskiLocalAtTarget.of_iSup_eq_top (P := @LocallyOfFinitePresentation) V hcover
      fun q => (hlocal q).2
  · have hcond : (pullback.snd π π) ≫ π = pullback.fst π π ≫ π := pullback.condition.symm
    obtain ⟨g, hg, -⟩ := free _ (pullback.snd π π) (pullback.fst π π) hcond
    let t : G ⊗ E ⟶ pullback π π := pullback.lift γ[G, E] (snd G E) actOver
    have ht : IsIso t := by
      refine ⟨lift g (pullback.snd π π), ?_, ?_⟩
      · have h1 : t ≫ pullback.snd π π = snd G E := pullback.lift_snd _ _ _
        have h2 : t ≫ pullback.fst π π = γ[G, E] := pullback.lift_fst _ _ _
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, lift_fst, Category.id_comp]
          have hv : (snd G E) ≫ π = (t ≫ pullback.fst π π) ≫ π := by
            rw [h2, actOver]
          obtain ⟨g', -, huniq⟩ := free _ (snd G E) (t ≫ pullback.fst π π) hv
          have e1 : lift (t ≫ g) (snd G E) ≫ γ[G, E] = t ≫ pullback.fst π π := by
            rw [← hg, ← Category.assoc t, comp_lift, h1]
          have e2 : lift (fst G E) (snd G E) ≫ γ[G, E] = t ≫ pullback.fst π π := by
            rw [lift_fst_snd, Category.id_comp, h2]
          exact (huniq _ e1).trans (huniq _ e2).symm
        · rw [Category.assoc, lift_snd, h1, Category.id_comp]
      · refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, pullback.lift_fst, hg, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp]
    have hpb : IsPullback ((pullback.fst π π).left) ((pullback.snd π π).left) π.left π.left :=
      (IsPullback.of_hasPullback π π).map (Over.forget S)
    have htm : fppfTorsorMap π actOver = ((Over.forget S).map t) ≫ hpb.isoPullback.hom := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hpb.isoPullback_hom_fst]
        change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
        rw [pullback.lift_fst]
        exact (congrArg (fun k => k.left) (pullback.lift_fst (f := π) (g := π) γ[G, E] (snd G E)
          actOver)).symm
      · rw [Category.assoc, hpb.isoPullback_hom_snd]
        change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
        rw [pullback.lift_snd]
        exact (congrArg (fun k => k.left) (pullback.lift_snd (f := π) (g := π) γ[G, E] (snd G E)
          actOver)).symm
    rw [htm]
    infer_instance

end HodgeAtoms.Stack
