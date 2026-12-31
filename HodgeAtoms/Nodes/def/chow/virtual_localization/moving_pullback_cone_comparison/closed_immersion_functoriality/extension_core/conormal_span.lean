module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.scheme_conormal_descent
public import TauCeti.AlgebraicGeometry.IdealSheaf.QuotientSequence
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersionIntegral

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

-- The conormal module instance needs the identification of sheaf scalars with Γ(U, ⊤).
set_option backward.isDefEq.respectTransparency false in
/-- Lifts of a spanning family of conormal sections generate the ideal
modulo its square on an affine ambient scheme. -/
theorem coneSpecialization_conormalSpan {P U : Scheme.{0}} [IsAffine P]
    (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i] {σ : Type} (v : σ → Γ(i.ker.sheaf, ⊤))
    (w : σ → Γ(i.conormal.obj, ⊤))
    (hw : ∀ j, w j = Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
      (i.pullbackSections i.ker.sheaf ⊤ (v j)))
    (hs : Submodule.span Γ(U, ⊤) (Set.range w) = ⊤) :
    let I := i.ker.ideal ⟨⊤, isAffineOpen_top P⟩
    I = Ideal.span (α := Γ(P, ⊤)) (Set.range (fun j => i.ker.sheafι.app ⊤ (v j))) ⊔ I ^ 2 := by
  intro I
  let a := i.ker.sheafι.app ⊤
  let L := Ideal.span (α := Γ(P, ⊤)) (Set.range (fun j => a (v j)))
  let b := i.pullbackSections i.ker.sheaf ⊤
  let e := (Scheme.Modules.sectionsFunctor (⊤ : U.Opens)).mapIso i.conormalObjIsoPullbackKer
  have ha : Set.range a = (I : Set Γ(P, ⊤)) := by
    unfold a; rw [i.ker.range_sheafι_app, i.ker.sections_eq_ideal ⟨⊤, isAffineOpen_top P⟩]
  have lift (z : Γ(i.conormal.obj, ⊤)) (hz : z ∈ Submodule.span Γ(U, ⊤) (Set.range w)) :
      ∃ t : Γ(i.ker.sheaf, ⊤), a t ∈ L ∧ e.inv (b t) = z := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,rfl⟩ := hz
      exact ⟨v j, Ideal.subset_span ⟨j,rfl⟩, (hw j).symm⟩
    | zero => exact ⟨0, by rw [map_zero]; exact L.zero_mem, by rw [map_zero,map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨t,ht,rfl⟩ := hx
      obtain ⟨u,hu,rfl⟩ := hy
      exact ⟨t+u, by rw [map_add]; exact L.add_mem ht hu, by rw [map_add,map_add]⟩
    | smul r x _ hx =>
      obtain ⟨t,ht,rfl⟩ := hx
      obtain ⟨s,rfl⟩ := Stacks.Pushout.surjective_appTop_of_isClosedImmersion i r
      refine ⟨s • t, ?_, by rw [map_smulₛₗ,map_smul]; rfl⟩
      let f := (Scheme.Modules.sectionsFunctor (⊤ : P.Opens)).map i.ker.sheafι
      have he := f.hom.map_smul s t
      exact (show (fun x : Γ(P, ⊤) => x ∈ L) (f.hom (s • t)) from
        Eq.mpr (congrArg (fun x : Γ(P, ⊤) => x ∈ L) he) (L.mul_mem_left s ht))
  refine le_antisymm ?_ (sup_le (Ideal.span_le.mpr ?_) (Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0)))
  · intro x hx
    obtain ⟨t,rfl⟩ : x ∈ Set.range a := by rw [ha]; exact hx
    obtain ⟨u,hu,eq⟩ := lift (e.inv (b t)) (by rw [hs]; trivial)
    have h : b (t-u) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact (ConcreteCategory.bijective_of_isIso e.inv).1 eq.symm
    have hm := (Scheme.IdealSheafData.pullbackSections_sheaf_eq_zero_iff
      (I := i.ker) (J := i.ker) (t-u)).mp (ker_subschemeι_pullbackSections_eq_zero_of i _ _ h)
    rw [Scheme.IdealSheafData.sections_eq_ideal _ ⟨⊤, isAffineOpen_top P⟩,
      Scheme.IdealSheafData.ideal_mul] at hm
    exact Submodule.mem_sup.mpr ⟨a u, hu, a (t-u), by rw [pow_two]; exact hm,
      (map_add a.hom u (t-u)).symm.trans (congrArg a.hom (add_sub_cancel _ _))⟩
  · rintro _ ⟨j,rfl⟩
    exact ha ▸ (show a (v j) ∈ Set.range a from ⟨_,rfl⟩)
end HodgeAtoms.Stack
