module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Postcomposing a forgotten-mark fibre contraction with an isomorphism of the target
curve over the base gives a forgotten-mark fibre contraction to the new target, with
the same exceptional component. -/
theorem isForgottenMarkFiberContraction_postcomp_iso {V S : Scheme.{u}}
    {q : V ⟶ S} {n m : ℕ} {F : PrestableMap q n} {G G' : PrestableMap q m} (x : Fin n)
    (β : G.curve.total ⟶ G'.curve.total) [IsIso β]
    (hβbase : β ≫ G'.curve.toBase = G.curve.toBase)
    {ρ : F.curve.total ⟶ G.curve.total}
    {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    {hρ' : (ρ ≫ β) ≫ G'.curve.toBase = F.curve.toBase} :
    IsForgottenMarkFiberContraction F G' x (ρ ≫ β) hρ' := by
  intro K _ _ t
  obtain ⟨hf1, hf2, hf3⟩ := hfiber K t
  set Ft := F.pullback t with hFt
  set Gt := G.pullback t with hGt
  set Gt' := G'.pullback t with hGt'
  set βt : Gt.curve.total ⟶ Gt'.curve.total :=
    pullback.map G.curve.toBase t G'.curve.toBase t β (𝟙 _) (𝟙 _)
      (by simp [hβbase]) (by simp) with hβtdef
  haveI : IsIso βt := by
    rw [hβtdef]
    exact pullback.map_isIso G.curve.toBase t G'.curve.toBase t β (𝟙 _) (𝟙 _)
      (by simp [hβbase]) (by simp)
  set rt : Ft.curve.total ⟶ Gt.curve.total :=
    pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
      (by simpa using hρ.symm) (by simp) with hrtdef
  set rt' : Ft.curve.total ⟶ Gt'.curve.total :=
    pullback.map F.curve.toBase t G'.curve.toBase t (ρ ≫ β) (𝟙 _) (𝟙 _)
      (by simpa using hρ'.symm) (by simp) with hrt'def
  have hr : rt' = rt ≫ βt := by
    have hr1 : rt' = pullback.map F.curve.toBase t G'.curve.toBase t (ρ ≫ β)
        (𝟙 _ ≫ 𝟙 _) (𝟙 _ ≫ 𝟙 _) (by simp [hρ, hβbase]) (by simp) := by
      rw [hrt'def]
      congr 1 <;> simp
    rw [hr1, hrtdef, hβtdef]
    exact (pullback.map_comp (f := F.curve.toBase) (g := t)
      (f' := G.curve.toBase) (g' := t) (f'' := G'.curve.toBase) (g'' := t)
      ρ β (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (by simp [hρ]) (by simp)
      (by simp [hβbase]) (by simp)).symm
  have hβtinj : Function.Injective βt := by
    intro a b hab
    have h := congrArg (⇑(CategoryTheory.inv βt)) hab
    simpa [← Scheme.Hom.comp_apply] using h
  have hβtsurj : Function.Surjective βt := by
    intro y
    refine ⟨(CategoryTheory.inv βt) y, ?_⟩
    rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.inv_hom_id]
    rfl
  have hβtinv : ∀ y : Gt'.curve.total, βt ((CategoryTheory.inv βt) y) = y := by
    intro y
    rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.inv_hom_id]
    rfl
  have hfun : ⇑rt' = ⇑βt ∘ ⇑rt := by
    funext y
    simp only [Function.comp_apply]
    rw [hr, Scheme.Hom.comp_apply]
  have hIsoIff : IsIso rt' ↔ IsIso rt := by
    rw [hr]
    constructor
    · intro h
      haveI := h
      have h2 : IsIso ((rt ≫ βt) ≫ (CategoryTheory.inv βt)) := inferInstance
      simpa [Category.assoc] using h2
    · intro h
      haveI := h
      infer_instance
  refine ⟨?_, ?_, ?_⟩
  · rcases hf1 with h | h
    · left
      exact hIsoIff.2 h
    · right
      exact h
  · rw [hIsoIff]
    exact hf2
  · intro E hE hm hc
    obtain ⟨p, hp, hpreImg, hsubImg, hisoImg⟩ := hf3 E hE hm hc
    set p' : Gt'.curve.total := βt p with hp'def
    have hp' : IsClosed ({p'} : Set Gt'.curve.total) := by
      have h := (Scheme.homeoOfIso (asIso βt)).isClosed_image.mpr hp
      simpa [Scheme.homeoOfIso_apply] using h
    refine ⟨p', hp', ?_, ?_, ?_⟩
    · ext y
      have hy : rt' y = p' ↔ rt y = p := by
        simp only [hp'def, hfun, Function.comp_apply]
        exact hβtinj.eq_iff
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [hy]
      show rt y ∈ ({p} : Set Gt.curve.total) ↔ y ∈ E
      rw [← hpreImg]
      rfl
    · rw [hfun, Set.image_comp]
      exact hsubImg.image βt
    · set U : Gt.curve.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩ with hUdef
      set U' : Gt'.curve.total.Opens := ⟨{p'}ᶜ, hp'.isOpen_compl⟩ with hU'def
      have hisoImg' : IsIso (pullback.snd rt U.ι) := hisoImg
      have hrange : Set.range ⇑(U.ι ≫ βt) = Set.range ⇑U'.ι := by
        ext y
        constructor
        · rintro ⟨⟨u, hu⟩, rfl⟩
          refine ⟨⟨βt u, ?_⟩, rfl⟩
          simp only [Scheme.Hom.comp_apply]
          show βt u ∈ ({p'} : Set Gt'.curve.total)ᶜ
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, hp'def]
          intro h
          apply hu
          simp only [Set.mem_singleton_iff] at hu ⊢
          exact hβtinj h
        · rintro ⟨⟨v, hv⟩, rfl⟩
          refine ⟨⟨(CategoryTheory.inv βt) v, ?_⟩, ?_⟩
          · show (CategoryTheory.inv βt) v ∈ ({p} : Set Gt.curve.total)ᶜ
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            intro h
            apply hv
            simp only [Set.mem_singleton_iff, hp'def] at hv ⊢
            rw [← hβtinv v, h]
          · simp only [Scheme.Hom.comp_apply]
            exact hβtinv v
      set eU := IsOpenImmersion.isoOfRangeEq (U.ι ≫ βt) U'.ι hrange with heUdef
      have heFac : eU.hom ≫ U'.ι = U.ι ≫ βt :=
        IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
      have heInvFac : eU.inv ≫ (U.ι ≫ βt) = U'.ι :=
        IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
      have he2 : U'.ι ≫ (CategoryTheory.inv βt) = eU.inv ≫ U.ι := by
        apply (cancel_mono βt).mp
        simp only [Category.assoc]
        rw [CategoryTheory.IsIso.inv_hom_id, Category.comp_id, heInvFac]
      have he1 : rt' ≫ (CategoryTheory.inv βt) = (𝟙 Ft.curve.total) ≫ rt := by
        simp only [Category.id_comp]
        rw [hr, Category.assoc, CategoryTheory.IsIso.hom_inv_id, Category.comp_id]
      have hsnd : pullback.snd rt' U'.ι ≫ eU.inv =
          pullback.map rt' U'.ι rt U.ι (𝟙 _) eU.inv (CategoryTheory.inv βt) he1 he2 ≫
            pullback.snd rt U.ι :=
        (pullback.lift_snd _ _ _).symm
      show IsIso (pullback.snd rt' U'.ι)
      haveI := hisoImg'
      have hcomp : IsIso (pullback.snd rt' U'.ι ≫ eU.inv) := by
        rw [hsnd]
        infer_instance
      haveI := hcomp
      have heq : pullback.snd rt' U'.ι =
          (pullback.snd rt' U'.ι ≫ eU.inv) ≫ eU.hom := by
        simp [Category.assoc]
      rw [heq]
      infer_instance

/-- The special-point count of a pointed prestable family at a point equals that of an
isomorphic pointed prestable family at the corresponding point: the curve isomorphism
preserves the base and markings, so the private pointwise calculation in the defining
module applies. -/
theorem specialPointCount_eq_of_prestableIso {T : Scheme.{u}} {n : ℕ}
    {C C' : PointedPrestableFamily T n} (e : C ≅ C') (η : C.total) :
    specialPointCount C η = specialPointCount C' (e.hom.hom η) := by
  haveI : IsIso e.hom.hom := by
    refine ⟨e.inv.hom, ?_, ?_⟩
    · have h := congrArg PointedPrestableFamily.Hom.hom e.hom_inv_id
      simpa only [PointedPrestableFamily.comp_hom, PointedPrestableFamily.id_hom] using h
    · have h := congrArg PointedPrestableFamily.Hom.hom e.inv_hom_id
      simpa only [PointedPrestableFamily.comp_hom, PointedPrestableFamily.id_hom] using h
  exact specialPointCount_eq_of_iso e.hom.hom e.hom.hom_comp_toBase
    (fun i => e.hom.marking_comp_hom i) η

/-- Unfolding of the forgotten-mark fibre contraction predicate at geometric points. -/
theorem isForgottenMarkFiberContraction_iff {V S : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    (F : PrestableMap q n) (G : PrestableMap q m) (x : Fin n)
    (ρ : F.curve.total ⟶ G.curve.total) (hρ : ρ ≫ G.curve.toBase = F.curve.toBase) :
    IsForgottenMarkFiberContraction F G x ρ hρ ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S),
        let Fₜ := F.pullback t
        let Gₜ := G.pullback t
        let rₜ : Fₜ.curve.total ⟶ Gₜ.curve.total :=
          pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
            (by simpa using hρ.symm) (by simp)
        let exceptional : Prop := ∃ (E : Set Fₜ.curve.total)
          (hE : Fₜ.IsContractedComponent E),
          {Fₜ.curve.marking x (IsLocalRing.closedPoint K)} ⊆ E ∧
          specialPointCount Fₜ.curve hE.mem_irreducibleComponents.1.genericPoint = 3
        (IsIso rₜ ∨ exceptional) ∧ (exceptional ↔ ¬ IsIso rₜ) ∧
        ∀ (E : Set Fₜ.curve.total) (hE : Fₜ.IsContractedComponent E),
          {Fₜ.curve.marking x (IsLocalRing.closedPoint K)} ⊆ E →
          specialPointCount Fₜ.curve hE.mem_irreducibleComponents.1.genericPoint = 3 →
          ∃ (p : Gₜ.curve.total) (hp : IsClosed ({p} : Set Gₜ.curve.total)),
            rₜ ⁻¹' {p} = E ∧
            (rₜ '' E).Subsingleton ∧
            let U : Gₜ.curve.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
            IsIso (Limits.pullback.snd rₜ U.ι) :=
  Iff.rfl

end HodgeAtoms
