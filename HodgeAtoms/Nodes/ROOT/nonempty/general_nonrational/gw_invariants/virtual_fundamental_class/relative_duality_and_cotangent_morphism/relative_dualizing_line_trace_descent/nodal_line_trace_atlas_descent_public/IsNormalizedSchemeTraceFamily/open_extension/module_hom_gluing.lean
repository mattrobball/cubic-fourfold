module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Restrict
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace HodgeAtoms

universe u

open Scheme.Modules (restrictFunctor restrictFunctorComp)


section Glue

variable {T : Scheme.{u}} {M N : T.Modules}
  (μ : ∀ {U : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] [IsAffine U],
      (restrictFunctor j).obj M ⟶ (restrictFunctor j).obj N)
  (hμ : ∀ {V U : Scheme.{u}} (i : V ⟶ U) (j : U ⟶ T) [IsOpenImmersion i] [IsOpenImmersion j]
      [IsAffine V] [IsAffine U],
      (restrictFunctorComp i j).hom.app M ≫ (restrictFunctor i).map (μ j) =
        μ (i ≫ j) ≫ (restrictFunctorComp i j).hom.app N)

include hμ in
/-- The compatibility of the given maps, on sections. -/
private theorem glue_section {V U : Scheme.{u}} (i : V ⟶ U) (j : U ⟶ T) [IsOpenImmersion i]
    [IsOpenImmersion j] [IsAffine V] [IsAffine U] (y : Γ(M, (i ≫ j) ''ᵁ ⊤)) :
    (μ j).app (i ''ᵁ ⊤) (M.presheaf.map (eqToHom (by simp) : j ''ᵁ (i ''ᵁ ⊤) ⟶ (i ≫ j) ''ᵁ ⊤).op y) =
      N.presheaf.map (eqToHom (by simp) : j ''ᵁ (i ''ᵁ ⊤) ⟶ (i ≫ j) ''ᵁ ⊤).op
        ((μ (i ≫ j)).app ⊤ y) := by
  have h := congrArg (fun φ => φ.app ⊤ y) (hμ i j)
  exact h

include hμ in
/-- The given maps commute with restriction of sections. -/
private theorem glue_restrict {V U : Scheme.{u}} (j' : V ⟶ T) (j : U ⟶ T)
    [IsOpenImmersion j'] [IsOpenImmersion j] [IsAffine V] [IsAffine U]
    (f : j' ''ᵁ ⊤ ⟶ j ''ᵁ ⊤) (x : Γ(M, j ''ᵁ ⊤)) :
    (μ j').app ⊤ (M.presheaf.map f.op x) = N.presheaf.map f.op ((μ j).app ⊤ x) := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : V ⟶ U, IsOpenImmersion i ∧ i ≫ j = j' := by
    have hr : Set.range j' ⊆ Set.range j := by
      have := leOfHom f
      rintro _ ⟨v, rfl⟩
      have hv : j' v ∈ j' ''ᵁ ⊤ := ⟨v, trivial, rfl⟩
      obtain ⟨w, -, hw⟩ := this hv
      exact ⟨w, hw⟩
    have hfac := IsOpenImmersion.lift_fac j j' hr
    refine ⟨IsOpenImmersion.lift j j' hr, ?_, hfac⟩
    have : IsOpenImmersion (IsOpenImmersion.lift j j' hr ≫ j) := by rw [hfac]; infer_instance
    exact IsOpenImmersion.of_comp _ j
  have h1 := glue_section μ hμ i j (M.presheaf.map f.op x)
  let e : j ''ᵁ (i ''ᵁ ⊤) ⟶ (i ≫ j) ''ᵁ ⊤ := eqToHom (by simp)
  have h2 : (μ j).app (i ''ᵁ ⊤) (M.presheaf.map e.op (M.presheaf.map f.op x)) =
      N.presheaf.map e.op (N.presheaf.map f.op ((μ j).app ⊤ x)) := by
    have hn := ConcreteCategory.congr_hom ((μ j).mapPresheaf.naturality
      (homOfLE (le_top : i ''ᵁ ⊤ ≤ ⊤)).op) x
    have hM : M.presheaf.map e.op (M.presheaf.map f.op x) =
        M.presheaf.map (e ≫ f).op x :=
      (ConcreteCategory.congr_hom (M.presheaf.map_comp f.op e.op) x).symm
    have hN : N.presheaf.map e.op (N.presheaf.map f.op ((μ j).app ⊤ x)) =
        N.presheaf.map (e ≫ f).op ((μ j).app ⊤ x) :=
      (ConcreteCategory.congr_hom (N.presheaf.map_comp f.op e.op) _).symm
    rw [hM, hN]
    exact hn
  have hinj : Function.Injective (N.presheaf.map e.op) :=
    ((ConcreteCategory.bijective_of_isIso (N.presheaf.map e.op))).1
  exact hinj (h1.symm.trans h2)

/-- The affine opens of a scheme, given by affine open immersions, form a basis. -/
private theorem affineImages_isBasis (T : Scheme.{u}) :
    Opens.IsBasis (Set.range fun a : (Σ U : Scheme.{u}, {j : U ⟶ T // IsOpenImmersion j ∧ IsAffine U}) =>
      letI := a.2.2.1
      a.2.1 ''ᵁ (⊤ : a.1.Opens)) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {V x} hx => ?_
  obtain ⟨W', hW, hxW, hWV⟩ := Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens hx
  let W : T.Opens := W'
  exact ⟨W, ⟨⟨W.toScheme, ⟨W.ι, ⟨inferInstance, hW⟩⟩⟩,
    (Scheme.Hom.image_top_eq_opensRange W.ι).trans W.opensRange_ι⟩, hxW, hWV⟩

/-- Maps of modules given on the affine opens of a scheme and compatible with restriction glue. -/
theorem existsUnique_hom_restrict_of_affine {T : Scheme.{u}} (M N : T.Modules)
    (μ : ∀ {U : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] [IsAffine U],
      (restrictFunctor j).obj M ⟶ (restrictFunctor j).obj N)
    (hμ : ∀ {V U : Scheme.{u}} (i : V ⟶ U) (j : U ⟶ T) [IsOpenImmersion i] [IsOpenImmersion j]
      [IsAffine V] [IsAffine U],
      (restrictFunctorComp i j).hom.app M ≫ (restrictFunctor i).map (μ j) =
        μ (i ≫ j) ≫ (restrictFunctorComp i j).hom.app N) :
    ∃! m : M ⟶ N, ∀ {U : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] [IsAffine U],
      (restrictFunctor j).map m = μ j := by
  let φ : ∀ a : (Σ U : Scheme.{u}, {j : U ⟶ T // IsOpenImmersion j ∧ IsAffine U}),
      letI := a.2.2.1
      Γ(M, a.2.1 ''ᵁ (⊤ : a.1.Opens)) →ₗ[Γ(T, a.2.1 ''ᵁ (⊤ : a.1.Opens))]
        Γ(N, a.2.1 ''ᵁ (⊤ : a.1.Opens)) := fun a =>
    letI := a.2.2.1
    letI := a.2.2.2
    { toFun := fun x => (μ a.2.1).app ⊤ x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x => by
        have h := Scheme.Modules.Hom.app_smul (μ a.2.1) (U := ⊤) ((a.2.1.appIso ⊤).hom r) x
        have hr : (a.2.1.appIso ⊤).inv ((a.2.1.appIso ⊤).hom r) = r := by simp
        have h1 : ((a.2.1.appIso ⊤).hom r) • (show Γ(M.restrict a.2.1, ⊤) from x) =
            (show Γ(M.restrict a.2.1, ⊤) from
              ((a.2.1.appIso ⊤).inv ((a.2.1.appIso ⊤).hom r)) • (show Γ(M, a.2.1 ''ᵁ ⊤) from x)) := rfl
        have h2 : ((a.2.1.appIso ⊤).hom r) • (μ a.2.1).app ⊤ x =
            (show Γ(N.restrict a.2.1, ⊤) from
              ((a.2.1.appIso ⊤).inv ((a.2.1.appIso ⊤).hom r)) •
                (show Γ(N, a.2.1 ''ᵁ ⊤) from (μ a.2.1).app ⊤ x)) := rfl
        rw [h1, h2, hr] at h
        exact h }
  have hB := affineImages_isBasis T
  have hφ : ∀ {a b : (Σ U : Scheme.{u}, {j : U ⟶ T // IsOpenImmersion j ∧ IsAffine U})}
      (f : (letI := a.2.2.1; a.2.1 ''ᵁ (⊤ : a.1.Opens)) ⟶ (letI := b.2.2.1; b.2.1 ''ᵁ (⊤ : b.1.Opens)))
      (s : Γ(M, (letI := b.2.2.1; b.2.1 ''ᵁ (⊤ : b.1.Opens)))),
      φ a (M.presheaf.map f.op s) = N.presheaf.map f.op (φ b s) := fun {a b} f s => by
    have := a.2.2.1
    have := a.2.2.2
    have := b.2.2.1
    have := b.2.2.2
    exact glue_restrict μ hμ a.2.1 b.2.1 f s
  let m : M ⟶ N := TauCeti.SheafOfModules.homOfIsBasis hB φ hφ
  have hm : ∀ {U : Scheme.{u}} (j : U ⟶ T) [hj : IsOpenImmersion j] [hU : IsAffine U]
      (x : Γ(M, j ''ᵁ ⊤)), m.app (j ''ᵁ ⊤) x = (μ j).app ⊤ x := by
    intro U j hj hU x
    have h := @TauCeti.SheafOfModules.homOfIsBasis_app _ _ M N _ _ hB φ hφ ⟨U, j, hj, hU⟩ x
    exact h
  refine ⟨m, fun {U} j _ _ => ?_, fun m' hm' => ?_⟩
  · refine TauCeti.SheafOfModules.hom_ext_of_isBasis (affineImages_isBasis U) fun a x => ?_
    have := a.2.2.1
    have := a.2.2.2
    let e : (a.2.1 ≫ j) ''ᵁ ⊤ ⟶ j ''ᵁ (a.2.1 ''ᵁ ⊤) := eqToHom (by simp)
    let e' : j ''ᵁ (a.2.1 ''ᵁ ⊤) ⟶ (a.2.1 ≫ j) ''ᵁ ⊤ := eqToHom (by simp)
    have hx : M.presheaf.map e'.op (M.presheaf.map e.op x) = x := by
      have h0 := ConcreteCategory.congr_hom (M.presheaf.map_comp e.op e'.op) x
      rw [← op_comp, Subsingleton.elim (e' ≫ e) (𝟙 _), op_id, CategoryTheory.Functor.map_id] at h0
      exact h0.symm
    have h1 := glue_section μ hμ a.2.1 j (M.presheaf.map e.op x)
    have h2 := hm (a.2.1 ≫ j) (M.presheaf.map e.op x)
    have h3 := ConcreteCategory.congr_hom (m.mapPresheaf.naturality e'.op) (M.presheaf.map e.op x)
    change m.app (j ''ᵁ (a.2.1 ''ᵁ ⊤)) x = (μ j).app (a.2.1 ''ᵁ ⊤) x
    have h4 : m.app (j ''ᵁ (a.2.1 ''ᵁ ⊤)) (M.presheaf.map e'.op (M.presheaf.map e.op x)) =
        N.presheaf.map e'.op (m.app ((a.2.1 ≫ j) ''ᵁ ⊤) (M.presheaf.map e.op x)) := h3
    rw [h2, ← h1, hx] at h4
    exact h4
  · refine TauCeti.SheafOfModules.hom_ext_of_isBasis hB fun a x => ?_
    have := a.2.2.1
    have := a.2.2.2
    have h1 := congrArg (fun φ => φ.app ⊤ x) (hm' a.2.1)
    exact h1.trans (hm a.2.1 x).symm

end Glue

end HodgeAtoms
