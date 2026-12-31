module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.affine_etale_module_hom_ext

public noncomputable section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack

namespace HodgeAtoms

universe u

/-- Sections of a sheaf of modules on the small étale site of `X` are determined by their
restrictions to any covering family in `etalePrecoverage`. -/
theorem section_eq_of_etaleCover {X : StackInGroupoids.{u}}
    (H : DifferentialStackModules X) {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {I : Type u} (W : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (g : ∀ i : I, W i ⟶ V)
    (hcov : Presieve.ofArrows W g ∈ etalePrecoverage X.toSchPseudofunctor V)
    {s t : H.val.obj (op V)}
    (h : ∀ i : I, H.val.map (g i).op s = H.val.map (g i).op t) : s = t := by
  have hS_mem : Sieve.generate (Presieve.ofArrows W g) ∈ etaleTopology X.toSchPseudofunctor V :=
    Precoverage.generate_mem_toGrothendieck hcov
  have hH_sheaf : Presieve.IsSheaf (etaleTopology X.toSchPseudofunctor)
      (H.val.presheaf ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology X.toSchPseudofunctor)
        H.val.presheaf (forget AddCommGrpCat)).mp H.isSheaf)
  have hsep : (Presieve.ofArrows W g).IsSeparatedFor (H.val.presheaf ⋙ forget AddCommGrpCat) :=
    Presieve.isSeparatedFor_iff_generate.mpr (hH_sheaf.isSeparated _ hS_mem)
  apply hsep.ext
  rintro U u ⟨i⟩
  exact h i

/-- A module `H` in `DifferentialStackModules X` is zero if its sections vanish on every
affine étale chart of `X`. -/
theorem isZero_of_forall_affineEtaleChart {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (H : DifferentialStackModules X)
    (h : ∀ (U : AffineEtaleChart X) (s : H.val.obj (op U.object)), s = 0) :
    Limits.IsZero H := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine affineEtale_moduleHom_ext hX (𝟙 H) 0 fun U s => ?_
  have hz : (0 : H ⟶ H).val = 0 := by
    rw [← SheafOfModules.forget_map]
    exact CategoryTheory.Functor.map_zero _ _ _
  simpa [hz] using h U s

/-- A module `H` in `DifferentialStackModules X` is zero if every section over an affine étale
chart vanishes on an étale cover. -/
theorem isZero_of_etaleCover {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (H : DifferentialStackModules X)
    (h : ∀ (U : AffineEtaleChart X) (s : H.val.obj (op U.object)),
      ∃ (I : Type u) (W : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (g : ∀ i : I, W i ⟶ U.object),
        Presieve.ofArrows W g ∈ etalePrecoverage X.toSchPseudofunctor U.object ∧
        ∀ i : I, H.val.map (g i).op s = 0) :
    Limits.IsZero H := by
  refine isZero_of_forall_affineEtaleChart hX H fun U s => ?_
  obtain ⟨I, W, g, hcov, hz⟩ := h U s
  refine section_eq_of_etaleCover H W g hcov fun i => ?_
  rw [hz i, map_zero]

/-- A morphism `f : H ⟶ K` in `DifferentialStackModules X` is monic if it is injective on
sections over every affine étale chart of `X`. -/
theorem mono_of_forall_affineEtaleChart {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {H K : DifferentialStackModules X} (f : H ⟶ K)
    (h : ∀ (U : AffineEtaleChart X), Function.Injective (f.val.app (op U.object))) :
    Mono f := by
  refine ⟨fun {Z} g₁ g₂ hfg => ?_⟩
  refine affineEtale_moduleHom_ext hX g₁ g₂ fun U s => h U ?_
  have hApp := congrArg (fun φ : Z ⟶ K => φ.val.app (op U.object) s) hfg
  simpa using hApp

/-- A morphism `f : H ⟶ K` in `DifferentialStackModules X` is monic if every affine étale chart
admits an étale cover on which `f` is injective on sections. -/
theorem mono_of_etaleCover {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {H K : DifferentialStackModules X} (f : H ⟶ K)
    (h : ∀ (U : AffineEtaleChart X),
      ∃ (I : Type u) (W : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (g : ∀ i : I, W i ⟶ U.object),
        Presieve.ofArrows W g ∈ etalePrecoverage X.toSchPseudofunctor U.object ∧
        ∀ i : I, Function.Injective (f.val.app (op (W i)))) :
    Mono f := by
  refine mono_of_forall_affineEtaleChart hX f fun U s₁ s₂ hs => ?_
  obtain ⟨I, W, g, hcov, hinj⟩ := h U
  refine section_eq_of_etaleCover H W g hcov fun i => hinj i ?_
  have h1 : f.val.app (op (W i)) (H.val.map (g i).op s₁) =
      K.val.map (g i).op (f.val.app (op U.object) s₁) :=
    ConcreteCategory.congr_hom (f.val.naturality (g i).op) s₁
  have h2 : f.val.app (op (W i)) (H.val.map (g i).op s₂) =
      K.val.map (g i).op (f.val.app (op U.object) s₂) :=
    ConcreteCategory.congr_hom (f.val.naturality (g i).op) s₂
  rw [h1, h2, hs]

/-- A morphism `f : H ⟶ K` in `DifferentialStackModules X` is epic if it is surjective on
sections over every affine étale chart of `X`. -/
theorem epi_of_forall_affineEtaleChart {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {H K : DifferentialStackModules X} (f : H ⟶ K)
    (h : ∀ (U : AffineEtaleChart X), Function.Surjective (f.val.app (op U.object))) :
    Epi f := by
  refine ⟨fun {Z} g₁ g₂ hfg => ?_⟩
  refine affineEtale_moduleHom_ext hX g₁ g₂ fun U t => ?_
  obtain ⟨s, rfl⟩ := h U t
  have hApp := congrArg (fun φ : H ⟶ Z => φ.val.app (op U.object) s) hfg
  simpa using hApp

/-- A morphism `f : H ⟶ K` in `DifferentialStackModules X` is epic if every section over an
affine étale chart is locally in the image of `f` on an étale cover. -/
theorem epi_of_etaleCover {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {H K : DifferentialStackModules X} (f : H ⟶ K)
    (h : ∀ (U : AffineEtaleChart X) (t : K.val.obj (op U.object)),
      ∃ (I : Type u) (W : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (g : ∀ i : I, W i ⟶ U.object),
        Presieve.ofArrows W g ∈ etalePrecoverage X.toSchPseudofunctor U.object ∧
        ∀ i : I, ∃ s : H.val.obj (op (W i)), f.val.app (op (W i)) s = K.val.map (g i).op t) :
    Epi f := by
  refine ⟨fun {Z} g₁ g₂ hfg => ?_⟩
  refine affineEtale_moduleHom_ext hX g₁ g₂ fun U t => ?_
  obtain ⟨I, W, g, hcov, hsurj⟩ := h U t
  refine section_eq_of_etaleCover Z W g hcov fun i => ?_
  obtain ⟨s, hs⟩ := hsurj i
  have h1 : Z.val.map (g i).op (g₁.val.app (op U.object) t) =
      g₁.val.app (op (W i)) (K.val.map (g i).op t) :=
    (ConcreteCategory.congr_hom (g₁.val.naturality (g i).op) t).symm
  have h2 : Z.val.map (g i).op (g₂.val.app (op U.object) t) =
      g₂.val.app (op (W i)) (K.val.map (g i).op t) :=
    (ConcreteCategory.congr_hom (g₂.val.naturality (g i).op) t).symm
  have hApp := congrArg (fun φ : H ⟶ Z => φ.val.app (op (W i)) s) hfg
  have key : g₁.val.app (op (W i)) (f.val.app (op (W i)) s) =
      g₂.val.app (op (W i)) (f.val.app (op (W i)) s) := by
    simpa using hApp
  rw [h1, h2, ← hs]
  exact key

end HodgeAtoms
