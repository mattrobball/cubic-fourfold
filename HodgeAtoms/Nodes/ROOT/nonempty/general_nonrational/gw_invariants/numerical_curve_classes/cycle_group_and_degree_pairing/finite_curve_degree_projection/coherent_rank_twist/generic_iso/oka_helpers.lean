module

public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import Oka.AnalyticSpace.PullbackModulesStalk
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Stability
import Oka.Geometry.RingedSpace.LocallyRingedSpace.ModulesStalk
import Oka.Geometry.RingedSpace.LocallyRingedSpace.ModulesStalkSurjective

/-!
Private isolation bridge for `generic_iso.lean`: keeps `Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Stability`,
`Oka.Geometry.RingedSpace.LocallyRingedSpace.ModulesStalk`, and `ModulesStalkSurjective` as private imports so that
`Oka.Algebra.Category.Grp.Sheaf.LocallySurjective` does not collide with `TauCeti.CategoryTheory.Sites.Abelian.LocallySurjective`
(both define `CategoryTheory.Sheaf.isLocallySurjective_of_epi_addCommGrp`).
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace HodgeAtoms.GenericIsoOkaHelpers

theorem isCoherent_kernel {X : TopCat.{0}} {R : TopCat.Sheaf RingCat.{0} X}
    {M N : SheafOfModules.{0} R} (φ : M ⟶ N) [_root_.SheafOfModules.IsCoherent M] [_root_.SheafOfModules.IsCoherent N] :
    (_root_.SheafOfModules.IsCoherent (kernel φ)) :=
  SheafOfModules.IsCoherent.kernel φ

theorem isCoherent_cokernel {X : TopCat.{0}} {R : TopCat.Sheaf RingCat.{0} X}
    {M N : SheafOfModules.{0} R} (φ : M ⟶ N) [_root_.SheafOfModules.IsCoherent M] [_root_.SheafOfModules.IsCoherent N] :
    (_root_.SheafOfModules.IsCoherent (cokernel φ)) :=
  SheafOfModules.IsCoherent.cokernel φ

open LocallyRingedSpace in
theorem exists_free_stalk_iso_aux {Y : LocallyRingedSpace.{0}} (y : Y)
    (hK : IsField (Y.presheaf.stalk y)) {M : SheafOfModules Y.ringSheaf} {I : Type} [Finite I]
    (π : SheafOfModules.free I ⟶ M) [Epi π]
    (hbasis : ∀ {V : Type} [AddCommGroup V] [Module (Y.presheaf.stalk y) V]
      (v : I → V), Submodule.span (Y.presheaf.stalk y) (Set.range v) = ⊤ →
      ∃ (r : ℕ) (J : ULift.{0} (Fin r) → I), LinearIndependent (Y.presheaf.stalk y) (v ∘ J) ∧
        Submodule.span (Y.presheaf.stalk y) (Set.range (v ∘ J)) = ⊤) :
    ∃ (r : ℕ) (φ : SheafOfModules.free (R := Y.ringSheaf) (ULift.{0} (Fin r)) ⟶ M),
      Subsingleton ((Y.stalkFunctor y).obj (kernel φ)) ∧
      Subsingleton ((Y.stalkFunctor y).obj (cokernel φ)) ∧
      r = Module.finrank (Y.presheaf.stalk y) ((Y.stalkFunctor y).obj M) := by
  classical
  have _ := hK
  obtain ⟨r, J, hli, hspan⟩ := hbasis
    (fun i => germTop M y (generatorSection π i)) (span_germ_eq_top π y)
  let φ : SheafOfModules.free (R := Y.ringSheaf) (ULift.{0} (Fin r)) ⟶ M :=
    M.freeHomEquiv.symm (fun c => M.freeHomEquiv π (J c))
  let b := basisStalkFree (Y := Y) (ULift.{0} (Fin r)) y
  let f := ((Y.stalkFunctor y).map φ).hom
  have hfb : ∀ c, f (b c) = germTop M y (generatorSection π (J c)) := by
    intro c
    have h₀ : φ.val.app (op ⊤) (generatorSection (𝟙 _) c) = generatorSection π (J c) := by
      rw [← generatorSection_comp, Category.id_comp]
      simp [generatorSection, φ]
    have h₁ : f (b c) = germTop M y (φ.val.app (op ⊤) (generatorSection (𝟙 _) c)) := by
      rw [show b c = _ from basisStalkFree_apply _ y c]
      exact stalkFunctor_map_germTop φ y _
    rw [h₁, h₀]
  have hcomp : (f ∘ b) = (fun i => germTop M y (generatorSection π i)) ∘ J := funext hfb
  have hinj : Function.Injective f := by
    have hli' : LinearIndependent (Y.presheaf.stalk y) (f ∘ b) := hcomp ▸ hli
    have hrep : ∀ x, f x = Finsupp.linearCombination _ (f ∘ b) (b.repr x) := by
      intro x
      conv_lhs => rw [← b.linearCombination_repr x]
      rw [Finsupp.apply_linearCombination]
    intro x x' hxx
    rw [hrep x, hrep x'] at hxx
    exact b.repr.injective (hli' hxx)
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    exact ⟨b c, hfb c⟩
  refine ⟨r, φ, ⟨fun t t' => ?_⟩, (subsingleton_stalk_cokernel_iff φ y).2 hsurj, ?_⟩
  · apply injective_stalk_of_mono (kernel.ι φ) y
    apply hinj
    have ht := stalkFunctor_map_map_eq_zero (kernel.ι φ) φ (kernel.condition φ) y t
    have ht' := stalkFunctor_map_map_eq_zero (kernel.ι φ) φ (kernel.condition φ) y t'
    exact ht.trans ht'.symm
  · have e := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
    rw [← e.finrank_eq, Module.finrank_eq_card_basis b]
    simp

end HodgeAtoms.GenericIsoOkaHelpers
