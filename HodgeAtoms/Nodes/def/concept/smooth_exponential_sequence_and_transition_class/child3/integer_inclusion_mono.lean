module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child1
public import Mathlib.CategoryTheory.Adjunction.Additive
import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child1.api.smoothIntegerInclusion_hom_app_toSheafify

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold
namespace HodgeAtoms

/-- The canonical inclusion of the constant integer sheaf into the smooth complex-valued functions is a monomorphism. -/
@[blueprint "def.concept.smooth_exponential_sequence_and_transition_class.child3.integer_inclusion_mono"]
lemma smoothIntegerInclusion_mono (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M] :
    Mono (smoothIntegerInclusion d M) := by
  let J := Opens.grothendieckTopology (TopCat.of M)
  let P := (Functor.const (Opens (TopCat.of M))ᵒᵖ).obj (AddCommGrpCat.of ℤ)
  let F := smoothSheafAddCommGroup (𝓘(ℝ, Fin d → ℝ)) (𝓘(ℝ, ℂ)) M ℂ
  let hT : Limits.IsTerminal (⊤_ (Opens (TopCat.of M))) := Limits.terminalIsTerminal
  let g : AddCommGrpCat.of ℤ ⟶
      ((CategoryTheory.sheafSections J AddCommGrpCat).obj
        (op (⊤_ (Opens (TopCat.of M))))).obj F :=
    AddCommGrpCat.ofHom
      { toFun := fun k => Additive.ofMul (ContMDiffMap.const (k : ℂ))
        map_zero' := ContMDiffMap.ext fun _ => by
          change ((0 : ℤ) : ℂ) = 0
          exact Int.cast_zero
        map_add' := fun a b => ContMDiffMap.ext fun _ => by
          change ((a + b : ℤ) : ℂ) = (a : ℂ) + (b : ℂ)
          exact Int.cast_add a b }
  let η : P ⟶ F.obj :=
    (Functor.const (Opens (TopCat.of M))ᵒᵖ).map g ≫
      (CategoryTheory.constantPresheafAdj AddCommGrpCat hT).counit.app F.obj
  have hfac : CategoryTheory.toSheafify J P ≫ (smoothIntegerInclusion d M).hom = η := by
    ext U k
    change ((smoothIntegerInclusion d M).hom.app U)
        ((CategoryTheory.toSheafify J P).app U k) = (η.app U) k
    rw [HodgeAtoms.smoothIntegerInclusion_hom_app_toSheafify d M U.unop k]
    simp [η, CategoryTheory.constantPresheafAdj, g]
    rfl
  have hη : CategoryTheory.Presheaf.IsLocallyInjective J η := by
    constructor
    intro U a b hab
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    have hab' : a = b := by
      change ℤ at a
      change ℤ at b
      have hcast : (a : ℂ) = (b : ℂ) := by
        have hval := congrArg
          (fun f : Additive
              (C^∞⟮𝓘(ℝ, Fin d → ℝ), U.unop; 𝓘(ℝ, ℂ), ℂ⟯) =>
            Additive.toMul f ⟨x, hx⟩) hab
        change (a : ℂ) = (b : ℂ) at hval
        exact hval
      exact Int.cast_injective hcast
    exact ⟨U.unop, 𝟙 _, by simp [CategoryTheory.Presheaf.equalizerSieve, hab'], hx⟩
  haveI : CategoryTheory.Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J P) :=
    inferInstance
  haveI : CategoryTheory.Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P) :=
    inferInstance
  have hcomp : CategoryTheory.Presheaf.IsLocallyInjective J
      (CategoryTheory.toSheafify J P ≫ (smoothIntegerInclusion d M).hom) := by
    rw [hfac]
    exact hη
  have hmono : CategoryTheory.Presheaf.IsLocallyInjective J
      (smoothIntegerInclusion d M).hom :=
    (CategoryTheory.Presheaf.comp_isLocallyInjective_iff J
      (CategoryTheory.toSheafify J P) (smoothIntegerInclusion d M).hom).mp hcomp
  have hSheaf : CategoryTheory.Sheaf.IsLocallyInjective (smoothIntegerInclusion d M) :=
    (CategoryTheory.Sheaf.isLocallyInjective_sheafToPresheaf_map_iff
      (smoothIntegerInclusion d M)).mp hmono
  letI : CategoryTheory.Sheaf.IsLocallyInjective (smoothIntegerInclusion d M) := hSheaf
  exact CategoryTheory.Sheaf.mono_of_isLocallyInjective _

end HodgeAtoms
