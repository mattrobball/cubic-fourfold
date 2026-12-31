module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Yoneda
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Flat
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.ExactColimits

@[expose] public section

open CategoryTheory Limits HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

/-- Every sheaf of modules is the target of an epimorphism from a coproduct of the native free
Yoneda sheaves, and that coproduct is flat over the ring sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.exists.child1.child1"]
lemma flatSheafGenerators :
    ∀ M : SheafOfModules.{u} (ringCatSheaf R),
      ∃ (ι : Type u) (X : ι → C),
        let P : SheafOfModules.{u} (ringCatSheaf R) :=
          ∐ fun i =>
            (SheafOfModules.freeYonedaFunctor (ringCatSheaf R)).obj (X i)
        ∃ f : P ⟶ M, Epi f ∧ Flat R P := by
  intro M
  let ι : Type u := Σ U : C, M.val.obj (Opposite.op U)
  let X : ι → C := fun i => i.1
  refine ⟨ι, X, ?_⟩
  dsimp only
  let F : ι → SheafOfModules.{u} (ringCatSheaf R) :=
    fun i => (SheafOfModules.freeYonedaFunctor (ringCatSheaf R)).obj (X i)
  let f : (∐ F) ⟶ M :=
    Sigma.desc fun i => (SheafOfModules.freeYonedaEquiv (ringCatSheaf R) i.1 M).symm i.2
  refine ⟨f, ?_, ?_⟩
  · constructor
    intro N g₁ g₂ h
    apply SheafOfModules.isSeparating_freeYonedaFunctor (ringCatSheaf R)
    rintro _ ⟨U⟩ u
    let i : ι := ⟨U, SheafOfModules.freeYonedaEquiv (ringCatSheaf R) U M u⟩
    have hu : Sigma.ι F i ≫ f = u := by
      simp [f, i]
    rw [← hu, Category.assoc, Category.assoc, h]
  · have hflat : ∀ i : ι,
        PreservesFiniteLimits (MonoidalCategory.tensorLeft (F i)) := fun i =>
      SheafOfModules.preservesFiniteLimits_tensorLeft_freeYonedaFunctor_obj (R := R) (X i)
    have : HasExactColimitsOfShape (Discrete ι) (SheafOfModules.{u} (ringCatSheaf R)) :=
      inferInstance
    have : PreservesColimitsOfShape (Discrete ι)
        (MonoidalCategory.curriedTensor (SheafOfModules.{u} (ringCatSheaf R))) := by
      refine preservesColimitsOfShape_of_evaluation _ (Discrete ι) fun N => ?_
      have e : (MonoidalCategory.curriedTensor (SheafOfModules.{u} (ringCatSheaf R))) ⋙
          (evaluation _ _).obj N ≅ MonoidalCategory.tensorRight N :=
        NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp)
      exact preservesColimitsOfShape_of_natIso e.symm
    have hc : IsColimit
        ((MonoidalCategory.curriedTensor (SheafOfModules.{u} (ringCatSheaf R))).mapCocone
          (colimit.cocone (Discrete.functor F))) :=
      isColimitOfPreserves _ (colimit.isColimit (Discrete.functor F))
    have hlim : PreservesFiniteLimits (MonoidalCategory.tensorLeft (∐ F)) :=
      (ObjectProperty.preservesFiniteLimits : ObjectProperty (_ ⥤ _)).prop_of_isColimit hc
        (fun k => hflat k.as)
    have hcolim : PreservesFiniteColimits (MonoidalCategory.tensorLeft (∐ F)) := inferInstance
    exact ⟨hlim, hcolim⟩
