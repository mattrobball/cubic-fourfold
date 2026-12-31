module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- Lifting sections through `ULift` preserves local surjectivity. -/
private theorem isLocallySurjective_whiskerRight_ulift {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (φ : P ⟶ Q)
    [Presheaf.IsLocallySurjective J φ] :
    Presheaf.IsLocallySurjective J
      (Functor.whiskerRight φ AddCommGrpCat.uliftFunctor.{u+1, u}) where
  imageSieve_mem {U} s := by
    refine J.superset_covering ?_ (Presheaf.imageSieve_mem J φ (U := Opposite.op U) s.down)
    rintro V i ⟨t, ht⟩
    exact ⟨ULift.up t, congrArg ULift.up ht⟩

section private_lemmas
variable (X : Scheme.{u})

theorem sheafLift_additive : (nativeZariskiSheafLift X).Additive where
  map_add {M N f g} := by
    apply SheafOfModules.hom_ext
    ext U m
    rfl

/-- The module lift is the sheafification of a sheaf, hence isomorphic to the sheaf lift. -/
private noncomputable def moduleLiftIso : nativeZariskiModuleLift X ≅ nativeZariskiSheafLift X :=
  Functor.isoWhiskerLeft (nativeZariskiSheafLift X)
    (asIso (PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1).obj)).counit)

/-- The underlying presheaf of the sheaf lift is the reindexed, universe-lifted presheaf. -/
@[no_expose]
noncomputable def sheafLiftCompIso :
    nativeZariskiSheafLift X ⋙ SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _ ≅
      SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _ ⋙
        (Functor.whiskeringLeft _ _ _).obj (AsSmall.equiv.{u, u, u+1} (C := X.Opens)).inverse.op ⋙
        (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{u+1, u} :=
  NatIso.ofComponents (fun M => Iso.refl _) (by intros; rfl)

theorem sheafLift_finiteLimits : PreservesFiniteLimits (nativeZariskiSheafLift X) := by
  have : PreservesFiniteLimits
      (nativeZariskiSheafLift X ⋙ SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _) := by
    let F1 := SheafOfModules.forget X.ringCatSheaf
    let F2 := PresheafOfModules.toPresheaf X.ringCatSheaf.obj
    let F3 := (Functor.whiskeringLeft (AsSmall.{u+1} X.Opens)ᵒᵖ
        (TopologicalSpace.Opens X)ᵒᵖ Ab.{u}).obj AsSmall.equiv.inverse.op
    let F4 := (Functor.whiskeringRight (AsSmall.{u+1} X.Opens)ᵒᵖ
        Ab.{u} Ab.{u+1}).obj AddCommGrpCat.uliftFunctor.{u+1, u}
    have h1 : PreservesFiniteLimits F1 :=
      inferInstanceAs (PreservesFiniteLimits (SheafOfModules.forget _))
    have h2 : PreservesFiniteLimits F2 :=
      inferInstanceAs (PreservesFiniteLimits (PresheafOfModules.toPresheaf _))
    have h3 : PreservesFiniteLimits F3 := inferInstanceAs (PreservesFiniteLimits
      ((Functor.whiskeringLeft (AsSmall.{u+1} X.Opens)ᵒᵖ
        (TopologicalSpace.Opens X)ᵒᵖ Ab.{u}).obj AsSmall.equiv.inverse.op))
    have h4 : PreservesFiniteLimits F4 := inferInstanceAs (PreservesFiniteLimits
      ((Functor.whiskeringRight (AsSmall.{u+1} X.Opens)ᵒᵖ
        Ab.{u} Ab.{u+1}).obj AddCommGrpCat.uliftFunctor.{u+1, u}))
    have h34 : PreservesFiniteLimits (F3 ⋙ F4) := comp_preservesFiniteLimits F3 F4
    have h234 : PreservesFiniteLimits (F2 ⋙ F3 ⋙ F4) := comp_preservesFiniteLimits F2 (F3 ⋙ F4)
    have : PreservesFiniteLimits (F1 ⋙ F2 ⋙ F3 ⋙ F4) := comp_preservesFiniteLimits F1 _
    exact @preservesFiniteLimits_of_natIso _ _ _ _ _ _ (sheafLiftCompIso X).symm this
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _)

theorem sheafLift_preservesEpis : (nativeZariskiSheafLift X).PreservesEpimorphisms where
  preserves {M N} f hf := by
    have hc : PreservesColimitsOfShape WalkingSpan (SheafOfModules.toSheaf X.ringCatSheaf) :=
      TauCeti.SheafOfModules.preservesColimitsOfShape_toSheaf _
    have h0 : Epi ((SheafOfModules.toSheaf X.ringCatSheaf).map f) :=
      @Functor.map_epi _ _ _ _ (SheafOfModules.toSheaf X.ringCatSheaf) _ _ _ f hf
    have h1 : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf X.ringCatSheaf).map f) :=
      (Sheaf.isLocallySurjective_iff_epi'
        (φ := (SheafOfModules.toSheaf X.ringCatSheaf).map f)).2 h0
    have h2 : Presheaf.IsLocallySurjective
        ((AsSmall.equiv.{u, u, u+1} (C := X.Opens)).inverse.inducedTopology
          (Opens.grothendieckTopology X))
        (Functor.whiskerLeft (AsSmall.equiv.{u, u, u+1} (C := X.Opens)).inverse.op
          ((SheafOfModules.toSheaf X.ringCatSheaf).map f).hom) :=
      Presheaf.isLocallySurjective_whisker _ (Opens.grothendieckTopology X) _ _
    have h3 := isLocallySurjective_whiskerRight_ulift (J := (AsSmall.equiv.{u, u, u+1}
      (C := X.Opens)).inverse.inducedTopology (Opens.grothendieckTopology X))
      (Functor.whiskerLeft (AsSmall.equiv.{u, u, u+1} (C := X.Opens)).inverse.op
          ((SheafOfModules.toSheaf X.ringCatSheaf).map f).hom)
    have h4 : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1)).map
          ((nativeZariskiSheafLift X).map f)) := h3
    have h5 : Epi ((SheafOfModules.toSheaf
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1)).map
          ((nativeZariskiSheafLift X).map f)) := inferInstance
    exact (SheafOfModules.toSheaf _).epi_of_epi_map h5

theorem sheafLift_finiteColimits : PreservesFiniteColimits (nativeZariskiSheafLift X) := by
  have := sheafLift_additive X
  have := sheafLift_finiteLimits X
  have := sheafLift_preservesEpis X
  have : (nativeZariskiSheafLift X).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact Functor.preservesFiniteColimits_of_preservesHomology _

end private_lemmas

/-- The native-to-lifted Zariski module functor is additive and exact. -/
@[blueprint "native_zariski_module_lift_exact"]
theorem nativeZariskiModuleLift_exact (X : Scheme.{u}) :
    let F := nativeZariskiModuleLift X
    F.Additive ∧ Limits.PreservesFiniteLimits F ∧ Limits.PreservesFiniteColimits F := by
  have := sheafLift_additive X
  have := sheafLift_finiteLimits X
  have := sheafLift_finiteColimits X
  exact ⟨Functor.additive_of_iso (moduleLiftIso X).symm,
    preservesFiniteLimits_of_natIso (moduleLiftIso X).symm,
    preservesFiniteColimits_of_natIso (moduleLiftIso X).symm⟩

end HodgeAtoms.SchemeEtaleZariski
