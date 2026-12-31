module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.standard_section
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.zero_section_cone.points
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- Projecting to the standard second bundle sends a section to its second component,
with the same comparison over the base. -/
theorem coneSpecialization_projectSection {k : Type} [Field k]
    {M : StackOver (Spec (CommRingCat.of k))} (hM : IsSeparatedDMFiniteType M)
    {r s : ℕ} {E N : StackFiniteLocallyFreeModule M.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 s N)
    (L : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 (r + s) (stackFiniteLocallyFree_biprod E N))
    (hstd :
      ∀ {Y : StackInGroupoids.{0}}
      (f : Y.toSchPseudofunctor ⟶
        (cartesianBundleSectionStack M.X (bundleSectionSheaf M.X N)).1.toSchPseudofunctor)
      (y : Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor),
      V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map f).obj y)) =
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf M.X N) f y).trans
            (congrArg (fun G => G.obj y)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f
                (cartesianBundleSectionStack M.X (bundleSectionSheaf M.X N)).2.1))).symm).op
          (cast (congrArg (fun P => (P ⋙ CategoryTheory.forget AddCommGrpCat).obj
              (op (cartesianBundleSectionStack_base (bundleSectionSheaf M.X N) f y)))
            (bundleSectionSheaf_obj M.X N))
            (cartesianBundleSectionStack_sec (bundleSectionSheaf M.X N) f y)))
    {C : StackInGroupoids.{0}} (e : StackInGroupoids.Hom C L.total) (ζ : StackInGroupoids.Hom C M.X)
    (χ : @Iso (C.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (e.vcomp L.proj) ζ) :
    let b := e.vcomp (sectionProductSnd (V₂ := V) (V₁₂ := L) hM).left
    ∃ χ' : @Iso (C.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (b.vcomp V.proj) ζ,
      ∀ (y : C.toSchPseudofunctor.CoGrothendieck)
        (t : (stackFiniteLocallyFree_biprod E N).carrier.val.obj (op ((map ζ).obj y))),
      L.universal.1 (op ((map e).obj y)) =
        ((stackFiniteLocallyFree_biprod E N).carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((coGrothendieckMapIso χ).hom.app y).op t →
      V.universal.1 (op ((map b).obj y)) =
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((coGrothendieckMapIso χ').hom.app y).op
          ((stackFiniteLocallyFree_biprod_snd E N).val.app (op ((map ζ).obj y)) t) := by
  intro b
  have hs : ∀ {Y : StackInGroupoids.{0}} (f : Y.toSchPseudofunctor ⟶ V.total.toSchPseudofunctor)
      (y : Y.toSchPseudofunctor.CoGrothendieck), HEq (V.universal.1 (op ((map f).obj y)))
        (cartesianBundleSectionStack_sec (bundleSectionSheaf M.X N) f y) := by
    intro Y f y
    rw [hstd f y]
    exact (presheaf_map_eqToHom_heq (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) _ _).trans
      (cast_heq _ _)
  have hb : b.vcomp V.proj = e.vcomp L.proj :=
    (strongTrans_vcomp_assoc e _ V.proj).trans (congrArg e.vcomp
      (sectionProductSnd_proj (V₂ := V) (V₁₂ := L) hM))
  have trans {a a' : StackInGroupoids.Hom C M.X} (h : a = a')
      (ι : @Iso (C.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory a' ζ) :
      ∃ ι' : @Iso (C.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory a ζ,
        ∀ y (v : N.carrier.val.obj (op ((map ζ).obj y))),
          HEq (N.carrier.val.map ((coGrothendieckMapIso ι').hom.app y).op v)
            (N.carrier.val.map ((coGrothendieckMapIso ι).hom.app y).op v) := by
    subst h
    exact ⟨ι, fun _ _ => HEq.rfl⟩
  obtain ⟨χ', hχ'⟩ := trans hb χ
  refine ⟨χ', fun y t ht => eq_of_heq ?_⟩
  refine (universal_sectionProductSnd_heq hM V L hs ((map e).obj y)).trans ?_
  refine HEq.trans ?_ (hχ' y _).symm
  rw [ht]
  have nat := ((PresheafOfModules.toPresheaf _).map (stackFiniteLocallyFree_biprod_snd E N).val).naturality
      ((coGrothendieckMapIso χ).hom.app y).op
  exact heq_of_eq (ConcreteCategory.congr_hom nat t)
end HodgeAtoms.Stack
