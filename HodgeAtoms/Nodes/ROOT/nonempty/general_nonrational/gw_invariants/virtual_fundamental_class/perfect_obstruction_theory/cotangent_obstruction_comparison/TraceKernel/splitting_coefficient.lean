module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_hom_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_hom_value

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_hom_splitting
import StacksFrontier.AlgebraicGeometry.Spaces.ShortExactQuasicoherent
public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Functor.LaxMonoidal

universe u

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}}

theorem traceKernel_splitting_coefficient
    (W N : SheafOfModules.{u} (ringCatSheaf R)) [ExactPairing W N]
    {U M : SheafOfModules.{u} (ringCatSheaf R)} (i : M ⟶ U)
    (p : U ⟶ N) (h₀ : W ◁ i ≫ W ◁ p = 0)
    (hE : (ShortComplex.mk (W ◁ i) (W ◁ p) h₀).ShortExact)
    {V V₁ V₂ : C} (a : V ⟶ V₁) (b : V ⟶ V₂)
    (s : N.over V₁ ⟶ U.over V₁) (t : N.over V₂ ⟶ U.over V₂)
    (hs : s ≫ p.over V₁ = 𝟙 _) (ht : t ≫ p.over V₂ = 𝟙 _) :
    ∃ z : (W ⊗ M).val.obj (op V),
      (W ◁ i).val.app (op V) z =
      @Sub.sub ((W ⊗ U).val.obj (op V)) _
        ((W ⊗ U).val.map a.op ((exists_localHom_sections W N).choose U V₁ s))
        ((W ⊗ U).val.map b.op ((exists_localHom_sections W N).choose U V₂ t)) := by
  have keya : (W ◁ p).val.app (op V)
        ((W ⊗ U).val.map a.op ((exists_localHom_sections W N).choose U V₁ s)) =
      (η_ W N).val.app (op V) (1 : R.obj.obj (op V)) := by
    have hnat := PresheafOfModules.naturality_apply (W ◁ p).val a.op
      ((exists_localHom_sections W N).choose U V₁ s)
    rw [localHom_sections_splitting W N p V₁ s hs] at hnat
    have hη := PresheafOfModules.naturality_apply (η_ W N).val a.op
      (1 : R.obj.obj (op V₁))
    have h1 : (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))).val.map a.op
        (1 : R.obj.obj (op V₁)) = (1 : R.obj.obj (op V)) :=
      map_one (R.obj.map a.op).hom
    rw [h1] at hη
    exact hnat.trans hη.symm
  have keyb : (W ◁ p).val.app (op V)
        ((W ⊗ U).val.map b.op ((exists_localHom_sections W N).choose U V₂ t)) =
      (η_ W N).val.app (op V) (1 : R.obj.obj (op V)) := by
    have hnat := PresheafOfModules.naturality_apply (W ◁ p).val b.op
      ((exists_localHom_sections W N).choose U V₂ t)
    rw [localHom_sections_splitting W N p V₂ t ht] at hnat
    have hη := PresheafOfModules.naturality_apply (η_ W N).val b.op
      (1 : R.obj.obj (op V₂))
    have h1 : (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))).val.map b.op
        (1 : R.obj.obj (op V₂)) = (1 : R.obj.obj (op V)) :=
      map_one (R.obj.map b.op).hom
    rw [h1] at hη
    exact hnat.trans hη.symm
  have hdiff : (W ◁ p).val.app (op V)
      (@Sub.sub ((W ⊗ U).val.obj (op V)) _
        ((W ⊗ U).val.map a.op ((exists_localHom_sections W N).choose U V₁ s))
        ((W ⊗ U).val.map b.op ((exists_localHom_sections W N).choose U V₂ t))) = 0 := by
    exact (map_sub ((W ◁ p).val.app (op V)).hom
      ((W ⊗ U).val.map a.op ((exists_localHom_sections W N).choose U V₁ s))
      ((W ⊗ U).val.map b.op ((exists_localHom_sections W N).choose U V₂ t))).trans
      ((congrArg₂ (· - ·) keya keyb).trans (sub_self _))
  obtain ⟨z, hz⟩ :=
    (Stacks.SheafOfModules.exact_val_app_of_shortExact hE (op V) _).mp hdiff
  exact ⟨z, hz⟩

end HodgeAtoms.Stack
