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

theorem traceKernel_section_contraction
    (W N : SheafOfModules.{u} (ringCatSheaf R)) [ExactPairing W N]
    {U M : SheafOfModules.{u} (ringCatSheaf R)} (i : M ⟶ U)
    {V V₁ V₂ : C} (a : V ⟶ V₁) (b : V ⟶ V₂)
    (s : N.over V₁ ⟶ U.over V₁) (t : N.over V₂ ⟶ U.over V₂)
    (z : (W ⊗ M).val.obj (op V))
    (hz :
      (W ◁ i).val.app (op V) z =
      @Sub.sub ((W ⊗ U).val.obj (op V)) _
        ((W ⊗ U).val.map a.op ((exists_localHom_sections W N).choose U V₁ s))
        ((W ⊗ U).val.map b.op ((exists_localHom_sections W N).choose U V₂ t))) :
    ∀ {L : C} (h : L ⟶ V) (n : N.val.obj (op L)),
      @Sub.sub (U.val.obj (op L)) _ ((s.val.app (op (Over.mk (h ≫ a)))).hom n)
          ((t.val.app (op (Over.mk (h ≫ b)))).hom n) =
        (i.val.app (op L)).hom
          (((α_ N W M).inv ≫ ε_ W N ▷ M ≫ (λ_ M).hom).val.app (op L)
            ((μ (SheafOfModules.forget (ringCatSheaf R)) N (W ⊗ M)).app (op L)
              (n ⊗ₜ[R.obj.obj (op L)] (W ⊗ M).val.map h.op z))) := by
  intro L h n
  obtain ⟨r, hr⟩ := ((exists_localHom_sections W N).choose M V).surjective z
  obtain ⟨s', hs⟩ := ((exists_localHom_sections W N).choose U V).surjective
    ((W ⊗ U).val.map a.op ((exists_localHom_sections W N).choose U V₁ s))
  obtain ⟨t', ht⟩ := ((exists_localHom_sections W N).choose U V).surjective
    ((W ⊗ U).val.map b.op ((exists_localHom_sections W N).choose U V₂ t))
  have key : s' - t' = r ≫ i.over V := by
    have h2 : (exists_localHom_sections W N).choose U V s' -
          (exists_localHom_sections W N).choose U V t' =
        (W ◁ i).val.app (op V) z := by
      rw [hs, ht]
      exact hz.symm
    have hsec : (exists_localHom_sections W N).choose U V (s' - t') =
        (exists_localHom_sections W N).choose U V (r ≫ i.over V) := by
      refine (map_sub _ _ _).trans (h2.trans ?_)
      rw [← hr, (exists_localHom_sections W N).choose_spec.2.1 i V r]
    exact EquivLike.injective _ hsec
  have key2 : s' = t' + (r ≫ i.over V) := sub_eq_iff_eq_add'.mp key
  have hev := congrArg
    (fun φ : N.over V ⟶ U.over V => (φ.val.app (op (Over.mk h))).hom n) key2
  simp only [SheafOfModules.add_val, PresheafOfModules.add_app,
    SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_add,
    ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply] at hev
  have hover : ((i.over V).val.app (op (Over.mk h))).hom
        ((r.val.app (op (Over.mk h))).hom n) =
      (i.val.app (op L)).hom ((r.val.app (op (Over.mk h))).hom n) :=
    Stacks.SheafOfModules.overFunctor_map_val_app_apply V i (op (Over.mk h)) _
  rw [hover] at hev
  have hrval : (r.val.app (op (Over.mk h))).hom n =
      ((α_ N W M).inv ≫ ε_ W N ▷ M ≫ (λ_ M).hom).val.app (op L)
        ((μ (SheafOfModules.forget (ringCatSheaf R)) N (W ⊗ M)).app (op L)
          (n ⊗ₜ[R.obj.obj (op L)] (W ⊗ M).val.map h.op z)) := by
    have h₁ := localHom_sections_value W N M h r n
    rw [hr] at h₁
    exact h₁
  rw [hrval] at hev
  have hdiff : (s'.val.app (op (Over.mk h))).hom n -
        (t'.val.app (op (Over.mk h))).hom n =
      (i.val.app (op L)).hom
        (((α_ N W M).inv ≫ ε_ W N ▷ M ≫ (λ_ M).hom).val.app (op L)
          ((μ (SheafOfModules.forget (ringCatSheaf R)) N (W ⊗ M)).app (op L)
            (n ⊗ₜ[R.obj.obj (op L)] (W ⊗ M).val.map h.op z))) :=
    sub_eq_iff_eq_add'.mpr hev
  have hsval : (s.val.app (op (Over.mk (h ≫ a)))).hom n =
      (s'.val.app (op (Over.mk h))).hom n := by
    rw [localHom_sections_value W N U (h ≫ a) s, localHom_sections_value W N U h s',
      op_comp, PresheafOfModules.map_comp_apply, ← hs]
  have htval : (t.val.app (op (Over.mk (h ≫ b)))).hom n =
      (t'.val.app (op (Over.mk h))).hom n := by
    rw [localHom_sections_value W N U (h ≫ b) t, localHom_sections_value W N U h t',
      op_comp, PresheafOfModules.map_comp_apply, ← ht]
  rw [hsval, htval]
  exact hdiff

end HodgeAtoms.Stack
