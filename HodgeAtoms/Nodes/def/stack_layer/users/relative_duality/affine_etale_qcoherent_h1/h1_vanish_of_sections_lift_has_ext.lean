module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Abelian
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.CohomologyOfModules
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.BigSiteColimits.PresentationLifting
import StacksFrontier.CategoryTheory.Sites.Modules.ExtendScalarsAdjunction
import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison
import StacksCore.CategoryTheory.Abelian.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u r w e

/-- Same vanishing criterion as `h1VanishOfSectionsLift`, but `HasExt` may sit at an
independent universe (typically the one supplied by `HasExt.standard` on the sheaf
category). Middle-term vanishing uses torsion-free Ext-acyclicity of the underlying
abelian sheaf of an injective module sheaf (Stacks 03FD), not injectivity in `Ab`. -/
@[blueprint "def.stack_layer.users.relative_duality.affine_etale_qcoherent_h1.h1_vanish_of_sections_lift_has_ext"]
theorem h1VanishOfSectionsLiftHasExt
    {C : Type u} [Category.{u, u} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max u r w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u r w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u r w}]
    [HasExt.{e} (Sheaf J AddCommGrpCat.{max u r w})]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{max u r w})]
    (R : Sheaf J RingCat.{r}) (N : SheafOfModules.{max u r w} R)
    {T : C} (hT : Limits.IsTerminal T)
    (hLift : ∀ {P Q : SheafOfModules.{max u r w} R} (p : P ⟶ Q) [Epi p],
      Nonempty (Limits.kernel p ≅ N) →
      ∀ s : Q.sections, ∃ t : P.sections, SheafOfModules.sectionsMap p t = s) :
    Subsingleton (Sheaf.H ((SheafOfModules.toSheaf R).obj N) 1) := by
  have : EnoughInjectives (SheafOfModules.{max u r w} R) :=
    Stacks.Cohomology.SiteModules.moduleSheavesEnoughInjectives R
  obtain ⟨pres⟩ := EnoughInjectives.presentation (C := SheafOfModules.{max u r w} R) N
  let I := pres.J
  let i : N ⟶ I := pres.f
  have : Injective I := pres.injective
  have : Mono i := pres.mono
  have hSM : (ShortComplex.cokernelSequence i).ShortExact :=
    TauCeti.cokernelSequence_shortExact i
  have hSA : ((ShortComplex.cokernelSequence i).map (SheafOfModules.toSheaf R)).ShortExact :=
    hSM.map_of_epi _
  have hsurj : ∀ y : (((SheafOfModules.toSheaf R).obj (Limits.cokernel i)).obj.obj
        (op T) : Type _),
      ∃ x : (((SheafOfModules.toSheaf R).obj I).obj.obj (op T) : Type _),
        ConcreteCategory.hom
          (((SheafOfModules.toSheaf R).map (Limits.cokernel.π i)).hom.app (op T)) x = y := by
    intro y
    let sQ : (Limits.cokernel i).sections :=
      (Stacks.PresheafOfModules.sectionsEquivObjOfIsTerminal (Limits.cokernel i).val hT).symm y
    obtain ⟨tP, htP⟩ := hLift (Limits.cokernel.π i)
      ⟨(Stacks.CategoryTheory.Abelian.isoKernelCokernel i).symm⟩ sQ
    refine ⟨tP.val (op T), ?_⟩
    have hval := congrArg (fun s => s.val (op T)) htP
    have hy : sQ.val (op T) = y :=
      (Stacks.PresheafOfModules.sectionsEquivObjOfIsTerminal (Limits.cokernel i).val hT).apply_symm_apply y
    rw [hy] at hval
    exact hval
  -- Middle term: Ext^1(Z_C, toSheaf I) = 0 by torsion-free acyclicity (Stacks 03FD).
  have hmid : Subsingleton
      (Sheaf.H (((ShortComplex.cokernelSequence i).map
        (SheafOfModules.toSheaf R)).X₂) 1) := by
    change Subsingleton (Sheaf.H ((SheafOfModules.toSheaf R).obj I) 1)
    refine ⟨fun a b => ?_⟩
    have ha : a = 0 :=
      Stacks.SheafOfModules.ext_eq_zero_of_isTorsionFree.{e, max u w, r, u, u} J R I _
        (Stacks.ModuleSheafCohomology.isTorsionFree_sheafify J _
          (fun _ => (Module.Flat.isTorsionFree :
            Module.IsTorsionFree ℤ (ULift.{max u r w} ℤ)))) 0 a
    have hb : b = 0 :=
      Stacks.SheafOfModules.ext_eq_zero_of_isTorsionFree.{e, max u w, r, u, u} J R I _
        (Stacks.ModuleSheafCohomology.isTorsionFree_sheafify J _
          (fun _ => (Module.Flat.isTorsionFree :
            Module.IsTorsionFree ℤ (ULift.{max u r w} ℤ)))) 0 b
    rw [ha, hb]
  have key : ∀ x : Sheaf.H (((ShortComplex.cokernelSequence i).map
        (SheafOfModules.toSheaf R)).X₁) 1, x = 0 := by
    intro x
    have hfx : Sheaf.H.map (((ShortComplex.cokernelSequence i).map
        (SheafOfModules.toSheaf R)).f) 1 x = 0 := Subsingleton.elim _ _
    obtain ⟨z, hz⟩ := Sheaf.H.longSequence_exact₁ hSA x hfx (n₀ := 0) rfl
    obtain ⟨t, ht⟩ := hsurj (Sheaf.H.equiv₀ _ hT z)
    have ht' : ConcreteCategory.hom
        ((((ShortComplex.cokernelSequence i).map
          (SheafOfModules.toSheaf R)).g).hom.app (op T)) t =
        Sheaf.H.equiv₀ _ hT z := ht
    have hz2 : z = Sheaf.H.map (((ShortComplex.cokernelSequence i).map
          (SheafOfModules.toSheaf R)).g) 0
        ((Sheaf.H.equiv₀ _ hT).symm t) := by
      have hnat := Sheaf.H.equiv₀_symm_naturality hT
        (((ShortComplex.cokernelSequence i).map (SheafOfModules.toSheaf R)).g) t
      rw [ht'] at hnat
      exact (hnat.trans (AddEquiv.symm_apply_apply _ z)).symm
    have hex3 := (ShortComplex.ab_exact_iff_function_exact _).1
      (Sheaf.H.longSequence_exact₃' hSA 0 1 rfl)
    have hδ : Sheaf.H.δ hSA 0 1 rfl
        (Sheaf.H.map (((ShortComplex.cokernelSequence i).map
          (SheafOfModules.toSheaf R)).g) 0
          ((Sheaf.H.equiv₀ _ hT).symm t)) = 0 :=
      hex3.apply_apply_eq_zero _
    rw [← hz, hz2, hδ]
  exact ⟨fun a b => by rw [key a, key b]⟩

end HodgeAtoms.Stack
