module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic

import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.SectionUniverseLift

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

/-- Any R-derivation to a sheaf in larger universe is induced by a morphism from the lifted
differentials. -/
@[blueprint "ulift_relative_differentials_universal_from_derivation"]
theorem uliftRelativeDifferentialsUniversalFromDerivation {R : CommRingCat.{u}} {X : Scheme.{u}}
    [X.Over (Spec R)] (E : SheafOfModules.{u + 1} X.ringCatSheaf)
    (δ : PresheafOfModulesOfCommRing.Derivation' E.val (X.baseRingToStructurePresheaf R)) :
    ∃ f : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj (X.relativeDifferentials R).val) ⟶ E.val,
      ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
        f.app (op U) (ULift.up ((X.universalDerivation R).d x)) = δ.d (X := op U) x := by
  let P := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
    (X.baseRingToStructurePresheaf R)
  let d := PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
    (X.baseRingToStructurePresheaf R)
  -- Lift the sectionwise Kähler maps. Their naturality can be checked on generators.
  have H : ∃ g : (Stacks.PresheafOfModules.uliftSections.{u + 1} P) ⟶ E.val, ∀ (U : X.Opensᵒᵖ) (x : X.presheaf.obj U),
      g.app U (ULift.up (d.d x)) = δ.d x := by
    have hsec {A B : CommRingCat.{u}} {φ : A ⟶ B} {M : ModuleCat.{u + 1} B}
        (D : M.Derivation φ) :
        ∃ e : ModuleCat.of B (ULift.{u + 1} (CommRingCat.KaehlerDifferential φ)) ⟶ M,
          ∀ x : B, e (ULift.up (CommRingCat.KaehlerDifferential.d x)) = D.d x := by
      let := φ.hom.toAlgebra
      let := Module.compHom M φ.hom
      have : IsScalarTower A B M := IsScalarTower.of_compHom A B M
      let L : ULift.{u + 1} (KaehlerDifferential A B) →ₗ[B] M :=
        D.liftKaehlerDifferential.comp
          (ULift.moduleEquiv (R := B) (M := KaehlerDifferential A B)).toLinearMap
      refine ⟨ModuleCat.ofHom L, fun x ↦ ?_⟩
      exact D.liftKaehlerDifferential_comp_D x
    have hext {A B : CommRingCat.{u}} {φ : A ⟶ B} {M : ModuleCat.{u + 1} B}
        {a b : ModuleCat.of B (ULift.{u + 1} (CommRingCat.KaehlerDifferential φ)) ⟶ M}
        (h : ∀ x : B, a (ULift.up (CommRingCat.KaehlerDifferential.d x)) =
          b (ULift.up (CommRingCat.KaehlerDifferential.d x))) : a = b := by
      let := φ.hom.toAlgebra
      have hab : a.hom.comp ULift.moduleEquiv.symm.toLinearMap =
          b.hom.comp ULift.moduleEquiv.symm.toLinearMap :=
        LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation A B) h
      ext x
      exact DFunLike.congr_fun hab x.down
    choose e he using fun U ↦ hsec (PresheafOfModulesOfCommRing.Derivation'.app δ U)
    refine ⟨PresheafOfModulesOfCommRing.homMk (M₁ := (Stacks.PresheafOfModules.uliftSections.{u + 1} P))
      (M₂ := E.val) e ?_, fun U x ↦ he U x⟩
    intro U V i
    refine hext (φ := (X.baseRingToStructurePresheaf R).app U) (fun x ↦ ?_)
    exact (congrArg (fun z ↦ e V (ULift.up z)) (d.d_map i x).symm).trans
      ((he V _).trans ((δ.d_map i x).trans
        (congrArg (fun z ↦ E.val.map i z) (he U x).symm)))
  obtain ⟨g, hg⟩ := H
  -- The lifted unit becomes invertible after sheafification in the larger universe.
  let J := Opens.grothendieckTopology X
  have := Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1} J
  have := Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1} J
  let α := 𝟙 X.ringCatSheaf.obj
  let η := Stacks.PresheafOfModules.uliftSheafificationUnit.{u, u, u, u, u + 1}
    (R := X.ringCatSheaf) α P
  have hη := Stacks.PresheafOfModules.w_uliftSheafificationUnit.{u, u, u, u, u + 1}
    (R := X.ringCatSheaf) α P
  have F : ∃ f, η ≫ f = g := by
    let L := PresheafOfModules.sheafification.{u + 1} (R := X.ringCatSheaf) α
    let adj := PresheafOfModules.sheafificationAdjunction.{u + 1} (R := X.ringCatSheaf) α
    let i := Localization.isoOfHom L (J.W.inverseImage
      (PresheafOfModules.toPresheaf X.ringCatSheaf.obj)) η hη
    refine ⟨adj.homEquiv _ E (i.inv ≫ (adj.homEquiv _ E).symm g), ?_⟩
    refine (adj.homEquiv_naturality_left η _).symm.trans ?_
    exact (congrArg (adj.homEquiv _ E) (i.hom_inv_id_assoc _)).trans
      ((adj.homEquiv _ E).apply_symm_apply g)
  obtain ⟨f, hf⟩ := F
  -- Compare the scheme differentials to the small sheafification by universality.
  let M : X.Modules := (PresheafOfModules.sheafification.{u} (R := X.ringCatSheaf) α).obj P
  let d' : M.Derivation R := d.postcomp
    ((PresheafOfModules.sheafificationAdjunction.{u} (R := X.ringCatSheaf) α).unit.app P)
  let a := (X.relativeDifferentialsHomEquiv R M).symm d'
  refine ⟨Stacks.PresheafOfModules.ulift.{u + 1}.map a.val ≫ f, fun U x ↦ ?_⟩
  have ha : a.val.app (op U) ((X.universalDerivation R).d x) = d'.d x :=
    PresheafOfModulesOfCommRing.Derivation.congr_d
      (X.relativeDifferentialsHomEquiv_symm_fac R d') x
  refine (congrArg (fun z ↦ f.app (op U) (ULift.up z)) ha).trans ?_
  exact (congrArg (fun (k : (Stacks.PresheafOfModules.uliftSections.{u + 1} P) ⟶ E.val) ↦
    k.app (op U) (ULift.up (d.d x))) hf).trans (hg _ _)

end HodgeAtoms.Stack
