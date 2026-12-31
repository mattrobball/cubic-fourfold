module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.module_identifications
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.ideal_map


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.fixed_source_map
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)

open Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

/-- Compatible affine presentations of the kernel map suffice to construct
the coefficient map for any morphism of extensions. -/
private theorem exists_changeIdealCoefficientMap_of_kernel_aux
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M_mod N_mod : Type u} [AddCommGroup M_mod] [Module R M_mod]
    [AddCommGroup N_mod] [Module R N_mod]
    (extE : TauCeti.SquareZeroExtension.{u} A R M_mod)
    (extE' : TauCeti.SquareZeroExtension.{u} A R N_mod)
    (toPush : extE.Ring →ₐ[A] extE'.Ring)
    (m : M_mod →ₗ[R] N_mod)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of A)) [Smooth y]
    (X : AlgSpace.{u}) (π : X ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of R)))
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f ≫ AlgSpace.ofScheme.map y =
      π ≫ AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom extE.π.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))))
    (hf₁ : f ≫ AlgSpace.ofScheme.map y =
      π ≫ AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom extE'.π.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A extE'.Ring))))
    (V :
  let i₂ := Spec.map (CommRingCat.ofHom extE.π.toRingHom)
  let i₁ := Spec.map (CommRingCat.ofHom extE'.π.toRingHom)
  let a' := Spec.map (CommRingCat.ofHom toPush.toRingHom)
  let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
  let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
  ((Scheme.Modules.pullback a').obj i₂.ker.sheaf ⟶ i₁.ker.sheaf) → (J₂ ⟶ J₁))
    (hkernel :
  let i₂ := Spec.map (CommRingCat.ofHom extE.π.toRingHom)
  let i₁ := Spec.map (CommRingCat.ofHom extE'.π.toRingHom)
  let a' := Spec.map (CommRingCat.ofHom toPush.toRingHom)
  let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
  let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
  let M₀ := tilde (ModuleCat.of (CommRingCat.of R) M_mod)
  let N₀ := tilde (ModuleCat.of (CommRingCat.of R) N_mod)
  ∃ (eM : J₂ ≅ M₀) (eN : J₁ ≅ N₀)
      (k : (Scheme.Modules.pullback a').obj i₂.ker.sheaf ⟶ i₁.ker.sheaf),
    (∀ x : M_mod, ∃ s : Γ(i₂.ker.sheaf, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of extE.Ring)).hom (i₂.ker.sheafι.app ⊤ s) = extE.ι x ∧
      eM.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction i₂).unit.app i₂.ker.sheaf).app ⊤ s) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) M_mod) ⊤ x) ∧
    (∀ x : N_mod, ∃ s : Γ(i₁.ker.sheaf, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of extE'.Ring)).hom (i₁.ker.sheafι.app ⊤ s) =
        extE'.ι x ∧
      eN.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction i₁).unit.app i₁.ker.sheaf).app ⊤ s) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) N_mod) ⊤ x) ∧
    k ≫ i₁.ker.sheafι = i₂.ker.pullbackSheafHom a' ≫ (i₂.ker.comap a').sheafι ∧
    let v : J₂ ⟶ J₁ :=
      V k
    v ≫ eN.hom = eM.hom ≫ tilde.map (ModuleCat.ofHom m)) : ∃ φ : (SheafOfModules.toSheaf (O X)).obj
        (fixedSourceChartCoefficientModule
          (Spec.map (CommRingCat.ofHom extE.π.toRingHom))
          (Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))) y X π f hf₂) ⟶
      (SheafOfModules.toSheaf (O X)).obj
        (fixedSourceChartCoefficientModule
          (Spec.map (CommRingCat.ofHom extE'.π.toRingHom))
          (Spec.map (CommRingCat.ofHom (algebraMap A extE'.Ring))) y X π f hf₁),

  let i₂ := Spec.map (CommRingCat.ofHom extE.π.toRingHom)
  let b₂' := Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))
  let i₁ := Spec.map (CommRingCat.ofHom extE'.π.toRingHom)
  let F₂ := (SheafOfModules.toSheaf (O X)).obj
    (fixedSourceChartCoefficientModule i₂ b₂' y X π f hf₂)
  let T_sch := Spec (CommRingCat.of R)
  let a' := Spec.map (CommRingCat.ofHom toPush.toRingHom)
  let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
  let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
  let hJ₂ := Scheme.Modules.isQuasicoherent_pullback i₂ i₂.ker.sheaf
  let hJ₁ := Scheme.Modules.isQuasicoherent_pullback i₁ i₁.ker.sheaf
  let M₀ := tilde (ModuleCat.of (CommRingCat.of R) M_mod)
  let N₀ := tilde (ModuleCat.of (CommRingCat.of R) N_mod)
  let Ω := (HodgeAtoms.schemeDifferentialPair y).1
  let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
  let ΩX : SheafOfModules.{u + 1} (ringCatSheaf OS) :=
    quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent y)
  let K₂ : SheafOfModules.{u + 1} (ringCatSheaf OS) :=
    quasiCoherentPullback X T_sch π J₂ hJ₂
  let K₁ : SheafOfModules.{u + 1} (ringCatSheaf OS) :=
    quasiCoherentPullback X T_sch π J₁ hJ₁
  let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)
  ∃ (eM : J₂ ≅ M₀) (eN : J₁ ≅ N₀)
      (k : (Scheme.Modules.pullback a').obj i₂.ker.sheaf ⟶ i₁.ker.sheaf),
    (∀ x : M_mod, ∃ s : Γ(i₂.ker.sheaf, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of extE.Ring)).hom (i₂.ker.sheafι.app ⊤ s) = extE.ι x ∧
      eM.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction i₂).unit.app i₂.ker.sheaf).app ⊤ s) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) M_mod) ⊤ x) ∧
    (∀ x : N_mod, ∃ s : Γ(i₁.ker.sheaf, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of extE'.Ring)).hom (i₁.ker.sheafι.app ⊤ s) =
        extE'.ι x ∧
      eN.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction i₁).unit.app i₁.ker.sheaf).app ⊤ s) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) N_mod) ⊤ x) ∧
    k ≫ i₁.ker.sheafι = i₂.ker.pullbackSheafHom a' ≫ (i₂.ker.comap a').sheafι ∧
    let v : J₂ ⟶ J₁ :=
      V k
    v ≫ eN.hom = eM.hom ≫ tilde.map (ModuleCat.ofHom m) ∧
    ∀ (V : ChartsX) (D : F₂.obj.obj (op V)) (x : ΩX.val.obj (op V)),
      let tv := schemeChartToBase V (algebraicSpaceStackMap π)
      let eval := (SheafOfModules.ihomObjEquiv (R := OS) ΩX K₂ V D).val.app
        (op (Over.mk (𝟙 V)))
      let evalNew := (SheafOfModules.ihomObjEquiv (R := OS) ΩX K₁ V
        (φ.hom.app (op V) D)).val.app (op (Over.mk (𝟙 V)))
      evalNew x = ULift.up (((Scheme.Modules.pullback tv).map v).app ⊤ (eval x).down) := by
  let i₂ := Spec.map (CommRingCat.ofHom extE.π.toRingHom)
  let i₁ := Spec.map (CommRingCat.ofHom extE'.π.toRingHom)
  let b₂ := Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))
  let b₁ := Spec.map (CommRingCat.ofHom (algebraMap A extE'.Ring))
  let a := Spec.map (CommRingCat.ofHom toPush.toRingHom)
  let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
  let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
  refine Exists.elim hkernel fun eM hn => hn.elim fun eN h => h.elim fun k hs => ?_
  have coeff := fixedSourceChartCoefficientModule_map y b₂ b₁ i₂ i₁ X π f hf₂ hf₁ (V k)
  refine coeff.elim fun φ hφ => ?_
  refine ⟨φ, eM, eN, k, hs.1, hs.2.1, hs.2.2.1, ?_, ?_⟩
  · exact hs.2.2.2
  · exact hφ
/-- Compatible affine presentations of the kernel map suffice to construct
the coefficient map for any morphism of extensions. -/
theorem exists_changeIdealCoefficientMap_of_kernel
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M_mod N_mod : Type u} [AddCommGroup M_mod] [Module R M_mod]
    [AddCommGroup N_mod] [Module R N_mod]
    (extE : TauCeti.SquareZeroExtension.{u} A R M_mod)
    (extE' : TauCeti.SquareZeroExtension.{u} A R N_mod)
    (toPush : extE.Ring →ₐ[A] extE'.Ring)
    (m : M_mod →ₗ[R] N_mod)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of A)) [Smooth y]
    (X : AlgSpace.{u}) (π : X ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of R)))
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (ha' : Spec.map (CommRingCat.ofHom extE'.π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom toPush.toRingHom) =
      Spec.map (CommRingCat.ofHom extE.π.toRingHom))
    (hf₂ : f ≫ AlgSpace.ofScheme.map y =
      π ≫ AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom extE.π.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))))
    (hf₁ : f ≫ AlgSpace.ofScheme.map y =
      π ≫ AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom extE'.π.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A extE'.Ring))))
    (hkernel : ∀ rev : Spec.map (CommRingCat.ofHom extE.π.toRingHom) =
      Spec.map (CommRingCat.ofHom extE'.π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom toPush.toRingHom),
  let i₂ := Spec.map (CommRingCat.ofHom extE.π.toRingHom)
  let i₁ := Spec.map (CommRingCat.ofHom extE'.π.toRingHom)
  let a' := Spec.map (CommRingCat.ofHom toPush.toRingHom)
  let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
  let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
  let M₀ := tilde (ModuleCat.of (CommRingCat.of R) M_mod)
  let N₀ := tilde (ModuleCat.of (CommRingCat.of R) N_mod)
  ∃ (eM : J₂ ≅ M₀) (eN : J₁ ≅ N₀)
      (k : (Scheme.Modules.pullback a').obj i₂.ker.sheaf ⟶ i₁.ker.sheaf),
    (∀ x : M_mod, ∃ s : Γ(i₂.ker.sheaf, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of extE.Ring)).hom (i₂.ker.sheafι.app ⊤ s) = extE.ι x ∧
      eM.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction i₂).unit.app i₂.ker.sheaf).app ⊤ s) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) M_mod) ⊤ x) ∧
    (∀ x : N_mod, ∃ s : Γ(i₁.ker.sheaf, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of extE'.Ring)).hom (i₁.ker.sheafι.app ⊤ s) =
        extE'.ι x ∧
      eN.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction i₁).unit.app i₁.ker.sheaf).app ⊤ s) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) N_mod) ⊤ x) ∧
    k ≫ i₁.ker.sheafι = i₂.ker.pullbackSheafHom a' ≫ (i₂.ker.comap a').sheafι ∧
    let v : J₂ ⟶ J₁ :=
      (Scheme.Modules.pullbackCongr rev).hom.app i₂.ker.sheaf ≫
        (Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf ≫
        (Scheme.Modules.pullback i₁).map k
    v ≫ eN.hom = eM.hom ≫ tilde.map (ModuleCat.ofHom m)) : ∃ φ : (SheafOfModules.toSheaf (O X)).obj
        (fixedSourceChartCoefficientModule
          (Spec.map (CommRingCat.ofHom extE.π.toRingHom))
          (Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))) y X π f hf₂) ⟶
      (SheafOfModules.toSheaf (O X)).obj
        (fixedSourceChartCoefficientModule
          (Spec.map (CommRingCat.ofHom extE'.π.toRingHom))
          (Spec.map (CommRingCat.ofHom (algebraMap A extE'.Ring))) y X π f hf₁),
      isChangeIdealCoefficientMap extE extE' toPush m y X π f ha' hf₂ hf₁ φ := by
  -- The definition stores the reversal of ha' as a separate proof. Keep the
  -- identical term inside pullbackCongr to avoid unfolding the module pullbacks.
  exact exists_changeIdealCoefficientMap_of_kernel_aux extE extE' toPush m y X π f hf₂ hf₁
    (
      let i₂ := Spec.map (CommRingCat.ofHom extE.π.toRingHom)
      let i₁ := Spec.map (CommRingCat.ofHom extE'.π.toRingHom)
      let a' := Spec.map (CommRingCat.ofHom toPush.toRingHom)
      fun k => (Scheme.Modules.pullbackCongr (isChangeIdealCoefficientMap._proof_5 extE extE' toPush ha')).hom.app i₂.ker.sheaf ≫
        (Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf ≫
        (Scheme.Modules.pullback i₁).map k) (hkernel (isChangeIdealCoefficientMap._proof_5 extE extE' toPush ha'))

/-- The module map defining a pushout extension induces the prescribed chart
coefficient morphism on any fixed source over the closed affine scheme. -/
theorem exists_pushoutCoefficientMap
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M_mod N_mod : Type u} [AddCommGroup M_mod] [Module R M_mod]
    [AddCommGroup N_mod] [Module R N_mod]
    (extE : TauCeti.SquareZeroExtension.{u} A R M_mod)
    (m : M_mod →ₗ[R] N_mod)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of A)) [Smooth y]
    (X : AlgSpace.{u}) (π : X ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of R)))
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (ha' : Spec.map (CommRingCat.ofHom (extE.pushout m).π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (extE.toPushout m).toRingHom) =
      Spec.map (CommRingCat.ofHom extE.π.toRingHom))
    (hf₂ : f ≫ AlgSpace.ofScheme.map y =
      π ≫ AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom extE.π.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))))
    (hf₁ : f ≫ AlgSpace.ofScheme.map y =
      π ≫ AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom (extE.pushout m).π.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (extE.pushout m).Ring))))
    : ∃ φ : (SheafOfModules.toSheaf (O X)).obj
        (fixedSourceChartCoefficientModule
          (Spec.map (CommRingCat.ofHom extE.π.toRingHom))
          (Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))) y X π f hf₂) ⟶
      (SheafOfModules.toSheaf (O X)).obj
        (fixedSourceChartCoefficientModule
          (Spec.map (CommRingCat.ofHom (extE.pushout m).π.toRingHom))
          (Spec.map (CommRingCat.ofHom (algebraMap A (extE.pushout m).Ring))) y X π f hf₁),
      isChangeIdealCoefficientMap extE (extE.pushout m) (extE.toPushout m) m y X π f ha' hf₂ hf₁ φ := by
  apply exists_changeIdealCoefficientMap_of_kernel extE (extE.pushout m) (extE.toPushout m)
    m y X π f ha' hf₂ hf₁
  intro rev
  have heq : rev = ha'.symm := rfl
  rw [heq]
  have models := fixedSourceObstructionChangeIdealModuleIdentifications extE m
  let eM := models.choose
  have hn := models.choose_spec
  let eN := hn.choose
  have hp := hn.choose_spec
  have ideal := fixedSourceObstructionChangeIdealIdealMap extE m ha' eM eN hp.1 hp.2
  let k := ideal.choose
  exact ⟨eM, eN, k, hp.1, hp.2, ideal.choose_spec⟩

end HodgeAtoms.Stack
