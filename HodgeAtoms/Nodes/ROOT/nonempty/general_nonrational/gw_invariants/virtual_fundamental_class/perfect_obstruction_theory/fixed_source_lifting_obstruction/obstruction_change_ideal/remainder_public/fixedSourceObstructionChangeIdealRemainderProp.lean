module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.RingTheory.Extension.SquareZero.Pushout
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import HodgeAtoms.Nodes.def.stack_layer.proper_space_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.remainder_public.fixedSourceObstructionChangeIdealRemainderProp.fixedSourceObstructionChangeIdealCoefficientTail
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.Sigma.Interval
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.SetTheory.Cardinal.Free

public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
set_option maxRecDepth 4096

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)

/-- The result package after the affine square-zero maps and pushout identities. -/
def fixedSourceObstructionChangeIdealRemainderProp
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (E : TauCeti.SquareZeroExtension.{u} A R M) (m : M →ₗ[R] N)
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of A)) [Smooth q]
    {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (π : X ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of R)))
    (π' : X' ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of E.Ring)))
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom E.π.toRingHom))))
    (pr : IsProperHom π.hom) (fl : HoldsViaSome @Flat π'.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q =
      π ≫ AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom (algebraMap A R))))
    (hi : IsSquareZeroThickening (Spec.map (CommRingCat.ofHom E.π.toRingHom)))
    (hi' : IsSquareZeroThickening
      (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)))
    (ha : Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom) =
        Spec.map (CommRingCat.ofHom E.π.toRingHom))
    (hb : Spec.map (CommRingCat.ofHom E.π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A E.Ring)) =
        Spec.map (CommRingCat.ofHom (algebraMap A R)))
    (hb' : Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (E.pushout m).Ring)) =
        Spec.map (CommRingCat.ofHom (algebraMap A R))) :
  Prop :=
    let T := Spec (CommRingCat.of R)
    let M₀ := tilde (ModuleCat.of (CommRingCat.of R) M)
    let N₀ := tilde (ModuleCat.of (CommRingCat.of R) N)
    let i := Spec.map (CommRingCat.ofHom E.π.toRingHom)
    let b := Spec.map (CommRingCat.ofHom (algebraMap A E.Ring))
    let E' := E.pushout m
    let i' := Spec.map (CommRingCat.ofHom E'.π.toRingHom)
    let b' := Spec.map (CommRingCat.ofHom (algebraMap A E'.Ring))
    let a' := Spec.map (CommRingCat.ofHom (E.toPushout m).toRingHom)
    letI : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    ∃ (Xnew : AlgSpace.{u}) (c' : Xnew ⟶ X')
        (πnew : Xnew ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of E'.Ring)))
        (baseChange : IsPullback c' πnew π' (AlgSpace.ofScheme.map a')),
      let comm : j ≫ π' = (π ≫ AlgSpace.ofScheme.map i') ≫ AlgSpace.ofScheme.map a' := by
        rw [Category.assoc, ← Functor.map_comp, ha, sq.w]
      let jnew : X ⟶ Xnew := baseChange.lift j (π ≫ AlgSpace.ofScheme.map i') comm
      ∃ (sq' : IsPullback jnew π πnew (AlgSpace.ofScheme.map i'))
        (fl' : HoldsViaSome @Flat πnew.hom),
      jnew ≫ c' = j ∧
      (∀ x : M, E.toPushout m (E.ι x) = E'.ι (m x)) ∧
      let J := (Scheme.Modules.pullback i).obj i.ker.sheaf
      let Jnew := (Scheme.Modules.pullback i').obj i'.ker.sheaf
      let hJ := Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf
      let hJnew := Scheme.Modules.isQuasicoherent_pullback i' i'.ker.sheaf
      let hf₀ : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b) :=
        hf.trans (congrArg (fun g => π ≫ AlgSpace.ofScheme.map g) hb.symm)
      let hf₁ : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i' ≫ b') :=
        hf.trans (congrArg (fun g => π ≫ AlgSpace.ofScheme.map g) hb'.symm)
      ∃ (eM : J ≅ M₀) (eN : Jnew ≅ N₀),
        (∀ m : M, ∃ x : Γ(i.ker.sheaf, ⊤),
          (Scheme.ΓSpecIso (CommRingCat.of E.Ring)).hom (i.ker.sheafι.app ⊤ x) = E.ι m ∧
          eM.hom.app ⊤
            (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app i.ker.sheaf).app ⊤ x) =
            tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) M) ⊤ m) ∧
        (∀ n : N, ∃ x : Γ(i'.ker.sheaf, ⊤),
          (Scheme.ΓSpecIso (CommRingCat.of E'.Ring)).hom (i'.ker.sheafι.app ⊤ x) = E'.ι n ∧
          eN.hom.app ⊤
            (((Scheme.Modules.pullbackPushforwardAdjunction i').unit.app i'.ker.sheaf).app ⊤ x) =
            tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) N) ⊤ n) ∧
        (∀ {V V' : Scheme.{u}} (p : V ⟶ T) (p' : V' ⟶ Spec (CommRingCat.of E'.Ring))
          [Flat p'] (jV : V ⟶ V') (sV : IsPullback jV p p' i'),
          IsIso (i'.ker.pullbackSheafHom p') ∧
          i'.ker.pullbackSheafHom p' ≫ (i'.ker.comap p').sheafι =
            (Scheme.Modules.pullback p').map i'.ker.sheafι ≫
              (Scheme.Modules.pullbackObjUnitIso p').hom ∧
          jV.ker = i'.ker.comap p' ∧
          IsIso ((Scheme.Modules.pullback p).map eN.inv ≫
            ((Scheme.Modules.pullbackComp p i').app i'.ker.sheaf).hom ≫
            ((Scheme.Modules.pullbackCongr sV.w.symm).app i'.ker.sheaf).hom ≫
            ((Scheme.Modules.pullbackComp jV p').app i'.ker.sheaf).inv ≫
            (Scheme.Modules.pullback jV).map (i'.ker.pullbackSheafHom p'))) ∧
        fixedSourceObstructionChangeIdealCoefficientTail
          E m q j π π' sq fl f hf hi hi' ha hb hb' jnew πnew sq' fl' eM eN


end HodgeAtoms.Stack
