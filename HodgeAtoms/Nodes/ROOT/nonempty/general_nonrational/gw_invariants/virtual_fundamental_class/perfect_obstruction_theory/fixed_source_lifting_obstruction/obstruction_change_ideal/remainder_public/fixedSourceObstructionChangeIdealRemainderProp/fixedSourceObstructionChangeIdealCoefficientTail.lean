module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.RingTheory.Extension.SquareZero.Pushout
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import HodgeAtoms.Nodes.def.stack_layer.proper_space_hom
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

/-- The common coefficient-map and obstruction-class conclusion for the remainder package and
the coefficient naturality theorem. -/
@[blueprint "HodgeAtoms.Stack.fixedSourceObstructionChangeIdealCoefficientTail"]
def fixedSourceObstructionChangeIdealCoefficientTail
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (E : TauCeti.SquareZeroExtension.{u} A R M) (m : M →ₗ[R] N)
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of A)) [Smooth q]
    {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (π : X ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of R)))
    (π' : X' ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of E.Ring)))
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom E.π.toRingHom))))
    (fl : HoldsViaSome @Flat π'.hom)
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
        Spec.map (CommRingCat.ofHom (algebraMap A R)))
    {Xnew : AlgSpace.{u}} (jnew : X ⟶ Xnew)
    (πnew : Xnew ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of (E.pushout m).Ring)))
    (sq' : IsPullback jnew π πnew
      (AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom))))
    (fl' : HoldsViaSome @Flat πnew.hom)
    (eM : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom E.π.toRingHom))).obj
      (Spec.map (CommRingCat.ofHom E.π.toRingHom)).ker.sheaf ≅
        tilde (ModuleCat.of (CommRingCat.of R) M))
    (eN : (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom))).obj
        (Spec.map (CommRingCat.ofHom (E.pushout m).π.toRingHom)).ker.sheaf ≅
          tilde (ModuleCat.of (CommRingCat.of R) N)) : Prop :=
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
  let J := (Scheme.Modules.pullback i).obj i.ker.sheaf
  let Jnew := (Scheme.Modules.pullback i').obj i'.ker.sheaf
  let hJ := Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf
  let hJnew := Scheme.Modules.isQuasicoherent_pullback i' i'.ker.sheaf
  let hf₀ : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b) :=
    hf.trans (congrArg (fun g => π ≫ AlgSpace.ofScheme.map g) hb.symm)
  let hf₁ : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i' ≫ b') :=
    hf.trans (congrArg (fun g => π ≫ AlgSpace.ofScheme.map g) hb'.symm)
  let Ω := (HodgeAtoms.schemeDifferentialPair q).1
  let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
  let ΩX : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
    quasiCoherentPullback X Y f Ω
      (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
  let K : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
    quasiCoherentPullback X T π J hJ
  let Knew : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
    quasiCoherentPullback X T π Jnew hJnew
  let F := (SheafOfModules.toSheaf (O X)).obj
    (coefficientSheaf q (i ≫ b) J hJ X (π ≫ AlgSpace.ofScheme.map (i ≫ b)) π rfl f hf₀)
  let Fnew := (SheafOfModules.toSheaf (O X)).obj
    (coefficientSheaf q (i' ≫ b') Jnew hJnew X
      (π ≫ AlgSpace.ofScheme.map (i' ≫ b')) π rfl f hf₁)
  ∃ (k : (Scheme.Modules.pullback a').obj i.ker.sheaf ⟶ i'.ker.sheaf) (φ : F ⟶ Fnew),
    k ≫ i'.ker.sheafι = i.ker.pullbackSheafHom a' ≫ (i.ker.comap a').sheafι ∧
    (let v : J ⟶ Jnew :=
      (Scheme.Modules.pullbackCongr ha.symm).hom.app i.ker.sheaf ≫
        (Scheme.Modules.pullbackComp i' a').inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullback i').map k
     v ≫ eN.hom = eM.hom ≫ tilde.map (ModuleCat.ofHom m) ∧
     ∀ (U : Charts X) (D : F.obj.obj (op U)) (x : ΩX.val.obj (op U)),
       let t := schemeChartToBase U (HodgeAtoms.Stack.ofPresheafHom π.hom)
       let eval := (SheafOfModules.ihomObjEquiv (R := OS) ΩX K U D).val.app (op (Over.mk (𝟙 U)))
       let evalNew := (SheafOfModules.ihomObjEquiv (R := OS) ΩX Knew U (φ.hom.app (op U) D)).val.app
         (op (Over.mk (𝟙 U)))
       evalNew x = ULift.up (((Scheme.Modules.pullback t).map v).app ⊤ (eval x).down)) ∧
    fixedSourceObstructionClass i' hi' b' q jnew π πnew sq' fl' f hf₁ =
      Sheaf.H.map φ 1 (fixedSourceObstructionClass i hi b q j π π' sq fl f hf₀)

end HodgeAtoms.Stack
