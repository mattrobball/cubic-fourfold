module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.SignFamily.defs
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.SignFamily.defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import StacksFrontier.CategoryTheory.Abelian.ExactOnHom

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option linter.style.haveILetI false

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

universe u

@[simp] theorem boolNegEquiv_apply (G : Type*) [AddCommGroup G] (b : Bool) (x : G) :
    boolNegEquiv G b x = if b then -x else x := by
  cases b <;> simp [boolNegEquiv]

@[simp] theorem DmObstructionGroupEquivalences.sign_equivAt
    {S : Scheme.{u}} {moduli : StackOver S} {U Y' : StackInGroupoids.{u}}
    {π : StackInGroupoids.Hom U moduli.X} {F : StackInGroupoids.Hom U Y'}
    {hM : IsDeligneMumford moduli.X} {hU : IsDeligneMumford U} {hY : IsDeligneMumford Y'}
    {E : Der[moduli.X]} {A : DifferentialStackModules Y'}
    (e : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU hY E A)
    (neg : ℤ → Bool)
    (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli)
    (J : DifferentialStackModules (schemeStack T.left))
    (hJ : SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf (Ret[schemeStack T.left])) J) (i : ℤ)
    (x : dmExtGroup hM (schemeStack_isDeligneMumford T.left) g.left E J i) :
    ((e.sign neg).equivAt T g J hJ i).toFun x =
      if neg i then -((e.equivAt T g J hJ i).toFun x) else (e.equivAt T g J hJ i).toFun x := by
  simp [DmObstructionGroupEquivalences.sign, AddEquiv.trans_apply, boolNegEquiv]

theorem dmCohomBaseChangeMap_neg
    {Y T T₁ P P₁ : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T) (hT₁ : IsDeligneMumford T₁)
    (hP : IsDeligneMumford P) (hP₁ : IsDeligneMumford P₁)
    (u : StackInGroupoids.Hom T₁ T)
    (f : StackInGroupoids.Hom P Y) (f₁ : StackInGroupoids.Hom P₁ Y)
    (π : StackInGroupoids.Hom P T) (π₁ : StackInGroupoids.Hom P₁ T₁)
    (v : StackInGroupoids.Hom P₁ P)
    (ef : @Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := P₁.toSchPseudofunctor) (G := Y.toSchPseudofunctor))
      (v.vcomp f) f₁)
    (eπ : @Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := P₁.toSchPseudofunctor) (G := T.toSchPseudofunctor))
      (v.vcomp π) (π₁.vcomp u))
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T) (i : ℤ)
    (z : dmCohomGroup hY hT hP f π A J i) :
    dmCohomBaseChangeMap hY hT hT₁ hP hP₁ u f f₁ π π₁ v ef eπ A J i (-z) =
      - dmCohomBaseChangeMap hY hT hT₁ hP hP₁ u f f₁ π π₁ v ef eπ A J i z := by
  letI : (dmStackDerivedPullback v hP hP₁).Additive := by
    change (CategoryTheory.Sheaf.ringedToposTotalLeftPullback
      (structureSheafCommRing P.toSchPseudofunctor)
      (structureSheafCommRing P₁.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism v hP hP₁)).Additive
    exact Stacks.CategoryTheory.ExactOnHom.additive_of_adjunction
      (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction
        (structureSheafCommRing P.toSchPseudofunctor)
        (structureSheafCommRing P₁.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism v hP hP₁)).derivedAdj
  let z' : 𝟙_ Der[P] ⟶
      (DerivedCategory.singleFunctor (DifferentialStackModules P) (-i)).obj
        (dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J) := z
  change dmCohomBaseChangeMap hY hT hT₁ hP hP₁ u f f₁ π π₁ v ef eπ A J i (-z') =
    - dmCohomBaseChangeMap hY hT hT₁ hP hP₁ u f f₁ π π₁ v ef eπ A J i z'
  simp only [dmCohomBaseChangeMap]
  rw [Functor.map_neg]
  simp only [Preadditive.comp_neg, Preadditive.neg_comp]

theorem dmObstructionGroupIdentificationFamilyWith_sign_witness
    {S : Scheme.{u}} {moduli : StackOver S} {U Y' : StackInGroupoids.{u}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y')
    (E : Der[moduli.X]) (A : DifferentialStackModules Y')
    (neg : ℤ → Bool)
    (e : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU hY E A)
    (h : dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU hY E A
      (some (fun e' => e' = e))) :
    dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU hY E A
      (some (fun e' => e' = e.sign neg)) := by
  obtain ⟨e₁, hlaws, heq⟩ := h
  subst e₁
  obtain ⟨hnat, hbase, hvan⟩ := hlaws
  refine ⟨e.sign neg, ?_, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro T hT g J J' hJ hJ' α i x
    cases hni : neg i
    · simp only [hni, DmObstructionGroupEquivalences.sign_equivAt]
      exact @hnat T hT g J J' hJ hJ' α i x
    · simp only [hni, ite_true, DmObstructionGroupEquivalences.sign_equivAt]
      rw [Preadditive.neg_comp]
      rw [@hnat T hT g J J' hJ hJ' α i x]
  · intro T₁ T hT₁ hT u g J hJ i
    obtain ⟨huJ, hv⟩ := @hbase T₁ T hT₁ hT u g J hJ i
    refine ⟨huJ, ?_⟩
    intro v er eπ hcoh
    dsimp only
    intro x
    have hx := hv v er eπ hcoh x
    simp only [DmObstructionGroupEquivalences.sign_equivAt]
    rw [hx]
    cases neg i
    · simp
    · simp
      rw [dmCohomBaseChangeMap_neg]
  · intro T hT g J hJ i hi
    exact @hvan T hT g J hJ i hi

end HodgeAtoms.Stack
