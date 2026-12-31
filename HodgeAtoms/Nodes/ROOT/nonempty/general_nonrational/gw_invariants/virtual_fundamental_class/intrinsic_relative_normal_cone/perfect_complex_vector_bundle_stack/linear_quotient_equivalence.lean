module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard.data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_coherence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_slice_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

/-- For a linear map of two-term complexes of modules that is an isomorphism on kernel
and cokernel, pushforward is a fibrewise equivalence of the abelian quotient stacks and
commutes with the structure-sheaf scalar actions of the module quotient Picard structures. -/
theorem linearQuotientEquivalence
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasSheafify J AddCommGrpCat.{w}]
    (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    {M₀ M₁ M₀' M₁' : SheafOfModules.{w} (ringCatSheaf O)}
    (d : M₀ ⟶ M₁) (d' : M₀' ⟶ M₁')
    (t₀ : M₀ ⟶ M₀') (t₁ : M₁ ⟶ M₁')
    (hlin : d ≫ t₁ = t₀ ≫ d')
    (hker : IsIso (Limits.kernel.map
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d')
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map t₀)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map t₁)
      (by rw [← Functor.map_comp, ← Functor.map_comp, hlin])))
    (hcoker : IsIso (Limits.cokernel.map
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map d')
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map t₀)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map t₁)
      (Eq.symm (by rw [← Functor.map_comp, ← Functor.map_comp, hlin])))) :
    ∃ η : abelianQuotientStack J
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₀)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₁)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map d) ⟶
        abelianQuotientStack J
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₀')
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₁')
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map d'),
      (∀ U : C, (η.app ⟨op U⟩).toFunctor.IsEquivalence) ∧
      ∀ (U : C) (s : O.obj.obj (op U)),
        Nonempty (((quotientPicardLinear O d).scalar U s ⋙ (η.app ⟨op U⟩).toFunctor) ≅
          ((η.app ⟨op U⟩).toFunctor ⋙ (quotientPicardLinear O d').scalar U s)) := by
  let F := SheafOfModules.toSheaf (ringCatSheaf O)
  let A : Sheaf J AddCommGrpCat.{w} := F.obj M₀
  let B : Sheaf J AddCommGrpCat.{w} := F.obj M₁
  let A' : Sheaf J AddCommGrpCat.{w} := F.obj M₀'
  let B' : Sheaf J AddCommGrpCat.{w} := F.obj M₁'
  let δ : A ⟶ B := F.map d
  let δ' : A' ⟶ B' := F.map d'
  let φ₀ : A ⟶ A' := F.map t₀
  let φ₁ : B ⟶ B' := F.map t₁
  let comm : δ ≫ φ₁ = φ₀ ≫ δ' := by
    dsimp [δ, δ', φ₀, φ₁, F]
    rw [← Functor.map_comp, ← Functor.map_comp, hlin]
  have hker' : IsIso (Limits.kernel.map δ δ' φ₀ φ₁ comm) := hker
  have hcoker' : IsIso (Limits.cokernel.map δ δ' φ₀ φ₁ comm.symm) := hcoker
  obtain ⟨ηpf, hηpf, -⟩ := QuotientObject.pushforward_stack_coherence (J := J)
  let η := ηpf δ δ' φ₀ φ₁ comm
  refine ⟨η, ?_, ?_⟩
  · intro U
    rw [hηpf δ δ' φ₀ φ₁ comm U]
    exact (twoTermQuasiIsomorphism_invariance_slice_equivalence
      φ₀ φ₁ comm hker' hcoker' U).1
  · intro U s
    obtain ⟨L₁, hL₁, hsc₁⟩ := moduleQuotient_linearPicard O d
    obtain ⟨L₂, hL₂, hsc₂⟩ := moduleQuotient_linearPicard O d'
    rw [← hL₁, ← hL₂]
    let φU₀ : A.over U ⟶ A'.over U := (J.overPullback AddCommGrpCat U).map φ₀
    let φU₁ : B.over U ⟶ B'.over U := (J.overPullback AddCommGrpCat U).map φ₁
    let δU : A.over U ⟶ B.over U := (J.overPullback AddCommGrpCat U).map δ
    let δU' : A'.over U ⟶ B'.over U := (J.overPullback AddCommGrpCat U).map δ'
    let commU : δU ≫ φU₁ = φU₀ ≫ δU' :=
      (J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk comm) |>.w
    let pT := QuotientObject.pushforward (J := J.over U) φU₀ φU₁ commU
    have hF : (η.app ⟨op U⟩).toFunctor = pT := by
      dsimp [pT, φU₀, φU₁, commU, η]
      exact congrArg (fun k => k.toFunctor) (hηpf δ δ' φ₀ φ₁ comm U)
    rw [hF]
    let sM₀ : A.over U ⟶ A.over U := _root_.SheafOfModules.sliceSMul M₀ U s
    let sM₁ : B.over U ⟶ B.over U := _root_.SheafOfModules.sliceSMul M₁ U s
    let sM₀' : A'.over U ⟶ A'.over U := _root_.SheafOfModules.sliceSMul M₀' U s
    let sM₁' : B'.over U ⟶ B'.over U := _root_.SheafOfModules.sliceSMul M₁' U s
    have cs : δU ≫ sM₁ = sM₀ ≫ δU := sliceSMul_comm d U s
    have cs' : δU' ≫ sM₁' = sM₀' ≫ δU' := sliceSMul_comm d' U s
    have hcomp₀ : sM₀ ≫ φU₀ = φU₀ ≫ sM₀' := (sliceSMul_comm t₀ U s).symm
    have hcomp₁ : sM₁ ≫ φU₁ = φU₁ ≫ sM₁' := (sliceSMul_comm t₁ U s).symm
    obtain ⟨comm₁, ⟨e₁⟩⟩ := hsc₁ U s
    obtain ⟨comm₂, ⟨e₂⟩⟩ := hsc₂ U s
    let e₁' : L₁.scalar U s ≅ QuotientObject.pushforward (J := J.over U) sM₀ sM₁ cs :=
      e₁ ≪≫ eqToIso (QuotientObject.pushforward_congr
        (d := δU) (d' := δU) (φ₀ := sM₀) (ψ₀ := sM₀) (φ₁ := sM₁) (ψ₁ := sM₁)
        rfl rfl comm₁ cs)
    let e₂' : L₂.scalar U s ≅ QuotientObject.pushforward (J := J.over U) sM₀' sM₁' cs' :=
      e₂ ≪≫ eqToIso (QuotientObject.pushforward_congr
        (d := δU') (d' := δU') (φ₀ := sM₀') (ψ₀ := sM₀') (φ₁ := sM₁') (ψ₁ := sM₁')
        rfl rfl comm₂ cs')
    obtain ⟨_, c, -⟩ := QuotientObject.pushforward_coherence (J := J.over U)
    have hpushEq :
        QuotientObject.pushforward (J := J.over U) (sM₀ ≫ φU₀) (sM₁ ≫ φU₁)
            (by rw [← Category.assoc, cs, Category.assoc, commU, Category.assoc]) =
          QuotientObject.pushforward (J := J.over U) (φU₀ ≫ sM₀') (φU₁ ≫ sM₁')
            (by rw [← Category.assoc, commU, Category.assoc, cs', Category.assoc]) := by
      exact QuotientObject.pushforward_congr hcomp₀ hcomp₁ _ _
    let isoCore :=
      (c sM₀ sM₁ cs φU₀ φU₁ commU).symm ≪≫ eqToIso hpushEq ≪≫
        c φU₀ φU₁ commU sM₀' sM₁' cs'
    exact ⟨Functor.isoWhiskerRight e₁' pT ≪≫ isoCore ≪≫
      Functor.isoWhiskerLeft pT e₂'.symm⟩

end HodgeAtoms.Stack
