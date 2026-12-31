module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.TwistedInverseImage
public import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DirectImage
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import Oka.AlgebraicGeometry.Modules.CocycleTwist
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedOfExactFunctor
import StacksFrontier.AlgebraicGeometry.DerivedPushforward.IsoTransport
import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImage.BaseChange
import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImageFTS.Basic
import StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.StandardModel
import StacksFrontier.AlgebraicGeometry.Perfect.RegularAnyModel
import StacksFrontier.AlgebraicGeometry.Constructions.ProjTwist
import TauCeti.RingTheory.Localization.Module

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Scheme.Modules (derivedStructureSheaf)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)

namespace HodgeAtoms

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

set_option quotPrecheck false in
local notation "O₀[" S "]" =>
  (DerivedCategory.singleFunctor (Scheme.Modules S) 0).obj
    (SheafOfModules.unit (Scheme.ringCatSheaf S))

/-- The StacksFrontier twisting sheaf on `Proj` (the shifted graded regular
module) is isomorphic to the TauCeti twisting sheaf (homogeneous fractions),
in every degree. -/
private theorem stacksTwistIsoTauCeti {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (d : ℤ) :
    Nonempty ((Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf 𝒜 d :
        (Proj 𝒜).Modules) ≅ Proj.twistingSheaf 𝒜 d) := by
  let M : (Proj 𝒜).Modules :=
    Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf 𝒜 d
  let L := Proj.twistingSheaf 𝒜 d
  let e (x : ProjectiveSpectrum 𝒜) :=
    LocalizedModule.equivLocalization x.asHomogeneousIdeal.toIdeal.primeCompl
  have hshift (a : A) (i j : ℕ) (h : (j : ℤ) = (i : ℤ) + d) :
      a ∈ Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistGrading 𝒜 d
          (i : ℤ) ↔ a ∈ 𝒜 j := by
    rw [Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistGrading_apply, ← h,
      Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.integerGrading_natCast,
      Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.mem_homogeneousSubmodule]
  let f (V : (Proj 𝒜).Opens) : Γ(M, V) →+ Γ(L, V) :=
    { toFun := fun a => ⟨fun x => e x.val (a.val x), by
        intro x
        obtain ⟨W, hx, j, i, r, s, hr, hs, h, hw⟩ := a.property x
        by_cases hi : 0 ≤ (i : ℤ) + d
        · refine ⟨W, hx, j, i, ((i : ℤ) + d).toNat, Int.toNat_of_nonneg hi,
            ⟨r, (hshift r i ((i : ℤ) + d).toNat (Int.toNat_of_nonneg hi)).mp hr⟩,
            ⟨s, hs⟩, h, fun y => ?_⟩
          exact (congrArg (e y.val) (hw y)).trans
            (LocalizedModule.equivLocalization_mk _ _ _)
        · push Not at hi
          have hr0 : r = 0 := by
            have hmem : r ∈ Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.integerGrading
                𝒜 ((i : ℤ) + d) := by
              rwa [Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistGrading_apply] at hr
            rw [Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.integerGrading_neg 𝒜 _ hi]
              at hmem
            simpa using hmem
          obtain ⟨l, hl, p, hp, hpx⟩ := x.val.exists_le_mem_notMem ((-d).toNat + 1)
          have hd0 : (0 : ℤ) ≤ -d := by omega
          have hcast : (((-d).toNat + 1 : ℕ) : ℤ) = -d + 1 := by
            push_cast
            rw [Int.toNat_of_nonneg hd0]
          have hnonneg : 0 ≤ (l : ℤ) + d := by
            have hl' : (((-d).toNat + 1 : ℕ) : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl
            omega
          refine ⟨W ⊓ Proj.basicOpen 𝒜 p, ⟨hx, hpx⟩, (homOfLE inf_le_left) ≫ j,
            l, ((l : ℤ) + d).toNat, Int.toNat_of_nonneg hnonneg,
            ⟨0, zero_mem _⟩, ⟨p, hp⟩, (fun y => y.property.2), fun y => ?_⟩
          dsimp only
          rw [show a.val ((homOfLE inf_le_left ≫ j) y) =
              LocalizedModule.mk r ⟨s, h ⟨y.val, y.property.1⟩⟩ from
            hw ⟨y.val, y.property.1⟩, hr0]
          simp [Localization.mk_zero]⟩
      map_zero' := by
        apply Subtype.ext
        exact funext fun x => (e x.val).map_zero
      map_add' := fun a b => by
        apply Subtype.ext
        exact funext fun x => (e x.val).map_add (a.val x) (b.val x) }
  let g (V : (Proj 𝒜).Opens) : Γ(L, V) →+ Γ(M, V) :=
    { toFun := fun a => ⟨fun x => (e x.val).symm (a.val x), by
        intro x
        obtain ⟨W, hx, j, i, k, hk, r, s, h, hw⟩ := a.property x
        refine ⟨W, hx, j, i, r.val, s.val, (hshift r.val i k hk).mpr r.property,
          s.property, h, fun y => ?_⟩
        exact (congrArg (e y.val).symm (hw y)).trans
          (LocalizedModule.equivLocalization_symm_mk _ _ _)⟩
      map_zero' := by
        apply Subtype.ext
        exact funext fun x => (e x.val).symm.map_zero
      map_add' := fun a b => by
        apply Subtype.ext
        exact funext fun x => (e x.val).symm.map_add (a.val x) (b.val x) }
  let φ : M ⟶ L := Scheme.Modules.homMk f (by
    intro V r a
    apply Subtype.ext
    exact funext fun x => (e x.val).map_smul (r.val x).val (a.val x))
    (fun _ _ _ _ => rfl)
  let ψ : L ⟶ M := Scheme.Modules.homMk g (by
    intro V r a
    apply Subtype.ext
    exact funext fun x => (e x.val).symm.map_smul (r.val x).val (a.val x))
    (fun _ _ _ _ => rfl)
  refine ⟨Scheme.Modules.isoMk φ ψ ?_ ?_⟩
  · intro V a
    apply Subtype.ext
    exact funext fun x => (e x.val).symm_apply_apply (a.val x)
  · intro V a
    apply Subtype.ext
    exact funext fun x => (e x.val).apply_symm_apply (a.val x)

/-- A trace isomorphism with a bijectivity clause moves backwards along fully
faithful functors `U` and `V` intertwining the two direct images. -/
private theorem exists_trace_of_equivalence {C D C' D' : Type*} [Category* C]
    [Category* D] [Category* C'] [Category* D'] (U : C ⥤ C') (V : D ⥤ D') [U.Full]
    [U.Faithful] [V.Full] [V.Faithful] (F : C ⥤ D) (F' : C' ⥤ D') (μ : F ⋙ V ≅ U ⋙ F')
    {W : C} {W' : C'} (w : U.obj W ≅ W') {O : D} {O' : D'} (o : V.obj O ≅ O')
    (τ' : F'.obj W' ⟶ O') [IsIso τ'] (Q : C → Prop) (Q' : C' → Prop)
    (hQ : ∀ K, Q K → Q' (U.obj K))
    (h : ∀ K', Q' K' → Function.Bijective (fun a : K' ⟶ W' => F'.map a ≫ τ')) :
    ∃ τ : F.obj W ⟶ O, IsIso τ ∧
      ∀ K, Q K → Function.Bijective (fun a : K ⟶ W => F.map a ≫ τ) := by
  let τ : F.obj W ⟶ O := (Functor.FullyFaithful.ofFullyFaithful V).preimage
    (μ.hom.app W ≫ F'.map w.hom ≫ τ' ≫ o.inv)
  have hτ : V.map τ = μ.hom.app W ≫ F'.map w.hom ≫ τ' ≫ o.inv :=
    (Functor.FullyFaithful.ofFullyFaithful V).map_preimage _
  have : IsIso (V.map τ) := by
    rw [hτ]
    infer_instance
  refine ⟨τ, isIso_of_reflects_iso τ V, fun K hK => ?_⟩
  have h₁ : Function.Bijective (fun a : K ⟶ W => U.map a ≫ w.hom) :=
    (show Function.Bijective (fun b : U.obj K ⟶ U.obj W => b ≫ w.hom) from
      ⟨fun x y hxy => (cancel_mono _).1 hxy, fun y => ⟨y ≫ w.inv, by simp⟩⟩).comp
      ((Functor.FullyFaithful.ofFullyFaithful U).map_bijective _ _)
  have h₃ : Function.Bijective (fun x : F'.obj (U.obj K) ⟶ O' => μ.hom.app K ≫ x ≫ o.inv) :=
    ⟨fun x y hxy => (cancel_mono o.inv).1 ((cancel_epi _).1 hxy),
      fun y => ⟨inv (μ.hom.app K) ≫ y ≫ o.hom, by simp⟩⟩
  have hV : Function.Bijective (fun x : F.obj K ⟶ O => V.map x) :=
    (Functor.FullyFaithful.ofFullyFaithful V).map_bijective _ _
  refine (Function.Bijective.of_comp_iff' hV _).1 ?_
  have hcomp : (fun x : F.obj K ⟶ O => V.map x) ∘ (fun a : K ⟶ W => F.map a ≫ τ) =
      (fun x => μ.hom.app K ≫ x ≫ o.inv) ∘ (fun g => F'.map g ≫ τ') ∘
        (fun a => U.map a ≫ w.hom) := by
    funext a
    have hn : V.map (F.map a) ≫ μ.hom.app W = μ.hom.app K ≫ F'.map (U.map a) :=
      μ.hom.naturality a
    simp only [Function.comp_apply, Functor.map_comp, hτ, Category.assoc, reassoc_of% hn]
  rw [hcomp]
  exact h₃.comp ((h _ (hQ K hK)).comp h₁)

/-- The comparison of two models of a derived category respects objects
concentrated in one degree. -/
private theorem nonempty_modelEquiv_singleFunctor_obj_iso {C : Type*} [Category* C]
    [Abelian C] (h₁ h₂ : HasDerivedCategory C) (n : ℤ) (X : C) :
    Nonempty ((Stacks.StacksDraft.DerivedModel.modelEquiv h₁ h₂).functor.obj
      ((@DerivedCategory.singleFunctor C _ _ h₁ n).obj X) ≅
        (@DerivedCategory.singleFunctor C _ _ h₂ n).obj X) :=
  ⟨(Stacks.StacksDraft.DerivedModel.modelEquiv h₁ h₂).functor.mapIso
      ((@DerivedCategory.singleFunctorIsoCompQ C _ _ h₁ n).app X) ≪≫
    (Stacks.StacksDraft.DerivedModel.modelCompQIso h₁ h₂).app _ ≪≫
    ((@DerivedCategory.singleFunctorIsoCompQ C _ _ h₂ n).app X).symm⟩

section LocallySmall

attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- A trace isomorphism with the bijectivity clause moves along an isomorphism of
schemes over the base. -/
private theorem exists_trace_of_iso {P P' S : Scheme.{u}} [CompactSpace P']
    (φ : P' ≅ P) (p : P ⟶ S) {p' : P' ⟶ S} (hp : φ.inv ≫ p' = p)
    {T' : P'.Modules} {T : P.Modules}
    (e : (Scheme.Modules.pushforward φ.hom).obj T' ≅ T) (m : ℤ)
    (τ' : R[p'].obj ((DerivedCategory.singleFunctor P'.Modules m).obj T') ⟶ O₀[S])
    [IsIso τ']
    (h : ∀ K : DerivedCategory P'.Modules,
      (∀ j : ℤ, ((DerivedCategory.homologyFunctor P'.Modules j).obj K).IsQuasicoherent) →
      Function.Bijective (fun a : K ⟶ (DerivedCategory.singleFunctor P'.Modules m).obj T' =>
        R[p'].map a ≫ τ')) :
    ∃ τ : R[p].obj ((DerivedCategory.singleFunctor P.Modules m).obj T) ⟶ O₀[S],
      IsIso τ ∧
      ∀ K : DerivedCategory P.Modules,
        (∀ j : ℤ, ((DerivedCategory.homologyFunctor P.Modules j).obj K).IsQuasicoherent) →
        Function.Bijective (fun a : K ⟶ (DerivedCategory.singleFunctor P.Modules m).obj T =>
          R[p].map a ≫ τ) := by
  have : (Scheme.Modules.pushforward φ.inv).IsEquivalence :=
    Stacks.AlgebraicGeometry.DerivedPushforward.pushforward_isEquivalence φ.symm
  let u₁ : R[φ.inv] ⋙ R[φ.hom] ≅ 𝟭 (DerivedCategory P.Modules) :=
    Stacks.Duality.derivedPushforwardCompIso φ.inv φ.hom ≪≫
      eqToIso (congrArg (fun k : P ⟶ P => R[k]) φ.inv_hom_id) ≪≫
      Stacks.Duality.derivedPushforwardIdIso P
  let u₂ : R[φ.hom] ⋙ R[φ.inv] ≅ 𝟭 (DerivedCategory P'.Modules) :=
    Stacks.Duality.derivedPushforwardCompIso φ.hom φ.inv ≪≫
      eqToIso (congrArg (fun k : P' ⟶ P' => R[k]) φ.hom_inv_id) ≪≫
      Stacks.Duality.derivedPushforwardIdIso P'
  let E : DerivedCategory P.Modules ≌ DerivedCategory P'.Modules :=
    CategoryTheory.Equivalence.mk R[φ.inv] R[φ.hom] u₁.symm u₂
  have : R[φ.inv].IsEquivalence := E.isEquivalence_functor
  let α : R[φ.inv] ≅ (Scheme.Modules.pushforward φ.inv).mapDerivedCategory :=
    Stacks.Homology.rightDerivedIsoMapDerivedCategory
      (Scheme.Modules.pushforward φ.inv) R[φ.inv]
      ((Stacks.Duality.homotopyPushforward φ.inv).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso P.Modules (ComplexShape.up ℤ)))
  let w : R[φ.inv].obj ((DerivedCategory.singleFunctor P.Modules m).obj T) ≅
      (DerivedCategory.singleFunctor P'.Modules m).obj T' :=
    α.app _ ≪≫
      ((Scheme.Modules.pushforward φ.inv).mapDerivedCategorySingleFunctor m).app T ≪≫
      (DerivedCategory.singleFunctor P'.Modules m).mapIso
        ((Scheme.Modules.pushforward φ.inv).mapIso e.symm ≪≫
          Stacks.AlgebraicGeometry.DerivedPushforward.pushforwardInvPushforwardObjIso φ T')
  let μ : R[p] ⋙ 𝟭 (DerivedCategory S.Modules) ≅ R[φ.inv] ⋙ R[p'] :=
    Functor.rightUnitor _ ≪≫ eqToIso (congrArg (fun k : P ⟶ S => R[k]) hp.symm) ≪≫
      (Stacks.Duality.derivedPushforwardCompIso φ.inv p').symm
  refine exists_trace_of_equivalence R[φ.inv] (𝟭 _) R[p] R[p'] μ w (Iso.refl _) τ'
    (fun K => ∀ j : ℤ, ((DerivedCategory.homologyFunctor P.Modules j).obj K).IsQuasicoherent)
    (fun K => ∀ j : ℤ, ((DerivedCategory.homologyFunctor P'.Modules j).obj K).IsQuasicoherent)
    (fun K hK j => ?_) h
  exact Stacks.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs φ.inv ⟨K, hK⟩ j

/-- A graded ring isomorphism identifies the twisting sheaves of the two
projective spectra. -/
private theorem nonempty_pushforward_mapIso_twistingSheaf
    {A B σ τ : Type u} [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
    [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜]
    [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜) (hfg : Function.RightInverse g f)
    (hgf : Function.LeftInverse g f) {ι : Type} (a : ι → A) (ha : ∀ i, a i ∈ 𝒜 1)
    (hcover : ⨆ i, Proj.basicOpen 𝒜 (a i) = ⊤) (d : ℤ) :
    Nonempty ((Scheme.Modules.pushforward (Proj.mapIso f g hfg hgf).hom).obj
      (Proj.twistingSheaf ℬ d) ≅ Proj.twistingSheaf 𝒜 d) := by
  let φ := Proj.mapIso f g hfg hgf
  let F := Scheme.Modules.pushforward φ.hom
  have : F.IsEquivalence :=
    Stacks.AlgebraicGeometry.DerivedPushforward.pushforward_isEquivalence φ
  have hφ : φ.hom = Proj.map f (HomogeneousIdeal.irrelevant_le_map_of_surjective f hfg.surjective) :=
    Proj.mapIso_hom f g hfg hgf
  let ep : (Scheme.Modules.pullback φ.hom).obj (Proj.twistingSheaf 𝒜 d) ≅
      Proj.twistingSheaf ℬ d :=
    eqToIso (by rw [hφ]) ≪≫ Proj.pullbackTwistingSheafIso f
      (HomogeneousIdeal.irrelevant_le_map_of_surjective f hfg.surjective) a ha hcover d
  let u := (Scheme.Modules.pullbackPushforwardAdjunction φ.hom).leftAdjointUniq
    F.asEquivalence.symm.toAdjunction
  exact ⟨F.mapIso (ep.symm ≪≫ u.app _) ≪≫ F.asEquivalence.counitIso.app _⟩

/-- On the library model `ℙⁿ_R = Proj R[T₀, …, Tₙ]`, there is a trace
isomorphism satisfying the bijectivity clause for quasi-coherent complexes. -/
private theorem projectiveSpaceTrace_exists_poly (A : Type u) [CommRing A] (n : ℕ) :
    ∃ τ : R[Stacks.Duality.ProjectiveSpace.projStructureMorphism A n].obj
        ((DerivedCategory.singleFunctor
          (Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading A n)).Modules
          (-(n : ℤ))).obj
            (Stacks.Duality.ProjectiveSpace.twist A n (-(n : ℤ) - 1))) ⟶
        O₀[Spec (CommRingCat.of A)],
      IsIso τ ∧
      ∀ K : DerivedCategory
          (Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading A n)).Modules,
        (∀ j : ℤ, ((DerivedCategory.homologyFunctor
            (Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading A n)).Modules
            j).obj K).IsQuasicoherent) →
        Function.Bijective (fun a : K ⟶ (DerivedCategory.singleFunctor
            (Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading A n)).Modules
            (-(n : ℤ))).obj
              (Stacks.Duality.ProjectiveSpace.twist A n (-(n : ℤ) - 1)) =>
          R[Stacks.Duality.ProjectiveSpace.projStructureMorphism A n].map a ≫ τ) := by
  refine ⟨(ObjectProperty.ι _).map (Stacks.Duality.ProjectiveSpace.pushTopTwistIso A n).hom,
    ((ObjectProperty.ι _).mapIso
      (Stacks.Duality.ProjectiveSpace.pushTopTwistIso A n)).isIso_hom, fun K hK => ?_⟩
  let K' : Stacks.Duality.quasiCoherentDerivedCategory
      (Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading A n)) := ⟨K, hK⟩
  have hb : Function.Bijective
      (fun g : K' ⟶ Stacks.Duality.ProjectiveSpace.topTwist A n =>
        (Stacks.Duality.ProjectiveSpace.pushQ A n).map g ≫
          (Stacks.Duality.ProjectiveSpace.pushTopTwistIso A n).hom) := by
    have hc : (fun g : K' ⟶ Stacks.Duality.ProjectiveSpace.topTwist A n =>
        (Stacks.Duality.ProjectiveSpace.pushQ A n).map g ≫
          (Stacks.Duality.ProjectiveSpace.pushTopTwistIso A n).hom) =
        ((Stacks.Duality.ProjectiveSpace.pushTwistedAdj A n).homEquiv _ _).symm ∘
          (fun g => g ≫ Stacks.Duality.ProjectiveSpace.traceMap A n) := by
      funext g
      rw [Function.comp_apply, Equiv.eq_symm_apply]
      exact (Stacks.Duality.ProjectiveSpace.pushTwistedAdj A n).homEquiv_naturality_left g _
    rw [hc]
    refine (Equiv.bijective _).comp
      ⟨fun x y hxy => (cancel_mono (Stacks.Duality.ProjectiveSpace.traceMap A n)).1 hxy,
        fun y => ⟨y ≫ inv (Stacks.Duality.ProjectiveSpace.traceMap A n), ?_⟩⟩
    exact (Category.assoc _ _ _).trans
      ((congrArg (y ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · have h := @hb.1 (ObjectProperty.homMk x) (ObjectProperty.homMk y)
      (ObjectProperty.hom_ext _ hxy)
    exact congrArg (fun k => k.hom) h
  · obtain ⟨g, hg⟩ := hb.2 (ObjectProperty.homMk z)
    exact ⟨g.hom, congrArg (fun k => k.hom) hg⟩

/-- The trace isomorphism and bijectivity clause on `Proj (Sym_R M)`, in the
locally small model of the derived categories. -/
private theorem projectiveSpaceTrace_exists_small
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) :
    ∃ τ : R[projToSpec R M].obj
        ((DerivedCategory.singleFunctor (Proj (homogeneousSubmodule R M)).Modules
          (-(n : ℤ))).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))) ⟶
        O₀[Spec (CommRingCat.of R)],
      IsIso τ ∧
      ∀ K : DerivedCategory (Proj (homogeneousSubmodule R M)).Modules,
        (∀ j : ℤ, ((DerivedCategory.homologyFunctor
          (Proj (homogeneousSubmodule R M)).Modules j).obj K).IsQuasicoherent) →
        Function.Bijective (fun a : K ⟶
            (DerivedCategory.singleFunctor (Proj (homogeneousSubmodule R M)).Modules
              (-(n : ℤ))).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) =>
          R[projToSpec R M].map a ≫ τ) := by
  let b' : Module.Basis (Fin (n + 1)) R M := b.reindex Equiv.ulift
  let e := SymmetricAlgebra.equivMvPolynomial b'
  let f : homogeneousSubmodule R M →+*ᵍ
      Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading R n :=
    ⟨e.toRingEquiv.toRingHom, fun h =>
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b' _ _).2 h⟩
  let g : Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading R n →+*ᵍ
      homogeneousSubmodule R M :=
    ⟨e.symm.toRingEquiv.toRingHom, fun h =>
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b' _ _).1
        (by simpa [e, ← MvPolynomial.mem_homogeneousSubmodule] using h)⟩
  have hfg : Function.RightInverse g f := e.apply_symm_apply
  have hgf : Function.LeftInverse g f := e.symm_apply_apply
  let φ := Proj.mapIso f g hfg hgf
  have hφ : φ.hom ≫ projToSpec R M =
      Stacks.Duality.ProjectiveSpace.projStructureMorphism R n := by
    rw [show φ.hom = Proj.map f
        (HomogeneousIdeal.irrelevant_le_map_of_surjective f hfg.surjective) from
      Proj.mapIso_hom f g hfg hgf]
    rw [TauCeti.SymmetricAlgebra.projToSpec_def, Proj.map_toSpecZero_assoc, ← Spec.map_comp,
      Stacks.Duality.ProjectiveSpace.projStructureMorphism,
      Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff]
    refine congrArg (_ ≫ ·) (congrArg Spec.map
      (CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext ?_)))
    change e (algebraMap R (SymmetricAlgebra R M) r) =
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (algebraMap R (MvPolynomial (Fin (n + 1)) R) r) 0 : MvPolynomial (Fin (n + 1)) R)
    rw [e.commutes]
    exact (DirectSum.decompose_of_mem_same _ (MvPolynomial.isHomogeneous_C _ r)).symm
  have hd : (-(n + 1 : ℤ)) = -(n : ℤ) - 1 := by ring
  obtain ⟨es⟩ := stacksTwistIsoTauCeti
    (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading R n) (-(n : ℤ) - 1)
  obtain ⟨et⟩ := nonempty_pushforward_mapIso_twistingSheaf f g hfg hgf
    (fun j => SymmetricAlgebra.ι R M (b' j))
    (fun j => TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M _)
    (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M b' b'.span_eq) (-(n : ℤ) - 1)
  obtain ⟨τ', hτ', h⟩ := projectiveSpaceTrace_exists_poly R n
  refine exists_trace_of_iso φ (projToSpec R M)
    ((Iso.inv_comp_eq φ).2 hφ.symm) (T := Proj.twistingSheaf (homogeneousSubmodule R M)
      (-(n + 1 : ℤ))) ?_ (-(n : ℤ)) τ' h
  exact (Scheme.Modules.pushforward φ.hom).mapIso es ≪≫ et ≪≫
    eqToIso (congrArg (Proj.twistingSheaf (homogeneousSubmodule R M)) hd.symm)

end LocallySmall

attribute [local instance] HasDerivedCategory.standard

/-- Transporting along the basis identification: on
`Proj (Sym_R M)` for a based free module there is a trace isomorphism
satisfying the bijectivity clause. -/
theorem projectiveSpaceTrace_exists_transport
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) :
    let S := Spec (CommRingCat.of R)
    let A := homogeneousSubmodule R M
    let P := Proj A
    let p := projToSpec R M
    let T := Proj.twistingSheaf A (-(n + 1 : ℤ))
    let W := (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T
    ∃ τ : R[p].obj W ⟶ derivedStructureSheaf S,
      IsIso τ ∧
      ∀ K : DerivedCategory P.Modules,
        (∀ j : ℤ, ((DerivedCategory.homologyFunctor P.Modules j).obj K).IsQuasicoherent) →
        Function.Bijective (fun a : K ⟶ W => R[p].map a ≫ τ) := by
  intro S A P p T W
  obtain ⟨τ', hτ', h⟩ := projectiveSpaceTrace_exists_small n b
  obtain ⟨w⟩ := nonempty_modelEquiv_singleFunctor_obj_iso
    (HasDerivedCategory.standard P.Modules)
    (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory P) (-(n : ℤ)) T
  obtain ⟨o⟩ := nonempty_modelEquiv_singleFunctor_obj_iso
    (HasDerivedCategory.standard S.Modules)
    (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory S) 0
    (SheafOfModules.unit S.ringCatSheaf)
  refine exists_trace_of_equivalence _ _ R[p] _
    (Stacks.Duality.StandardModel.derivedPushforwardModelIso p) w o τ'
    (fun K => ∀ j : ℤ, ((DerivedCategory.homologyFunctor P.Modules j).obj K).IsQuasicoherent)
    _ (fun K hK j => ?_) h
  exact (SheafOfModules.isQuasicoherent P.ringCatSheaf).prop_of_iso
    ((Stacks.StacksDraft.DerivedModel.modelEquivCompHomologyFunctorIso
      (HasDerivedCategory.standard P.Modules)
      (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory P) j).app K).symm (hK j)

end HodgeAtoms
