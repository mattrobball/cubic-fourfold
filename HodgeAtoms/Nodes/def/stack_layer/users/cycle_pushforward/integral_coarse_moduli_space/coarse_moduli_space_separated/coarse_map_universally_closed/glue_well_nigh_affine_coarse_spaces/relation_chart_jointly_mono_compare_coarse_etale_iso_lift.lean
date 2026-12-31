module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Ideal.Maximal
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Every object of `W` over `Spec K`, with `K` algebraically closed, lifts to the affine
chart `V`: the finite flat cover of `Spec K` supplied by the base change hypothesis on `v`
has a `K`-point, and restricting the lift over that cover along the point gives a chart
object over `Spec K` whose image in `W` is isomorphic to the given object. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_compare_coarse_etale_iso_lift"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_compare_coarseEtaleIso_lift
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u})
    (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) :
    ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (z : W.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      ∃ a : (schemeStack V).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩,
        Nonempty (((v.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj a) ≅ z) := by
  intro K _ _ z
  let t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) W :=
    (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K)) W).inverse.obj z
  obtain ⟨R, Z, e, p, he, hfin, -, -, hsurj⟩ := hv _ t
  haveI : IsFinite p := hfin
  haveI : Surjective p := hsurj
  obtain ⟨σ, hσ⟩ : ∃ σ : Spec (CommRingCat.of K) ⟶ Z,
      σ ≫ p = 𝟙 (Spec (CommRingCat.of K)) := by
    have _ : IsAffine Z := isAffine_of_isAffineHom p
    have hNonemptyZ : Nonempty Z := by
      have hK : Nonempty (Spec (CommRingCat.of K)) := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
      obtain ⟨x⟩ := hK
      obtain ⟨z', _⟩ := p.surjective x
      exact ⟨z'⟩
    have _ : Nontrivial Γ(Z, ⊤) := by
      obtain ⟨z'⟩ := hNonemptyZ
      let pp : PrimeSpectrum Γ(Z, ⊤) := Z.isoSpec.hom.base z'
      exact nontrivial_of_ne 0 1 fun h =>
        pp.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem pp.asIdeal
          (h ▸ pp.asIdeal.zero_mem) isUnit_one)
    obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal Γ(Z, ⊤)
    have _ : 𝔪.IsMaximal := h𝔪
    let L := Γ(Z, ⊤) ⧸ 𝔪
    let fRing : K →+* Γ(Z, ⊤) := (p.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
    let _ : Algebra K Γ(Z, ⊤) := fRing.toAlgebra
    have hfin : RingHom.Finite fRing := by
      have h1 : RingHom.Finite (p.appTop).hom := p.finite_appTop
      have h2 : RingHom.Finite (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom :=
        RingHom.Finite.of_surjective _
          (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm.surjective
      exact h1.comp h2
    let instAlgKL : Algebra K L := ((Ideal.Quotient.mk 𝔪).comp fRing).toAlgebra
    have hfinL : RingHom.Finite ((Ideal.Quotient.mk 𝔪).comp fRing) :=
      (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hfin
    let instFinL : Module.Finite K L := hfinL
    let instIntL : Algebra.IsIntegral K L := @Algebra.IsIntegral.of_finite K L _ _ _ instFinL
    have hbij : Function.Bijective (algebraMap K L) :=
      @IsAlgClosed.algebraMap_bijective_of_isIntegral K L _ _ _ _ _ instIntL
    let eKL : K ≃+* L := RingEquiv.ofBijective (algebraMap K L) hbij
    let gRing : Γ(Z, ⊤) →+* K := eKL.symm.toRingHom.comp (Ideal.Quotient.mk 𝔪)
    have hgcomp : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop ≫
        CommRingCat.ofHom gRing = 𝟙 _ := by
      ext x
      change eKL.symm (algebraMap K L x) = x
      exact eKL.symm_apply_apply x
    let σ : Spec (CommRingCat.of K) ⟶ Z :=
      Spec.map (CommRingCat.ofHom gRing) ≫ Z.isoSpec.inv
    refine ⟨σ, ?_⟩
    have hp : Z.isoSpec.inv ≫ p =
        Spec.map p.appTop ≫ (Spec (CommRingCat.of K)).isoSpec.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact (Scheme.isoSpec_hom_naturality p).symm
    have hspec : (Spec (CommRingCat.of K)).isoSpec.inv =
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv := by
      rw [← cancel_epi (Spec (CommRingCat.of K)).isoSpec.hom, Iso.hom_inv_id]
      have h1 : (Spec (CommRingCat.of K)).isoSpec.hom =
          Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom :=
        Scheme.isoSpec_Spec_hom (CommRingCat.of K)
      rw [h1, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
    calc σ ≫ p
        = Spec.map (CommRingCat.ofHom gRing) ≫ (Z.isoSpec.inv ≫ p) := Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom gRing) ≫ Spec.map p.appTop ≫
            Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv := by rw [hp, hspec]
      _ = Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop ≫
            CommRingCat.ofHom gRing) := by
          rw [← Spec.map_comp, ← Spec.map_comp, Category.assoc]
      _ = 𝟙 (Spec (CommRingCat.of K)) := by rw [hgcomp, Spec.map_id]
  let x : R.space.obj (op (Spec (CommRingCat.of K))) := e.hom.app _ σ
  let y := R.objOf x
  have hbase : R.toBase.app (op (Spec (CommRingCat.of K))) x =
      𝟙 (Spec (CommRingCat.of K)) := by
    have h2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app he (op (Spec (CommRingCat.of K)))) σ
    simp at h2
    rw [hσ] at h2
    exact h2
  have hsnd : (Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (Spec (CommRingCat.of K)))
        (op (Spec (CommRingCat.of K)))) y.snd =
      𝟙 (Spec (CommRingCat.of K)) := by
    rw [← R.toBase_app]
    exact hbase
  have hsnd' : y.snd = (Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (Spec (CommRingCat.of K)))
        (op (Spec (CommRingCat.of K)))).symm
      (𝟙 (Spec (CommRingCat.of K))) := by
    rw [← hsnd]
    exact (Equiv.symm_apply_apply _ _).symm
  refine ⟨y.fst, ⟨?_⟩⟩
  have hziso : ((t.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj y.snd) ≅ z := by
    rw [hsnd']
    exact (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K)) W).counitIso.app z
  exact y.iso.trans hziso

end HodgeAtoms.Stack
