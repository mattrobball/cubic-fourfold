module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.FieldTheory.IsAlgClosed.Basic

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A geometric point of a well-nigh affine stack lifts through the well-nigh affine atlas
`v : h_V ⟶ W` to a geometric point of `V`. Applying the well-nigh affine hypothesis to
`T = Spec K` and the morphism determined by the point gives a scheme `Z`, finite, flat,
locally of finite presentation and surjective over `Spec K`, representing the 2-fibre product
`h_V ×_W h_{Spec K}`; a `K`-point of `Z` (which exists since `Z ⟶ Spec K` is surjective and
`K` is algebraically closed) maps to `V` and to the given point of `W`. -/
@[blueprint "well_nigh_affine_coarse_geometric_injective_atlas_lift"]
theorem wellNighAffine_coarse_geometric_injective_atlas_lift (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v)
    (K : Type u) [Field K] [IsAlgClosed K]
    (x : W.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩) :
    ∃ a : (schemeStack V).toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩,
      Nonempty (((v.app ⟨op (Spec (.of K))⟩).toFunctor.obj a) ≅ x) := by
  let t : (schemeStack (Spec (.of K))).toSchPseudofunctor.StrongTrans
      W.toSchPseudofunctor :=
    pointTrans W.toSchPseudofunctor (Spec (.of K)) x
  obtain ⟨R, Z, e, p, hpeq, hfin, _hflat, _hlfp, hsurj⟩ :=
    ((isRepresentableWith_iff v).mp hv).2.2 (Spec (.of K)) t
  haveI : IsFinite p := hfin
  haveI : Surjective p := hsurj
  obtain ⟨σ, hσ⟩ : ∃ σ : Spec (.of K) ⟶ Z, σ ≫ p = 𝟙 (Spec (.of K)) := by
    have _ : IsAffine Z := isAffine_of_isAffineHom p
    have hNonemptyZ : Nonempty Z := by
      have hK : Nonempty (Spec (.of K)) := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
      obtain ⟨x⟩ := hK
      obtain ⟨z, _⟩ := p.surjective x
      exact ⟨z⟩
    have _ : Nontrivial Γ(Z, ⊤) := by
      obtain ⟨z⟩ := hNonemptyZ
      let q : PrimeSpectrum Γ(Z, ⊤) := Z.isoSpec.hom.base z
      exact nontrivial_of_ne 0 1 fun h =>
        q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal (h ▸ q.asIdeal.zero_mem) isUnit_one)
    obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal Γ(Z, ⊤)
    have _ : 𝔪.IsMaximal := h𝔪
    let L := Γ(Z, ⊤) ⧸ 𝔪
    let fRing : K →+* Γ(Z, ⊤) := (p.appTop).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
    let _ : Algebra K Γ(Z, ⊤) := fRing.toAlgebra
    have hfinRing : RingHom.Finite fRing := by
      have h1 : RingHom.Finite (p.appTop).hom := p.finite_appTop
      have h2 : RingHom.Finite (Scheme.ΓSpecIso (.of K)).inv.hom :=
        RingHom.Finite.of_surjective _
          (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.symm.surjective
      exact h1.comp h2
    let instAlgKL : Algebra K L := ((Ideal.Quotient.mk 𝔪).comp fRing).toAlgebra
    have hfinL : RingHom.Finite ((Ideal.Quotient.mk 𝔪).comp fRing) :=
      (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hfinRing
    have instFinL : Module.Finite K L := hfinL
    have instIntL : Algebra.IsIntegral K L := @Algebra.IsIntegral.of_finite K L _ _ _ instFinL
    have hbij : Function.Bijective (algebraMap K L) :=
      @IsAlgClosed.algebraMap_bijective_of_isIntegral K L _ _ _ _ _ instIntL
    let eKL : K ≃+* L := RingEquiv.ofBijective (algebraMap K L) hbij
    let gRing : Γ(Z, ⊤) →+* K := eKL.symm.toRingHom.comp (Ideal.Quotient.mk 𝔪)
    have hgcomp : (Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop ≫ CommRingCat.ofHom gRing = 𝟙 _ := by
      ext x
      change eKL.symm (algebraMap K L x) = x
      exact eKL.symm_apply_apply x
    let σ : Spec (.of K) ⟶ Z := Spec.map (CommRingCat.ofHom gRing) ≫ Z.isoSpec.inv
    refine ⟨σ, ?_⟩
    have hp : Z.isoSpec.inv ≫ p = Spec.map p.appTop ≫ (Spec (.of K)).isoSpec.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact (Scheme.isoSpec_hom_naturality p).symm
    have hspec : (Spec (.of K)).isoSpec.inv = Spec.map (Scheme.ΓSpecIso (.of K)).inv := by
      rw [← cancel_epi (Spec (.of K)).isoSpec.hom, Iso.hom_inv_id]
      have h1 : (Spec (.of K)).isoSpec.hom = Spec.map (Scheme.ΓSpecIso (.of K)).hom :=
        Scheme.isoSpec_Spec_hom (.of K)
      rw [h1, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
    calc σ ≫ p
        = Spec.map (CommRingCat.ofHom gRing) ≫ (Z.isoSpec.inv ≫ p) := Category.assoc _ _ _
      _ = Spec.map (CommRingCat.ofHom gRing) ≫ Spec.map p.appTop ≫
            Spec.map (Scheme.ΓSpecIso (.of K)).inv := by rw [hp, hspec]
      _ = Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop ≫ CommRingCat.ofHom gRing) := by
          rw [← Spec.map_comp, ← Spec.map_comp, Category.assoc]
      _ = 𝟙 (Spec (.of K)) := by rw [hgcomp, Spec.map_id]
  let y : R.space.obj (op (Spec (.of K))) :=
    e.hom.app (op (Spec (.of K))) σ
  have hybase : R.toBase.app (op (Spec (.of K))) y = 𝟙 (Spec (.of K)) := by
    have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app hpeq (op (Spec (.of K)))) σ
    simpa [y, hσ] using hcomp
  have hsnd : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (.of K)))
      (op (Spec (.of K))) (R.objOf y).snd = 𝟙 (Spec (.of K)) := by
    rw [← SpaceRep.toBase_app]
    exact hybase
  refine ⟨(R.objOf y).fst, ⟨(R.objOf y).iso.trans ?_⟩⟩
  have hpull : ((t.app ⟨op (Spec (.of K))⟩).toFunctor.obj (R.objOf y).snd) =
      (W.toSchPseudofunctor.map (𝟙 (Spec (.of K))).op.toLoc).toFunctor.obj x := by
    have h1 := Pseudofunctor.yonedaPullbackApp_toFunctor_obj.{u + 1}
      W.toSchPseudofunctor (Spec (.of K)) x ⟨op (Spec (.of K))⟩ (R.objOf y).snd
    rw [hsnd] at h1
    exact h1
  have hid : (𝟙 (Spec (.of K))).op.toLoc =
      𝟙 (⟨op (Spec (.of K))⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) := by
    rw [op_id]
    exact Quiver.Hom.id_toLoc _
  exact eqToIso (hpull.trans
    (congrArg (fun φ => (W.toSchPseudofunctor.map φ).toFunctor.obj x) hid)) ≪≫
    (Cat.Hom.toNatIso (W.toSchPseudofunctor.mapId ⟨op (Spec (.of K))⟩)).app x

end HodgeAtoms.Stack
