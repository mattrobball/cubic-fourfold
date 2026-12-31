module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.pushforward_functor
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.two_term_quasi_iso_slice_fp_steps
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.IsSheafFor

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

@[blueprint "def.stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_slice_ess_surjective"]
theorem twoTermQuasiIsomorphism_invariance_slice_pushforward_essSurj
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d : A ⟶ B} {d' : A' ⟶ B'}
    [HasKernel d] [HasKernel d'] [HasCokernel d] [HasCokernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (_hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm))
    (_hcoker : IsIso (Limits.cokernel.map d d' φ₀ φ₁ comm.symm)) :
    ∀ U : C,
      let restrict := J.overPullback AddCommGrpCat U
      let F := QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁)
        (restrict.map_commSq (CommSq.mk comm)).w
      F.EssSurj := by
  intro U restrict F
  classical
  refine Functor.EssSurj.mk ?_
  intro y
  have hcov := twoTermEssSurjFpSheaf_coversTop_slice φ₀ φ₁ comm _hker _hcoker U y
  have hbij := twoTermEssSurjFpSheaf_bijective_slice φ₀ φ₁ comm _hker _hcoker U y
  have hmap := twoTermEssSurjFpTorsor_map_smul_slice φ₀ φ₁ comm U y
  -- the preimage object: the fiber product torsor with the second projection as the map to B
  let hx : QuotientObject (J.over U) (A.over U) (B.over U) (restrict.map d) :=
    { torsor := twoTermEssSurjFpTorsor (restrict.map φ₀) (restrict.map φ₁)
        (restrict.map_commSq (CommSq.mk comm)).w y hcov hbij hmap
      toB := fun W q => q.1.2
      toB_natural := by
        intro W V f q
        rfl
      equivariant := by
        intro W a q
        change (twoTermEssSurjFpSmulAdd (restrict.map φ₀) (restrict.map φ₁)
          (restrict.map_commSq (CommSq.mk comm)).w y
          ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).symm
            (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a))).toAdd q).1.2 =
          (restrict.map d).hom.app (op W) a + q.1.2
        rw [(abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).symm_apply_apply, toAdd_ofAdd]
        rfl
    }
  refine ⟨hx, ?_⟩
  obtain ⟨e, _⟩ :=
    twoTermEssSurjFpIso_slice φ₀ φ₁ comm _hker _hcoker U y hx rfl (fun _ _ => rfl)
  exact ⟨e⟩

end HodgeAtoms.Stack
