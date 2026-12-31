module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.locally_constant_power
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.GroupScheme.Cokernel
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
import TauCeti.AlgebraicGeometry.GroupScheme.KilledByRank
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}}

/-- A point of a commutative finite locally free group scheme, defined over a test scheme on which
the rank is `n`, is killed by `n`. -/
theorem point_pow_finrank_eq_one (K : Grp (Over S)) [IsCommMonObj K.X] [IsFinite K.X.hom]
    [Flat K.X.hom] [LocallyOfFinitePresentation K.X.hom] (U : Over S) (n : ℕ)
    (hn : ∀ u : U.left, K.X.hom.finrank (U.hom u) = n) (x : U ⟶ K.X) : x ^ n = 1 := by
  let V : S.Opens := ⟨{s | K.X.hom.finrank s = n},
    (Scheme.Hom.isLocallyConstant_finrank K.X.hom).isOpen_fiber n⟩
  have hrange : Set.range U.hom ⊆ Set.range V.ι := by
    rintro _ ⟨u, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hn u
  let t := IsOpenImmersion.lift V.ι U.hom hrange
  have ht : t ≫ V.ι = U.hom := IsOpenImmersion.lift_fac _ _ _
  let F := Over.pullback V.ι
  have hK' : (𝟙 (F.obj K.X)) ^ n = 1 := by
    let : GrpObj (Over.mk (pullback.snd K.X.hom V.ι)) :=
      inferInstanceAs (GrpObj (F.mapGrp.obj K).X)
    have : IsCommMonObj (Over.mk (pullback.snd K.X.hom V.ι)) :=
      inferInstanceAs (IsCommMonObj (F.obj K.X))
    refine TauCeti.GroupScheme.pow_eq_one_of_finrank_of_mono
      (𝟙 (Over.mk (pullback.snd K.X.hom V.ι))) inferInstance inferInstance inferInstance
      (fun s => ?_)
    rw [Scheme.Hom.finrank_pullback_snd]
    exact s.2
  have hF : F.map ((𝟙 K.X) ^ n) = F.map (1 : K.X ⟶ K.X) := by
    have h1 : F.map ((𝟙 K.X) ^ n) = (F.map (𝟙 K.X)) ^ n := map_pow (F.homMonoidHom) _ n
    have h2 : F.map (1 : K.X ⟶ K.X) = 1 := map_one (F.homMonoidHom)
    rw [h1, h2, F.map_id]
    exact hK'
  have h1 : pullback.fst K.X.hom V.ι ≫ ((𝟙 K.X) ^ n : K.X ⟶ K.X).left =
      pullback.fst K.X.hom V.ι ≫ (1 : K.X ⟶ K.X).left := by
    have h := congrArg (fun q => q.left ≫ pullback.fst K.X.hom V.ι) hF
    simpa only [F, Over.pullback_map_left, pullback.lift_fst] using h
  let y : U.left ⟶ pullback K.X.hom V.ι := pullback.lift x.left t (by rw [ht, Over.w])
  have hy : y ≫ pullback.fst K.X.hom V.ι = x.left := pullback.lift_fst _ _ _
  have h3 : x ≫ (𝟙 K.X) ^ n = x ≫ (1 : K.X ⟶ K.X) := by
    refine Over.OverMorphism.ext ?_
    rw [Over.comp_left, Over.comp_left, ← hy, Category.assoc, Category.assoc, h1]
  rwa [MonObj.comp_pow, Category.comp_id, MonObj.comp_one] at h3

/-- Every isogeny of commutative group schemes locally of finite presentation divides a positive
locally constant power on both sides. -/
@[blueprint "isogeny_divides_locally_constant_power"]
theorem exists_comp_eq_locallyConstantPow {G H : Grp (Over S)} [IsCommMonObj G.X]
    [IsCommMonObj H.X] [LocallyOfFinitePresentation G.X.hom]
    [LocallyOfFinitePresentation H.X.hom] (r : G ⟶ H) (hr : TauCeti.GroupScheme.IsIsogeny r) :
    ∃ (k : LocallyConstant S ℕ) (σ : H ⟶ G), (∀ s, 0 < k s) ∧
      r ≫ σ = locallyConstantPow G k ∧ σ ≫ r = locallyConstantPow H k := by
  have := hr.isFinite
  have := hr.flat
  have := hr.surjective
  have : LocallyOfFinitePresentation r.hom.hom.left := by
    have : LocallyOfFinitePresentation (r.hom.hom.left ≫ H.X.hom) := by
      rw [Over.w]; infer_instance
    exact locallyOfFinitePresentation_of_comp r.hom.hom.left H.X.hom
  have : Surjective (kernel r).X.hom := by
    refine ⟨fun s => ⟨(η : 𝟙_ (Over S) ⟶ (kernel r).X).left s, ?_⟩⟩
    rw [← Scheme.Hom.comp_apply, Over.w (η : 𝟙_ (Over S) ⟶ (kernel r).X)]
    rfl
  let k : LocallyConstant S ℕ :=
    ⟨(kernel r).X.hom.finrank, Scheme.Hom.isLocallyConstant_finrank _⟩
  have hk : ∀ s, 0 < k s := fun s =>
    (Scheme.Hom.one_le_finrank_iff_surjective (kernel r).X.hom).2 inferInstance s
  have hK : locallyConstantPow (kernel r) k = 0 := by
    refine Grp.hom_ext _ _ (over_hom_ext_of_locallyConstant k _ _ fun U n hn x => ?_)
    rw [comp_locallyConstantPow (kernel r) k U n hn,
      point_pow_finrank_eq_one (kernel r) U n hn x]
    exact (MonObj.comp_one x).symm
  have h0 : kernel.ι r ≫ locallyConstantPow G k = 0 := by
    rw [locallyConstantPow_naturality (kernel.ι r), hK, zero_comp]
  obtain ⟨σ, hσ⟩ := CokernelCofork.IsColimit.desc'
    (TauCeti.GroupScheme.isColimitKernelCofork r) (locallyConstantPow G k) h0
  have : Epi r := by
    have := Flat.epi_of_flat_of_surjective r.hom.hom.left
    have : Epi r.hom.hom := Over.epi_of_epi_left _
    exact ⟨fun a b h => Grp.hom_ext _ _
      ((cancel_epi r.hom.hom).1 (congrArg (fun q => q.hom.hom) h))⟩
  refine ⟨k, σ, hk, hσ, ?_⟩
  rw [← cancel_epi r]
  rw [locallyConstantPow_naturality r, ← Category.assoc]
  exact congrArg (· ≫ r) hσ

end HodgeAtoms
