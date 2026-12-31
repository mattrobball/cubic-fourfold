module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.grouped_norm
public import Mathlib.RingTheory.Artinian.Module
import TauCeti.Algebra.Algebra.Pi

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- A reduced Artinian algebra is the product of the proposed branch fields
if these represent its points with values in arbitrary fields. -/
theorem regularSpecialization_branchProduct {K A : Type} [Field K] [CommRing A]
    [Algebra K A] [IsArtinianRing A] [IsReduced A] {J : Type} [Finite J]
    (N : J → Type) [∀ j, Field (N j)] [∀ j, Algebra K (N j)]
    (p : ∀ j, A →ₐ[K] N j)
    (h : ∀ (F : Type) [Field F] [Algebra K F],
      Function.Bijective (fun z : Σ j, N j →ₐ[K] F => z.2.comp (p z.1))) :
    Function.Bijective (AlgHom.pi p) := by
  classical
  let Q := fun m : MaximalSpectrum A => A ⧸ m.asIdeal
  let fields : ∀ m, Field (Q m) := fun m => Ideal.Quotient.field m.asIdeal
  let q : ∀ m, A →ₐ[K] Q m := fun m => Ideal.Quotient.mkₐ K m.asIdeal
  choose z hz using fun m => (h (Q m)).2 (q m)
  let e := (IsArtinianRing.equivPi A).restrictScalars K
  let r : (∀ j, N j) →ₐ[K] A := e.symm.toAlgHom.comp
    (AlgHom.pi fun m => (z m).2.comp (Pi.evalAlgHom K N (z m).1))
  let f := AlgHom.pi p
  have left : Function.LeftInverse r f := by
    intro a
    apply e.injective
    change e (e.symm _) = _
    rw [AlgEquiv.apply_symm_apply]
    funext m
    exact DFunLike.congr_fun (hz m) a
  refine ⟨left.injective, fun x => ⟨r x, ?_⟩⟩
  funext j
  obtain ⟨l, g, hg⟩ := AlgHom.exists_eq_comp_piEvalAlgHom ((p j).comp r)
  have hj : (⟨l, g⟩ : Σ i, N i →ₐ[K] N j) = ⟨j, AlgHom.id K (N j)⟩ := by
    apply (h (N j)).1
    apply AlgHom.ext
    intro a
    change g (p l a) = p j a
    have he := DFunLike.congr_fun hg (f a)
    change p j (r (f a)) = g (p l a) at he
    rw [left a] at he
    exact he.symm
  exact (DFunLike.congr_fun hg x).trans (congrArg (fun z : Σ i, N i →ₐ[K] N j => z.2 (x z.1)) hj)

/-- The grouped norm is compatible with an extension whenever the reduced
base change has the indicated branch fields on field-valued points. -/
theorem regularSpecialization_branchNorm {K M : Type} [Field K] [Field M] [Algebra K M]
    {I J : Type} [Fintype I] [Fintype J]
    (L : I → Type) [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)]
    (N : J → Type) [∀ j, Field (N j)] [∀ j, Algebra M (N j)] [∀ j, FiniteDimensional M (N j)]
    [IsReduced (M ⊗[K] (∀ i, L i))]
    (p : ∀ j, M ⊗[K] (∀ i, L i) →ₐ[M] N j)
    (h : ∀ (F : Type) [Field F] [Algebra M F],
      Function.Bijective (fun z : Σ j, N j →ₐ[M] F => z.2.comp (p z.1)))
    (t : ∀ i, (L i)ˣ) (s : ∀ j, (N j)ˣ)
    (he : ∀ j, p j ((1 : M) ⊗ₜ[K] (fun i => (t i).val)) = (s j).val) :
    Units.map (algebraMap K M).toMonoidHom
        (∏ i, Units.map (Algebra.norm K : L i →* K) (t i)) =
      ∏ j, Units.map (Algebra.norm M : N j →* M) (s j) := by
  let art : IsArtinianRing (M ⊗[K] (∀ i, L i)) := IsArtinianRing.of_finite M _
  exact regularSpecialization_groupedNorm L N
    (AlgEquiv.ofBijective _ (regularSpecialization_branchProduct N p h)) t s he

end HodgeAtoms
