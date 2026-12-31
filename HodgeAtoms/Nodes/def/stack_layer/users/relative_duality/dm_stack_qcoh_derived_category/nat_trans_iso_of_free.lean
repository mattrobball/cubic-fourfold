module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Free
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

universe v

/-- A natural transformation between two functors from `R`-modules to an abelian category, both
preserving finite colimits, is an isomorphism as soon as its component at every free module
`I →₀ R` is an isomorphism. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.nat_trans_iso_of_free"]
theorem natTrans_isIso_of_isIso_app_free {R : Type v} [Ring R] {D : Type*} [Category* D]
    [Abelian D] {F G : ModuleCat.{v} R ⥤ D} [PreservesFiniteColimits F]
    [PreservesFiniteColimits G] (η : F ⟶ G)
    (h : ∀ I : Type v, IsIso (η.app (ModuleCat.of R (I →₀ R)))) : IsIso η := by
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBinaryCoproducts G
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  have : G.Additive := Functor.additive_of_preservesBinaryBiproducts G
  suffices hM : ∀ M, IsIso (η.app M) from @NatIso.isIso_of_isIso_app _ _ _ _ _ _ η hM
  intro M
  let F0 := ModuleCat.of R (M →₀ R)
  let π : F0 ⟶ M := ModuleCat.ofHom (Finsupp.linearCombination R id)
  let F1 := ModuleCat.of R (LinearMap.ker π.hom →₀ R)
  let d : F1 ⟶ F0 := ModuleCat.ofHom
    ((LinearMap.ker π.hom).subtype ∘ₗ Finsupp.linearCombination R id)
  have hdπ : d ≫ π = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact LinearMap.mem_ker.1
      (Finsupp.linearCombination R (id : LinearMap.ker π.hom → LinearMap.ker π.hom) x).2
  let S : ShortComplex (ModuleCat.{v} R) := ShortComplex.mk d π hdπ
  have hS : S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    refine ⟨Finsupp.single ⟨x, hx⟩ 1, ?_⟩
    change ((Finsupp.linearCombination R id (Finsupp.single ⟨x, hx⟩ 1) :
      LinearMap.ker π.hom) : M →₀ R) = x
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  have hπe : Epi π := (ModuleCat.epi_iff_surjective π).2 fun m =>
    ⟨Finsupp.single m 1, by
      change Finsupp.linearCombination R id (Finsupp.single m 1) = m
      rw [Finsupp.linearCombination_single, one_smul]
      rfl⟩
  have keyF : ∀ (S : ShortComplex (ModuleCat.{v} R)), S.Exact ∧ Epi S.g →
      (S.map F).Exact ∧ Epi (F.map S.g) :=
    (F.preservesFiniteColimits_tfae.out 4 2).1 ‹PreservesFiniteColimits F›
  have keyG : ∀ (S : ShortComplex (ModuleCat.{v} R)), S.Exact ∧ Epi S.g →
      (S.map G).Exact ∧ Epi (G.map S.g) :=
    (G.preservesFiniteColimits_tfae.out 4 2).1 ‹PreservesFiniteColimits G›
  have hF := keyF S ⟨hS, hπe⟩
  have hG := keyG S ⟨hS, hπe⟩
  have : Epi (F.map π) := hF.2
  have : Epi (G.map π) := hG.2
  have : Epi (S.map G).g := hG.2
  have hGc := hG.1.gIsCokernel
  have : IsIso (η.app F0) := h _
  have : IsIso (η.app F1) := h _
  have hd : G.map d ≫ inv (η.app F0) = inv (η.app F1) ≫ F.map d := by
    rw [IsIso.comp_inv_eq, Category.assoc, η.naturality, IsIso.inv_hom_id_assoc]
  obtain ⟨ψ, hψ⟩ := CokernelCofork.IsColimit.desc' hGc (inv (η.app F0) ≫ F.map π) (by
    change G.map d ≫ _ = 0
    rw [← Category.assoc, hd, Category.assoc, ← F.map_comp, hdπ, F.map_zero, comp_zero])
  have hψ' : G.map π ≫ ψ = inv (η.app F0) ≫ F.map π := hψ
  refine ⟨⟨ψ, ?_, ?_⟩⟩
  · rw [← cancel_epi (F.map π), ← Category.assoc, η.naturality, Category.assoc, hψ',
      IsIso.hom_inv_id_assoc, Category.comp_id]
  · rw [← cancel_epi (G.map π), ← Category.assoc, hψ', Category.assoc, η.naturality,
      IsIso.inv_hom_id_assoc, Category.comp_id]

end HodgeAtoms.Stack
