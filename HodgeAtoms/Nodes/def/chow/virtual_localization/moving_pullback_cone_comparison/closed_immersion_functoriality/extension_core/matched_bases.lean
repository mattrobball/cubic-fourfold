module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.dual_frame
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.sum_basis
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Choose the same bases on the two ends of a locally split bundle sequence
and its associated direct sum. The projection equations hold on every restriction. -/
theorem coneSpecialization_matchedBases
    {W M : StackInGroupoids.{0}} (w : StackInGroupoids.Hom W M)
    (B : StackFiniteLocallyFreeModule M) (U A : StackFiniteLocallyFreeModule W)
    (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ (stackFiniteLocallyFree_pullback w B).carrier)
    (h : j ≫ p = 0) (hk : Nonempty (Limits.IsLimit (Limits.KernelFork.ofι j h)))
    (hp : ∀ y : W.toSchPseudofunctor.CoGrothendieck, IsAffine y.base →
      Function.Surjective (p.val.app (op y)))
    {x : M.toSchPseudofunctor.CoGrothendieck} {y : W.toSchPseudofunctor.CoGrothendieck}
    (φ : (map w).obj y ⟶ x) [IsAffine x.base] [IsAffine y.base]
    {σ δ : Type} [Fintype σ] [Fintype δ] (b₀ : Module.Basis σ Γ(x.base, ⊤) (B.carrier.val.obj (op x)))
    (c : Module.Basis δ Γ(y.base, ⊤) (U.carrier.val.obj (op y))) :
    let Q := stackFiniteLocallyFree_pullback w B
    let L := stackFiniteLocallyFree_biprod Q U
    let q := p.val ≫ eqToHom (stackFiniteLocallyFree_pullback_carrier_val w B)
    ∃ (b : Module.Basis σ Γ(y.base, ⊤) (Q.carrier.val.obj (op y)))
      (a : Module.Basis (σ ⊕ δ) Γ(y.base, ⊤) (A.carrier.val.obj (op y)))
      (s : Module.Basis (σ ⊕ δ) Γ(y.base, ⊤) (L.carrier.val.obj (op y))),
      (∀ i, (eqToHom (stackFiniteLocallyFree_pullback_carrier_val w B)).app (op y) (b i) =
        B.carrier.val.map φ.op (b₀ i)) ∧
      (∀ i, q.app (op y) (a (.inl i)) = B.carrier.val.map φ.op (b₀ i)) ∧
      (∀ i, a (.inr i) = j.val.app (op y) (c i)) ∧
      (∀ i, (stackFiniteLocallyFree_biprod_fst Q U).val.app (op y) (s (.inl i)) = b i ∧
        (stackFiniteLocallyFree_biprod_snd Q U).val.app (op y) (s (.inl i)) = 0) ∧
      (∀ i, (stackFiniteLocallyFree_biprod_fst Q U).val.app (op y) (s (.inr i)) = 0 ∧
        (stackFiniteLocallyFree_biprod_snd Q U).val.app (op y) (s (.inr i)) = c i) ∧
      ∀ {z : W.toSchPseudofunctor.CoGrothendieck} (t : z ⟶ y),
        (∀ i, p.val.app (op z) (A.carrier.val.map t.op (a (.inl i))) =
          Q.carrier.val.map t.op (b i)) ∧
        (∀ i, A.carrier.val.map t.op (a (.inr i)) = j.val.app (op z) (U.carrier.val.map t.op (c i))) := by
  intro Q L q
  obtain ⟨a,ha,hc,hn⟩ := coneSpecialization_dualFrame w B U A j p h hk hp φ b₀ c
  have : IsAffine ((map w).obj y).base := inferInstanceAs (IsAffine y.base)
  obtain ⟨b',hb'⟩ := stackFiniteLocallyFree_affineBasis B φ b₀
  let e := (eqToHom (stackFiniteLocallyFree_pullback_carrier_val w B)).app (op y)
  have : IsIso e := by
    dsimp [e]
    exact inferInstanceAs (IsIso (𝟙 ((stackFiniteLocallyFree_pullback w B).carrier.val.obj (op y))))
  let g := LinearEquiv.ofBijective e.hom
    ⟨(ModuleCat.mono_iff_injective e).mp inferInstance,(ModuleCat.epi_iff_surjective e).mp inferInstance⟩
  let b := b'.map g.symm
  have hb (i) : e (b i) = B.carrier.val.map φ.op (b₀ i) :=
    (g.apply_symm_apply (b' i)).trans (hb' i)
  obtain ⟨s,hl,hr,-⟩ := coneSpecialization_sumBasis Q U y b c
  refine ⟨b,a,s,hb,ha,hc,hl,hr,fun t => ⟨?_,(hn t).2⟩⟩
  intro i
  have he : p.val.app (op y) (a (.inl i)) = b i := g.injective ((ha i).trans (hb i).symm)
  rw [PresheafOfModules.naturality_apply, he]
end HodgeAtoms.Stack
