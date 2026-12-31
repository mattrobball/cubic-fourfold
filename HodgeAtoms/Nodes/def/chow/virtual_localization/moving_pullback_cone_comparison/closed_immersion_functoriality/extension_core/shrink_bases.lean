module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.dual_frame
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.sum_basis
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

-- Needed for Module instances on carrier sections over Γ of the test point.
set_option backward.isDefEq.respectTransparency false in
/-- Compatible bases of a bundle sequence and its split model restrict
to any commutative square of affine test points. -/
theorem coneSpecialization_shrinkBases
    {W M : StackInGroupoids.{0}} (w : StackInGroupoids.Hom W M)
    (B : StackFiniteLocallyFreeModule M) (U A : StackFiniteLocallyFreeModule W)
    (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ (stackFiniteLocallyFree_pullback w B).carrier)
    {x : M.toSchPseudofunctor.CoGrothendieck} {y : W.toSchPseudofunctor.CoGrothendieck}
    (φ : (map w).obj y ⟶ x) [IsAffine x.base] [IsAffine y.base]
    {σ δ : Type} [Fintype σ] [Fintype δ] (b₀ : Module.Basis σ Γ(x.base, ⊤) (B.carrier.val.obj (op x)))
    (c : Module.Basis δ Γ(y.base, ⊤) (U.carrier.val.obj (op y))) :
    let Q := stackFiniteLocallyFree_pullback w B
    let L := stackFiniteLocallyFree_biprod Q U
    ∀ (b : Module.Basis σ Γ(y.base, ⊤) (Q.carrier.val.obj (op y)))
      (a : Module.Basis (σ ⊕ δ) Γ(y.base, ⊤) (A.carrier.val.obj (op y)))
      (_ : ∀ i, (eqToHom (stackFiniteLocallyFree_pullback_carrier_val w B)).app (op y) (b i) =
        B.carrier.val.map φ.op (b₀ i))
      (_ : ∀ {z : W.toSchPseudofunctor.CoGrothendieck} (t : z ⟶ y),
        (∀ i, p.val.app (op z) (A.carrier.val.map t.op (a (.inl i))) =
          Q.carrier.val.map t.op (b i)) ∧
        (∀ i, A.carrier.val.map t.op (a (.inr i)) = j.val.app (op z) (U.carrier.val.map t.op (c i))))
      {x' : M.toSchPseudofunctor.CoGrothendieck} {y' : W.toSchPseudofunctor.CoGrothendieck}
      [IsAffine x'.base] [IsAffine y'.base] (f : x' ⟶ x) (g : y' ⟶ y)
      (ψ : (map w).obj y' ⟶ x') (_ : ψ ≫ f = (map w).map g ≫ φ),
    ∃ (B₀ : Module.Basis σ Γ(x'.base, ⊤) (B.carrier.val.obj (op x')))
      (C : Module.Basis δ Γ(y'.base, ⊤) (U.carrier.val.obj (op y')))
      (b' : Module.Basis σ Γ(y'.base, ⊤) (Q.carrier.val.obj (op y')))
      (a' : Module.Basis (σ ⊕ δ) Γ(y'.base, ⊤) (A.carrier.val.obj (op y')))
      (s : Module.Basis (σ ⊕ δ) Γ(y'.base, ⊤) (L.carrier.val.obj (op y'))),
      (∀ i, B₀ i = B.carrier.val.map f.op (b₀ i)) ∧
      (∀ i, C i = U.carrier.val.map g.op (c i)) ∧
      (∀ i, b' i = Q.carrier.val.map g.op (b i)) ∧
      (∀ i, a' i = A.carrier.val.map g.op (a i)) ∧
      (∀ i, (eqToHom (stackFiniteLocallyFree_pullback_carrier_val w B)).app (op y') (b' i) =
        B.carrier.val.map ψ.op (B₀ i)) ∧
      (∀ i, a' (.inr i) = j.val.app (op y') (C i)) ∧
      (∀ i, (stackFiniteLocallyFree_biprod_fst Q U).val.app (op y') (s (.inl i)) = b' i ∧
        (stackFiniteLocallyFree_biprod_snd Q U).val.app (op y') (s (.inl i)) = 0) ∧
      (∀ i, (stackFiniteLocallyFree_biprod_fst Q U).val.app (op y') (s (.inr i)) = 0 ∧
        (stackFiniteLocallyFree_biprod_snd Q U).val.app (op y') (s (.inr i)) = C i) ∧
      ∀ {z : W.toSchPseudofunctor.CoGrothendieck} (t : z ⟶ y'),
        (∀ i, p.val.app (op z) (A.carrier.val.map t.op (a' (.inl i))) =
          Q.carrier.val.map t.op (b' i)) ∧
        (∀ i, A.carrier.val.map t.op (a' (.inr i)) = j.val.app (op z) (U.carrier.val.map t.op (C i))) := by
  intro Q L b a hb hn x' y' _ _ f g ψ h
  obtain ⟨B₀,hB⟩ := stackFiniteLocallyFree_affineBasis B f b₀
  obtain ⟨C,hC⟩ := stackFiniteLocallyFree_affineBasis U g c
  obtain ⟨b',hb'⟩ := stackFiniteLocallyFree_affineBasis Q g b
  obtain ⟨a',ha'⟩ := stackFiniteLocallyFree_affineBasis A g a
  obtain ⟨s,hl,hr,-⟩ := coneSpecialization_sumBasis Q U y' b' C
  refine ⟨B₀,C,b',a',s,hB,hC,hb',ha',?_,?_,hl,hr,?_⟩
  · intro i
    rw [hb',hB,PresheafOfModules.naturality_apply,hb]
    change B.carrier.val.map ((map w).map g).op (B.carrier.val.map φ.op (b₀ i)) = _
    rw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply,
      ← op_comp, ← op_comp, h]
  · intro i
    rw [ha',hC]
    exact (hn g).2 i
  · intro z t
    have ht := hn (t ≫ g)
    simp only [ha', hb', hC, op_comp, PresheafOfModules.map_comp_apply] at ht ⊢
    exact ht
end HodgeAtoms.Stack
