module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_cover_general

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A morphism from the algebraic space of a coproduct of schemes (for an arbitrary index
type, the coproduct being assumed to exist in `Scheme.{u}`) into an algebraic space is
uniquely determined by its components along the coproduct inclusions, and every family of
components arises. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_desc_general"]
theorem algSpaceHom_coproduct_desc_general {K : Type*} (A : K → Scheme.{u})
    [Limits.HasCoproduct A] {F : AlgSpace.{u}} :
    Function.Bijective fun (φ : AlgSpace.ofScheme.obj (∐ A) ⟶ F) (k : K) =>
      AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ φ := by
  classical
  -- Separator maps out of the coproduct: for each index `i`, the map to the binary
  -- coproduct `A i ⨿ Spec ℤ` that is the left inclusion on the `i`-th summand and the
  -- right inclusion (via the terminal map to `Spec ℤ`) on every other summand. These
  -- exist for an arbitrary index type, with no smallness assumption.
  have hsep : ∀ i : K, ∃ Φ : (∐ A) ⟶ (A i ⨿ Spec (CommRingCat.of (ULift.{u} ℤ))),
      Limits.Sigma.ι A i ≫ Φ = Limits.coprod.inl ∧
      ∀ j, j ≠ i → Limits.Sigma.ι A j ≫ Φ =
        AlgebraicGeometry.specULiftZIsTerminal.from (A j) ≫ Limits.coprod.inr := by
    intro i
    refine ⟨Limits.Sigma.desc (Function.update
      (fun k => AlgebraicGeometry.specULiftZIsTerminal.from (A k) ≫ Limits.coprod.inr)
      i Limits.coprod.inl), ?_, ?_⟩
    · rw [Limits.Sigma.ι_comp_desc, Function.update_self]
    · intro j hji
      rw [Limits.Sigma.ι_comp_desc, Function.update_of_ne hji]
  -- Each coproduct inclusion of schemes is a monomorphism: postcomposing with the
  -- separator map at `i` turns the inclusions into the left binary-coproduct inclusion,
  -- which is a monomorphism.
  have hmono : ∀ i : K, Mono (Limits.Sigma.ι A i) := by
    intro i
    obtain ⟨Φ, hΦ, -⟩ := hsep i
    refine ⟨?_⟩
    intro Y g h hg
    apply (inferInstance : Mono (Limits.coprod.inl :
      A i ⟶ A i ⨿ Spec (CommRingCat.of (ULift.{u} ℤ)))).right_cancellation
    calc g ≫ Limits.coprod.inl = g ≫ (Limits.Sigma.ι A i ≫ Φ) := by rw [hΦ]
      _ = h ≫ (Limits.Sigma.ι A i ≫ Φ) := by
          rw [← Category.assoc, ← Category.assoc, hg]
      _ = h ≫ Limits.coprod.inl := by rw [hΦ]
  -- Distinct summands are disjoint: a scheme mapping into two distinct summands of the
  -- coproduct compatibly is empty, by applying the separator map at the first index and
  -- using that the two binary-coproduct inclusions of points are distinct.
  have hempty : ∀ {Y : Scheme.{u}} {i j : K}, i ≠ j → ∀ {f₁ : Y ⟶ A i} {f₂ : Y ⟶ A j},
      f₁ ≫ Limits.Sigma.ι A i = f₂ ≫ Limits.Sigma.ι A j → IsEmpty Y := by
    intro Y i j hij f₁ f₂ h
    obtain ⟨Φ, hΦi, hΦj⟩ := hsep i
    refine ⟨fun y => ?_⟩
    have hpt : (Limits.coprod.inl : A i ⟶ A i ⨿ Spec (CommRingCat.of (ULift.{u} ℤ))) (f₁ y) =
        (Limits.coprod.inr :
          Spec (CommRingCat.of (ULift.{u} ℤ)) ⟶
            A i ⨿ Spec (CommRingCat.of (ULift.{u} ℤ)))
          (AlgebraicGeometry.specULiftZIsTerminal.from (A j) (f₂ y)) := by
      have hh := congrArg
        (fun ψ : Y ⟶ (A i ⨿ Spec (CommRingCat.of (ULift.{u} ℤ))) => ψ y)
        (show f₁ ≫ (Limits.Sigma.ι A i ≫ Φ) = f₂ ≫ (Limits.Sigma.ι A j ≫ Φ) by
          rw [← Category.assoc, ← Category.assoc, h])
      simpa [Scheme.Hom.comp_apply, hΦi, hΦj j (Ne.symm hij)] using hh
    exact AlgebraicGeometry.inl_ne_inr _ _ (f₁ y)
      (AlgebraicGeometry.specULiftZIsTerminal.from (A j) (f₂ y)) hpt
  -- Any two sections of the sheaf underlying an algebraic space over an empty scheme agree.
  have hemptySec : ∀ {Y : Scheme.{u}} (hY : IsEmpty Y), Subsingleton (F.obj.obj (op Y)) := by
    intro Y hY
    have h := Types.isTerminalEquivUnique (F.obj.obj (op Y))
      (Sheaf.isTerminalOfBotCover ⟨F.obj, F.property.isSheaf⟩ Y
        (Scheme.bot_mem_grothendieckTopology (P := @Flat ⊓ @LocallyOfFinitePresentation) Y))
    letI := h
    exact inferInstance
  -- Sections of the sheaf of an algebraic space over a coproduct of schemes are the same as
  -- families of sections over the summands, by fppf descent along the coproduct inclusions.
  have hsec : (∀ s₁ s₂ : F.obj.obj (op (∐ A)),
        (∀ k, F.obj.map (Limits.Sigma.ι A k).op s₁ = F.obj.map (Limits.Sigma.ι A k).op s₂) →
          s₁ = s₂) ∧
      ∀ t : (∀ k, F.obj.obj (op (A k))), ∃ s : F.obj.obj (op (∐ A)),
        ∀ k, F.obj.map (Limits.Sigma.ι A k).op s = t k := by
    have hcov := Precoverage.generate_mem_toGrothendieck (coproduct_summands_fppf_cover_general A)
    haveI : (Pseudofunctor.ofPresheaf.{u + 1} F.obj).IsStack
        Scheme.fppfPrecoverage.toGrothendieck :=
      (Pseudofunctor.isStack_ofPresheaf_iff F.obj
        Scheme.fppfPrecoverage.toGrothendieck).2
        ((isSheaf_iff_isSheaf_of_type (J := Scheme.fppfPrecoverage.toGrothendieck)
          F.obj).1 F.property.isSheaf)
    have hess : ((Pseudofunctor.ofPresheaf.{u + 1} F.obj).toDescentData
        (fun k => Limits.Sigma.ι A k)).EssSurj := by
      have := Pseudofunctor.isEquivalence_toDescentData
        (F := Pseudofunctor.ofPresheaf.{u + 1} F.obj) (f := fun k => Limits.Sigma.ι A k) hcov
      infer_instance
    have hff := Pseudofunctor.isEquivalence_toDescentData
      (F := Pseudofunctor.ofPresheaf.{u + 1} F.obj) (f := fun k => Limits.Sigma.ι A k) hcov
    constructor
    · intro s₁ s₂ h
      have eiso :
          ((Pseudofunctor.ofPresheaf.{u + 1} F.obj).toDescentData
              (fun k => Limits.Sigma.ι A k)).obj
            (⟨⟨s₁⟩⟩ : (Pseudofunctor.ofPresheaf.{u + 1} F.obj).obj (.mk (op (∐ A)))) ≅
          ((Pseudofunctor.ofPresheaf.{u + 1} F.obj).toDescentData
              (fun k => Limits.Sigma.ι A k)).obj
            (⟨⟨s₂⟩⟩ : (Pseudofunctor.ofPresheaf.{u + 1} F.obj).obj (.mk (op (∐ A)))) :=
        Pseudofunctor.DescentData.isoMk
          (fun k => Pseudofunctor.ofPresheaf.isoMk (P := F.obj) (X := op (A k))
            (h k))
          (fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ => Subsingleton.elim _ _)
      obtain ⟨m, hm⟩ := hff.full.map_surjective eiso.hom
      have hxx := Pseudofunctor.ofPresheaf.eq_of_hom (P := F.obj) (X := op (∐ A)) m
      exact hxx
    · intro t
      have homVal : ∀ {Y : Scheme.{u}} (q : Y ⟶ ∐ A) {i₁ i₂ : K} (f₁ : Y ⟶ A i₁)
          (f₂ : Y ⟶ A i₂) (hf₁ : f₁ ≫ Limits.Sigma.ι A i₁ = q)
          (hf₂ : f₂ ≫ Limits.Sigma.ι A i₂ = q),
          ((Pseudofunctor.ofPresheaf.{u + 1} F.obj).map f₁.op.toLoc).toFunctor.obj ⟨⟨t i₁⟩⟩ ⟶
            ((Pseudofunctor.ofPresheaf.{u + 1} F.obj).map f₂.op.toLoc).toFunctor.obj
              ⟨⟨t i₂⟩⟩ := by
        intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
        by_cases h : i₁ = i₂
        · subst h
          have hfm : f₁ = f₂ := (hmono i₁).right_cancellation f₁ f₂ (hf₁.trans hf₂.symm)
          subst hfm
          exact 𝟙 _
        · have hY : IsEmpty Y := hempty h (hf₁.trans hf₂.symm)
          exact Pseudofunctor.ofPresheaf.homMk
            (show F.obj.map f₁.op (t i₁) = F.obj.map f₂.op (t i₂) from
              @Subsingleton.elim _ (hemptySec hY) _ _)
      obtain ⟨M, ⟨α⟩⟩ := hess.mem_essImage
        ({ obj := fun k => ⟨⟨t k⟩⟩
           hom := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ => homVal q f₁ f₂ hf₁ hf₂
           pullHom_hom := by
             intro Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
             exact Subsingleton.elim _ _
           hom_self := by
             intro Y q i g hg
             exact Subsingleton.elim _ _
           hom_comp := by
             intro Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃
             exact Subsingleton.elim _ _ } :
          (Pseudofunctor.ofPresheaf.{u + 1} F.obj).DescentData
            (fun k => Limits.Sigma.ι A k))
      refine ⟨M.down.as, fun k => ?_⟩
      have hxx := Pseudofunctor.ofPresheaf.eq_of_hom (P := F.obj) (X := op (A k))
        (α.hom.hom k)
      exact hxx
  obtain ⟨hinj, hsurj⟩ := hsec
  constructor
  · intro φ₁ φ₂ h
    refine (AlgSpace.homFromSchemeEquiv (∐ A) F).injective (hinj _ _ fun k => ?_)
    rw [← AlgSpace.homFromSchemeEquiv_precomp (Limits.Sigma.ι A k) F φ₁,
      ← AlgSpace.homFromSchemeEquiv_precomp (Limits.Sigma.ι A k) F φ₂]
    exact congrArg (AlgSpace.homFromSchemeEquiv (A k) F) (congrFun h k)
  · intro ψ
    obtain ⟨s, hs⟩ := hsurj (fun k => AlgSpace.homFromSchemeEquiv (A k) F (ψ k))
    refine ⟨(AlgSpace.homFromSchemeEquiv (∐ A) F).symm s, funext fun k => ?_⟩
    have hk : AlgSpace.homFromSchemeEquiv (A k) F
        (AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫
          (AlgSpace.homFromSchemeEquiv (∐ A) F).symm s) =
        AlgSpace.homFromSchemeEquiv (A k) F (ψ k) := by
      rw [AlgSpace.homFromSchemeEquiv_precomp,
        (AlgSpace.homFromSchemeEquiv (∐ A) F).apply_symm_apply]
      exact hs k
    exact (AlgSpace.homFromSchemeEquiv (A k) F).injective hk

end HodgeAtoms.Stack
