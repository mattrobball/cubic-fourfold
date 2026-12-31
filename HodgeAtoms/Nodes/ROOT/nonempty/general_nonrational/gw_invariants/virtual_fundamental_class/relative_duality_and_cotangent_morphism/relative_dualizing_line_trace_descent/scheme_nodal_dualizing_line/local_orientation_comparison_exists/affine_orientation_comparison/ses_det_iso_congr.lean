module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_lift_formula
import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
import StacksFrontier.Homology.TwoTermComplex.DeterminantLineBaseChange
public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

public section
open Module TensorProduct exteriorPower
open scoped ChangeOfRings TensorProduct

universe u

/-- The short-exact determinant isomorphism is natural under isomorphism of short
exact sequences: transporting a pure tensor along the module isomorphisms in an
isomorphism of short exact sequences commutes with `sesDetIso`, by the lift
formula on exterior generators and span induction. -/
@[blueprint "HodgeAtoms.sesDetIso_congrMap"]
theorem HodgeAtoms.sesDetIso_congrMap
    {S U V W U' V' W' : Type*} [CommRing S]
    [AddCommGroup U] [Module S U] [AddCommGroup V] [Module S V]
    [AddCommGroup W] [Module S W]
    [AddCommGroup U'] [Module S U'] [AddCommGroup V'] [Module S V']
    [AddCommGroup W'] [Module S W']
    [Module.Finite S U] [Module.Projective S U] [Module.Finite S W] [Module.Projective S W]
    [Module.Finite S U'] [Module.Projective S U'] [Module.Finite S W'] [Module.Projective S W']
    {a b : ℕ}
    (ha : ∀ p, Module.rankAtStalk (R := S) U p = a)
    (hb : ∀ p, Module.rankAtStalk (R := S) W p = b)
    (ha' : ∀ p, Module.rankAtStalk (R := S) U' p = a)
    (hb' : ∀ p, Module.rankAtStalk (R := S) W' p = b)
    (f : U →ₗ[S] V) (g : V →ₗ[S] W)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : U' →ₗ[S] V') (g' : V' →ₗ[S] W')
    (hf' : Function.Injective f') (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (eU : U ≃ₗ[S] U') (eV : V ≃ₗ[S] V') (eW : W ≃ₗ[S] W')
    (h1 : f'.comp eU.toLinearMap = eV.toLinearMap.comp f)
    (h2 : g'.comp eV.toLinearMap = eW.toLinearMap.comp g)
    (x : ⋀[S]^a U) (y : ⋀[S]^b W) :
    HodgeAtoms.sesDetIso ha' hb' f' g' hf' hfg' hg'
        (exteriorPower.map a eU x ⊗ₜ[S] exteriorPower.map b eW y) =
      exteriorPower.map (a + b) eV
        (HodgeAtoms.sesDetIso ha hb f g hf hfg hg (x ⊗ₜ[S] y)) := by
  have hpure : ∀ (u : Fin a → U) (w : Fin b → W),
      HodgeAtoms.sesDetIso ha' hb' f' g' hf' hfg' hg'
          (exteriorPower.map a eU (exteriorPower.ιMulti S a u) ⊗ₜ[S]
            exteriorPower.map b eW (exteriorPower.ιMulti S b w)) =
        exteriorPower.map (a + b) eV
          (HodgeAtoms.sesDetIso ha hb f g hf hfg hg
            (exteriorPower.ιMulti S a u ⊗ₜ[S] exteriorPower.ιMulti S b w)) := by
    intro u w
    choose v hv using fun j => hg (w j)
    have hv' : ∀ j, g' (eV (v j)) = eW (w j) := by
      intro j
      have h := LinearMap.congr_fun h2 (v j)
      simpa [hv j] using h
    have hL := HodgeAtoms.sesDetIso_lift_formula ha hb f g hf hfg hg u w v hv
    have hL' := HodgeAtoms.sesDetIso_lift_formula ha' hb' f' g' hf' hfg' hg'
      (eU ∘ u) (eW ∘ w) (fun j => eV (v j)) hv'
    have hL'' : HodgeAtoms.sesDetIso ha' hb' f' g' hf' hfg' hg'
        (exteriorPower.ιMulti S a (⇑eU.toLinearMap ∘ u) ⊗ₜ[S]
          exteriorPower.ιMulti S b (⇑eW.toLinearMap ∘ w)) =
        exteriorPower.ιMulti S (a + b)
          (Fin.append (f' ∘ (⇑eU.toLinearMap ∘ u)) (fun j => eV (v j))) := hL'
    have hvec : Fin.append (f' ∘ (⇑eU.toLinearMap ∘ u)) (fun j => eV (v j)) =
        (fun k => eV (Fin.append (f ∘ u) v k)) := by
      ext k
      refine Fin.addCases ?_ ?_ k
      · intro i
        have h := LinearMap.congr_fun h1 (u i)
        simp [Fin.append] at h ⊢
        exact h
      · intro j
        simp [Fin.append]
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti, hL, hL'',
      exteriorPower.map_apply_ιMulti, hvec]
    rfl
  have hxmem : x ∈ Submodule.span S (Set.range (exteriorPower.ιMulti S a)) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  have hymem : y ∈ Submodule.span S (Set.range (exteriorPower.ιMulti S b)) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  refine Submodule.span_induction₂ (p := fun x' y' _ _ =>
    HodgeAtoms.sesDetIso ha' hb' f' g' hf' hfg' hg'
        (exteriorPower.map a eU x' ⊗ₜ[S] exteriorPower.map b eW y') =
      exteriorPower.map (a + b) eV
        (HodgeAtoms.sesDetIso ha hb f g hf hfg hg (x' ⊗ₜ[S] y'))) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hxmem hymem
  · intro x' y' hx' hy'
    obtain ⟨u, rfl⟩ := hx'
    obtain ⟨w, rfl⟩ := hy'
    exact hpure u w
  · intro y' _
    simp
  · intro x' _
    simp
  · intro x₁ x₂ z _ _ _ ih₁ ih₂
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add]
    rw [ih₁, ih₂]
  · intro x' y₁ y₂ _ _ _ ih₁ ih₂
    simp only [TensorProduct.tmul_add, map_add]
    rw [ih₁, ih₂]
  · intro r x' y' _ _ ih
    simp only [map_smul, TensorProduct.smul_tmul]
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul]
    simp only [map_smul]
    rw [ih]
  · intro r x' y' _ _ ih
    simp only [map_smul]
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul]
    simp only [map_smul]
    rw [ih]

/-- Base change along any ring map preserves injectivity, exactness and surjectivity
of a short exact sequence whose quotient term is projective: the sequence splits over
the base ring, via a section of the surjection and the induced retraction. -/
@[blueprint "HodgeAtoms.sesDetBaseChange_hyps"]
theorem HodgeAtoms.sesDetBaseChange_hyps
    {R B U V W : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Module.Projective R W]
    (f : U →ₗ[R] V) (g : V →ₗ[R] W)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective (f.baseChange B) ∧ Function.Exact (f.baseChange B) (g.baseChange B) ∧
      Function.Surjective (g.baseChange B) := by
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg)
  have hgf : g.comp f = 0 := by
    ext u
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    have hmem : f u ∈ LinearMap.ker g := by
      rw [LinearMap.exact_iff.mp hfg]
      exact ⟨u, rfl⟩
    exact hmem
  have hker : ∀ x : V, g (x - s (g x)) = 0 := by
    intro x
    have h := LinearMap.congr_fun hs (g x)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [map_sub, h, sub_self]
  let π' : V →ₗ[R] LinearMap.range f :=
    LinearMap.codRestrict _ (LinearMap.id - s.comp g) (fun x => by
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
      rw [← LinearMap.exact_iff.mp hfg]
      exact hker x)
  let π : V →ₗ[R] U := (LinearEquiv.ofInjective f hf).symm.toLinearMap.comp π'
  have hfπ : f.comp π = LinearMap.id - s.comp g := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe]
    have h1 : (LinearEquiv.ofInjective f hf) (π x) = π' x := by
      simp [π]
    have h2 := congrArg Subtype.val h1
    simp only [LinearEquiv.ofInjective_apply] at h2
    have h3 : ((π' x : LinearMap.range f) : V) = x - s (g x) := rfl
    rw [h3] at h2
    exact h2
  have hπf : π.comp f = LinearMap.id := by
    ext u
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    apply hf
    have h := LinearMap.congr_fun hfπ (f u)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at h
    have h0 : g (f u) = 0 := by
      have h0' := LinearMap.congr_fun hgf u
      simpa using h0'
    rw [h, h0]
    simp
  have hπfB : (π.baseChange B).comp (f.baseChange B) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hπf, LinearMap.baseChange_id]
  have hgsB : (g.baseChange B).comp (s.baseChange B) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hs, LinearMap.baseChange_id]
  have hcomp : (f.baseChange B).comp (π.baseChange B) +
      (s.baseChange B).comp (g.baseChange B) = LinearMap.id := by
    apply LinearMap.ext
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a x =>
        have hfx : f (π x) = x - s (g x) := by
          have h := LinearMap.congr_fun hfπ x
          simpa using h
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
          LinearMap.baseChange_tmul, hfx, TensorProduct.tmul_sub, ← TensorProduct.tmul_add,
          sub_add_cancel]
    | add y₁ y₂ h₁ h₂ =>
        simp [map_add, h₁, h₂]
  have hidB : ∀ y : B ⊗[R] V, y =
      (f.baseChange B) ((π.baseChange B) y) + (s.baseChange B) ((g.baseChange B) y) := by
    intro y
    have h := LinearMap.congr_fun hcomp y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h
    exact h.symm
  refine ⟨?_, ?_, ?_⟩
  · apply Function.LeftInverse.injective (g := π.baseChange B)
    intro y
    have h := LinearMap.congr_fun hπfB y
    simpa using h
  · intro y
    constructor
    · intro hy
      refine ⟨(π.baseChange B) y, ?_⟩
      nth_rewrite 2 [hidB y]
      rw [hy]
      simp
    · rintro ⟨z, rfl⟩
      have h : ((g.baseChange B).comp (f.baseChange B)) z = 0 := by
        rw [← LinearMap.baseChange_comp, hgf]
        simp
      simpa using h
  · intro w
    refine ⟨(s.baseChange B) w, ?_⟩
    have h := LinearMap.congr_fun hgsB w
    simpa using h

/-- Dualising a tensor product of equivalences commutes with the tensor-dual
distribution equivalence. -/
@[blueprint "HodgeAtoms.dualDistribEquiv_congr_dualMap"]
theorem HodgeAtoms.dualDistribEquiv_congr_dualMap
    {S X Y X' Y' : Type*} [CommRing S]
    [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
    [AddCommGroup X'] [Module S X'] [AddCommGroup Y'] [Module S Y']
    [Module.Finite S X] [Module.Finite S Y] [Module.Projective S X] [Module.Projective S Y]
    [Module.Finite S X'] [Module.Finite S Y'] [Module.Projective S X'] [Module.Projective S Y']
    (e₁ : X ≃ₗ[S] X') (e₂ : Y ≃ₗ[S] Y') :
    (TensorProduct.congr e₁.dualMap e₂.dualMap) ≪≫ₗ
        TensorProduct.dualDistribEquiv S X Y =
      TensorProduct.dualDistribEquiv S X' Y' ≪≫ₗ
        (TensorProduct.congr e₁ e₂).dualMap := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul ψ χ =>
      apply LinearMap.ext
      intro t₂
      induction t₂ using TensorProduct.inductionOn with
      | tmul x y =>
          simp [LinearEquiv.dualMap_apply, TensorProduct.congr_tmul]
      | add t₁ t₂ h₁ h₂ =>
          rw [map_add, map_add, h₁, h₂]
  | add t₁ t₂ h₁ h₂ =>
      simp [map_add, h₁, h₂]

/-- Exterior-power transport along an equivalence commutes with regrading casts. -/
@[blueprint "HodgeAtoms.exteriorPower_map_ofEq"]
theorem HodgeAtoms.exteriorPower_map_ofEq
    {S M M' : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
    (e : M ≃ₗ[S] M') (n n' : ℕ) (h : n = n') (x : ⋀[S]^n M) :
    exteriorPower.map n' e
        ((LinearEquiv.ofEq (⋀[S]^n M) (⋀[S]^n' M) (congrArg (fun k => ⋀[S]^k M) h)) x) =
      (LinearEquiv.ofEq (⋀[S]^n M') (⋀[S]^n' M') (congrArg (fun k => ⋀[S]^k M') h))
        (exteriorPower.map n e x) := by
  subst h
  simp

/-- The exterior-power base-change equivalence at `1 ⊗ x` commutes with regrading
casts on both sides. -/
@[blueprint "HodgeAtoms.exteriorPower_baseChangeEquiv_ofEq_tmul"]
theorem HodgeAtoms.exteriorPower_baseChangeEquiv_ofEq_tmul
    {R B M : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup M] [Module R M]
    (n n' : ℕ) (h : n = n') (x : ⋀[R]^n M) :
    exteriorPower.baseChangeEquiv R M B n'
        (1 ⊗ₜ[R] ((LinearEquiv.ofEq (⋀[R]^n M) (⋀[R]^n' M)
          (congrArg (fun k => ⋀[R]^k M) h)) x)) =
      (LinearEquiv.ofEq (⋀[B]^n (B ⊗[R] M)) (⋀[B]^n' (B ⊗[R] M))
        (congrArg (fun k => ⋀[B]^k (B ⊗[R] M)) h))
        (exteriorPower.baseChangeEquiv R M B n (1 ⊗ₜ[R] x)) := by
  subst h
  simp

/-- Transport of `sesDetIso` under an isomorphism of short exact sequences,
with possibly different (propositionally equal) constant ranks on the two sides. -/
@[blueprint "HodgeAtoms.sesDetIso_congrMapCast"]
theorem HodgeAtoms.sesDetIso_congrMapCast
    {S U V W U' V' W' : Type*} [CommRing S]
    [AddCommGroup U] [Module S U] [AddCommGroup V] [Module S V]
    [AddCommGroup W] [Module S W]
    [AddCommGroup U'] [Module S U'] [AddCommGroup V'] [Module S V']
    [AddCommGroup W'] [Module S W']
    [Module.Finite S U] [Module.Projective S U] [Module.Finite S W] [Module.Projective S W]
    [Module.Finite S U'] [Module.Projective S U'] [Module.Finite S W'] [Module.Projective S W']
    {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    (haU : ∀ p, Module.rankAtStalk (R := S) U p = a)
    (hbW : ∀ p, Module.rankAtStalk (R := S) W p = b)
    (haU' : ∀ p, Module.rankAtStalk (R := S) U' p = a')
    (hbW' : ∀ p, Module.rankAtStalk (R := S) W' p = b')
    (f : U →ₗ[S] V) (g : V →ₗ[S] W)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (f' : U' →ₗ[S] V') (g' : V' →ₗ[S] W')
    (hf' : Function.Injective f') (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (eU : U ≃ₗ[S] U') (eV : V ≃ₗ[S] V') (eW : W ≃ₗ[S] W')
    (h1 : f'.comp eU.toLinearMap = eV.toLinearMap.comp f)
    (h2 : g'.comp eV.toLinearMap = eW.toLinearMap.comp g)
    (x : ⋀[S]^a U) (y : ⋀[S]^b W) :
    HodgeAtoms.sesDetIso haU' hbW' f' g' hf' hfg' hg'
        ((LinearEquiv.ofEq (⋀[S]^a U') (⋀[S]^a' U') (congrArg (fun k => ⋀[S]^k U') ha))
            (exteriorPower.map a eU x) ⊗ₜ[S]
          (LinearEquiv.ofEq (⋀[S]^b W') (⋀[S]^b' W') (congrArg (fun k => ⋀[S]^k W') hb))
            (exteriorPower.map b eW y)) =
      (LinearEquiv.ofEq (⋀[S]^(a + b) V') (⋀[S]^(a' + b') V')
        (congrArg (fun k => ⋀[S]^k V') (congrArg₂ (· + ·) ha hb)))
        (exteriorPower.map (a + b) eV
          (HodgeAtoms.sesDetIso haU hbW f g hf hfg hg (x ⊗ₜ[S] y))) := by
  subst ha
  subst hb
  simp only [LinearEquiv.ofEq_rfl, LinearEquiv.refl_apply]
  exact HodgeAtoms.sesDetIso_congrMap haU hbW haU' hbW' f g hf hfg hg f' g' hf' hfg' hg'
    eU eV eW h1 h2 x y

set_option backward.isDefEq.respectTransparency false in
/-- The scalar extension of the kernel of a surjection onto a projective module is
equivalent, via the extend-scalars identification, to the kernel of the
scalar-extended map as a morphism in `ModuleCat`. -/
@[blueprint "HodgeAtoms.exists_extendScalarsKerEquiv"]
theorem HodgeAtoms.exists_extendScalarsKerEquiv
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {V W : ModuleCat.{u} R} [Module.Projective R W]
    (g : V →ₗ[R] W) (hg : Function.Surjective g) :
    ∃ κB : (B ⊗[R] LinearMap.ker g) ≃ₗ[B]
        LinearMap.ker (((ModuleCat.extendScalars (algebraMap R B)).map
          (ModuleCat.ofHom g)).hom),
      ∀ t, ((κB t : LinearMap.ker (((ModuleCat.extendScalars (algebraMap R B)).map
            (ModuleCat.ofHom g)).hom)) :
          ↑((ModuleCat.extendScalars (algebraMap R B)).obj V)) =
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv.symm)
          ((LinearMap.ker g).subtype.baseChange B t) := by
  let κ := Stacks.TwoTermComplex.kernelBaseChangeEquiv B g hg
  have hκ : ∀ t, ((κ t : LinearMap.ker (g.baseChange B)) : B ⊗[R] V) =
      (LinearMap.ker g).subtype.baseChange B t :=
    Stacks.TwoTermComplex.coe_kernelBaseChangeEquiv B g hg
  have hmapTmul : ∀ (a : B) (x : V),
      (((ModuleCat.extendScalars (algebraMap R B)).map (ModuleCat.ofHom g)).hom) (a ⊗ₜ[R] x) =
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) W).toLinearEquiv.symm)
          (a ⊗ₜ[R] (g x)) := by
    intro a x
    show ((ModuleCat.extendScalars (algebraMap R B)).map (ModuleCat.ofHom g)) (a ⊗ₜ[R] x) =
      ((ModuleCat.extendScalarsAlgebraMapIso (S := B) W).inv) (a ⊗ₜ[R] (g x))
    erw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
    rfl
  have hkerCongr1 : ∀ t : B ⊗[R] V,
      (((ModuleCat.extendScalars (algebraMap R B)).map (ModuleCat.ofHom g)).hom)
          (((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv.symm) t) =
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) W).toLinearEquiv.symm)
          ((g.baseChange B) t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a x =>
        have h1 : ((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv.symm)
            (a ⊗ₜ[R] x) = a ⊗ₜ[R, algebraMap R B] x := by
          show ((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).inv) (a ⊗ₜ[R] x) =
            a ⊗ₜ[R, algebraMap R B] x
          exact ModuleCat.extendScalarsAlgebraMapIso_inv_tmul _ _ _
        rw [h1]
        erw [hmapTmul]
        rw [LinearMap.baseChange_tmul]
    | add t₁ t₂ h₁ h₂ =>
        simp [map_add, h₁, h₂]
  have hkerCongr2 : ∀ t : ↑((ModuleCat.extendScalars (algebraMap R B)).obj V),
      (g.baseChange B)
          (((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv) t) =
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) W).toLinearEquiv)
          ((((ModuleCat.extendScalars (algebraMap R B)).map (ModuleCat.ofHom g)).hom) t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a x =>
        erw [ModuleCat.extendScalarsAlgebraMapIso_hom_tmul, LinearMap.baseChange_tmul, hmapTmul]
        simp
    | add t₁ t₂ h₁ h₂ =>
        have e1 : ((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv)
            (t₁ + t₂) =
            ((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv) t₁ +
              ((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv) t₂ :=
          map_add _ _ _
        have e2 : (((ModuleCat.extendScalars (algebraMap R B)).map (ModuleCat.ofHom g)).hom)
            (t₁ + t₂) =
            (((ModuleCat.extendScalars (algebraMap R B)).map (ModuleCat.ofHom g)).hom) t₁ +
              (((ModuleCat.extendScalars (algebraMap R B)).map (ModuleCat.ofHom g)).hom) t₂ :=
          map_add _ _ _
        have e3 : ((ModuleCat.extendScalarsAlgebraMapIso (S := B) W).toLinearEquiv)
            ((((ModuleCat.extendScalars (algebraMap R B)).map (ModuleCat.ofHom g)).hom) t₁ +
              (((ModuleCat.extendScalars (algebraMap R B)).map (ModuleCat.ofHom g)).hom) t₂) =
            ((ModuleCat.extendScalarsAlgebraMapIso (S := B) W).toLinearEquiv)
              ((((ModuleCat.extendScalars (algebraMap R B)).map (ModuleCat.ofHom g)).hom) t₁) +
            ((ModuleCat.extendScalarsAlgebraMapIso (S := B) W).toLinearEquiv)
              ((((ModuleCat.extendScalars (algebraMap R B)).map (ModuleCat.ofHom g)).hom) t₂) :=
          map_add _ _ _
        have e4 : (g.baseChange B)
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv) t₁ +
              ((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv) t₂) =
            (g.baseChange B)
                (((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv) t₁) +
              (g.baseChange B)
                (((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv) t₂) :=
          map_add _ _ _
        rw [e1, e4, e2, e3, h₁, h₂]
  let kerCongr : (LinearMap.ker (g.baseChange B)) ≃ₗ[B]
      (LinearMap.ker (((ModuleCat.extendScalars (algebraMap R B)).map (ModuleCat.ofHom g)).hom)) :=
    LinearEquiv.ofLinearMap
      (LinearMap.codRestrict _
        (((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv.symm).toLinearMap.comp
          (LinearMap.ker (g.baseChange B)).subtype) (by
        intro y
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
        show (((ModuleCat.extendScalars (algebraMap R B)).map (ModuleCat.ofHom g)).hom)
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv.symm)
              (y : B ⊗[R] V)) = 0
        rw [hkerCongr1]
        have hy : (g.baseChange B) (y : B ⊗[R] V) = 0 := LinearMap.mem_ker.mp y.2
        simp [hy]))
      (LinearMap.codRestrict _
        (((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv).toLinearMap.comp
          (LinearMap.ker (((ModuleCat.extendScalars (algebraMap R B)).map (ModuleCat.ofHom g)).hom)).subtype) (by
        intro y
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
        show (g.baseChange B)
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv)
              (y : ↑((ModuleCat.extendScalars (algebraMap R B)).obj V))) = 0
        rw [hkerCongr2]
        have hy : (((ModuleCat.extendScalars (algebraMap R B)).map (ModuleCat.ofHom g)).hom)
            (y : ↑((ModuleCat.extendScalars (algebraMap R B)).obj V)) = 0 :=
          LinearMap.mem_ker.mp y.2
        simp [hy]))
      (by
        apply LinearMap.ext
        intro y
        apply Subtype.ext
        show ((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv.symm)
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv)
              (y : ↑((ModuleCat.extendScalars (algebraMap R B)).obj V))) =
          (y : ↑((ModuleCat.extendScalars (algebraMap R B)).obj V))
        simp)
      (by
        apply LinearMap.ext
        intro y
        apply Subtype.ext
        show ((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv)
            (((ModuleCat.extendScalarsAlgebraMapIso (S := B) V).toLinearEquiv.symm)
              (y : B ⊗[R] V)) =
          (y : B ⊗[R] V)
        simp)
  refine ⟨κ ≪≫ₗ kerCongr, fun t => ?_⟩
  simp [kerCongr, hκ t]
