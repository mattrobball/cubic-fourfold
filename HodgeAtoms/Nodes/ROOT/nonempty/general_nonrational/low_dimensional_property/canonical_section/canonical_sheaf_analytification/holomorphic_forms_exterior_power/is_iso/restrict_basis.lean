module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf_public.holomorphicFormSheaf
import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.Adjunctions
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Topology.Sheaves.Abelian

public section

open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- An additive map that carries one basis onto another, and intertwines scalar multiplication
through a ring isomorphism, is bijective. -/
@[blueprint "basisTransportBijective"]
theorem basisTransportBijective {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
    {ι : Type*} [Fintype ι] (eR : R₁ ≃+* R₂)
    (b₁ : Module.Basis ι R₁ M₁) (b₂ : Module.Basis ι R₂ M₂)
    (f : M₁ → M₂) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (r : R₁) (x : M₁), f (r • x) = eR r • f x)
    (hmap : ∀ i, f (b₁ i) = b₂ i) :
    Function.Bijective f := by
  let e₁ : M₁ ≃ (ι → R₁) := b₁.equivFun.toEquiv
  let e₂ : M₂ ≃ (ι → R₂) := b₂.equivFun.toEquiv
  let g : (ι → R₁) ≃ (ι → R₂) := Equiv.piCongrRight fun _ => eR.toEquiv
  have hfg : f = e₂.symm ∘ g ∘ e₁ := by
    funext x
    have hx := (b₁.sum_repr x).symm
    have hsum : ∀ (s : Finset ι) (a : ι → R₁),
        f (∑ i ∈ s, a i • b₁ i) = ∑ i ∈ s, eR (a i) • b₂ i := by
      intro s a
      induction s using Finset.cons_induction with
      | empty =>
        have h0 : f 0 = 0 := by
          have := hsmul 0 (0 : M₁)
          simpa using this
        simpa using h0
      | cons k s hk ih =>
        rw [Finset.sum_cons, Finset.sum_cons, hadd, hsmul, hmap, ih]
    calc f x = f (∑ i, b₁.repr x i • b₁ i) := congrArg f hx
      _ = ∑ i, eR (b₁.repr x i) • b₂ i := hsum Finset.univ _
      _ = e₂.symm (g (e₁ x)) := (b₂.equivFun_symm_apply _).symm
  rw [hfg]
  exact e₂.symm.bijective.comp (g.bijective.comp e₁.bijective)

/-- If the restrictions of a finite family of holomorphic `p`-forms over `W` form a basis of the
sections over every open `V ⊆ W`, then those forms exhibit the restriction of the holomorphic
`p`-form sheaf to `W` as a free sheaf. -/
@[blueprint "holomorphicFormRestrictBasisFree"]
theorem holomorphicFormRestrictBasisFree
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    {ι : Type} [Fintype ι] (W : Opens Y)
    (s : ι → (holomorphicFormSheaf n p Y).val.obj (op W))
    (hB : ∀ (V : Opens Y) (hVW : V ≤ W),
      ∃ B : Module.Basis ι
        (((sheafCompose (Opens.grothendieckTopology Y) (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj (op V))
        ((holomorphicFormSheaf n p Y).val.obj (op V)),
        ∀ i, B i = (holomorphicFormSheaf n p Y).val.map (homOfLE hVW).op (s i)) :
    IsIso ((SheafOfModules.freeHomEquiv ((holomorphicFormSheaf n p Y).over W)).symm
      (fun i => (SheafOfModules.overSectionsEquiv (holomorphicFormSheaf n p Y) W).symm (s i))) := by
  let M := holomorphicFormSheaf n p Y
  let R := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y
  let eM_hom : SheafOfModules.free (R := (TauCeti.SheafOfModules.ringCatSheaf R).over W) ι ⟶
      M.over W :=
    (SheafOfModules.freeHomEquiv (M.over W)).symm
      (fun i => (SheafOfModules.overSectionsEquiv M W).symm (s i))
  have happ : ∀ Vop : (Over W)ᵒᵖ, IsIso (eM_hom.val.app Vop) := by
    intro Vop
    rcases Vop with ⟨V'⟩
    let V : Opens Y := V'.left
    have hVW : V ≤ W := V'.hom.le
    obtain ⟨B, hBspec⟩ := hB V hVW
    have hhom : V'.hom = homOfLE hVW := Subsingleton.elim _ _
    let bF := TauCeti.SheafOfModules.freeBasis (R := R.over W) ι (op V')
    rw [ConcreteCategory.isIso_iff_bijective]
    refine basisTransportBijective
      ({ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
         map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl } :
        (((R.over W).obj.obj (op V')) : Type) ≃+*
          (((sheafCompose (Opens.grothendieckTopology Y) (forget₂ CommRingCat RingCat)).obj
            R).obj.obj (op V) : Type))
      bF B (eM_hom.val.app (op V'))
      (fun x y => (eM_hom.val.app (op V')).hom.map_add x y)
      (fun r x => (eM_hom.val.app (op V')).hom.map_smul r x)
      (fun i => by
        rw [hBspec i, TauCeti.SheafOfModules.freeBasis_apply]
        have hsec := congrArg (fun z : (M.over W).sections => z.eval (op V'))
          (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
            (fun j => (SheafOfModules.overSectionsEquiv M W).symm (s j)) i)
        have hres := (M.overSectionsEquiv_symm_apply_eval W (s i) V').trans
          (congrArg (M.val.map · (s i)) (congrArg Opposite.op hhom))
        exact hsec.trans hres)
  let isoVal : (SheafOfModules.forget _).obj
      (SheafOfModules.free (R := (TauCeti.SheafOfModules.ringCatSheaf R).over W) ι) ≅
      (SheafOfModules.forget _).obj (M.over W) :=
    PresheafOfModules.isoMk (fun Vop => @asIso _ _ _ _ _ (happ Vop))
      (fun _ _ f => eM_hom.val.naturality f)
  have hval_iso : IsIso ((SheafOfModules.forget _).map eM_hom) := isoVal.isIso_hom
  exact isIso_of_reflects_iso eM_hom (SheafOfModules.forget _)

end HodgeAtoms
