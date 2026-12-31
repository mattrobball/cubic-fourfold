module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_geometry.api
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack SchemeEtaleZariski

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)

attribute [local instance] degreeStableMapProperty_isClosed
open QRR Opposite AlgebraicTopology.Singular
open scoped TensorProduct
local notation "Laur" => LaurentPolynomial ℂ
local notation "Idx" => (Fin 1 →₀ ℤ)
open CategoryTheory.Limits
set_option cleanup.letToHave false
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
/-- Read the zero geometry on the stack of stable maps to the centre: the tower's
cycle is the virtual class of the ranked prestable theory, and the tower's stack is
identified with that stack compatibly with the central projection. -/
theorem BigJAssembly.zeroCentre (req : BigJAssembly.Request)
    (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme)
    (β : IntegralSingularHomology 2 (ComplexPoint F.over))
    (src₀ : Fin (req.s+1) → Polynomial (CohomologyRing F))
    (inv : ℕ) (χ : ULift.{0} (Fin 1) →₀ ℤ) (coeff : Λ →+* Laur)
    (target : StackOver S)
    (proj : StackOver.Hom target
      (let s := req.s;
        let H : FppfSliceStack S := ⟨(degreeStableMapProperty F (s+1) β).fullsubcategory,
          HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (s+1) β,
          HilbertGraph.homologicalDegreeComponent_isStack.{0} F (s+1) β⟩
        Base(H)))
    (result : BigJAssembly.Tower req) (arrow : StackOver.Hom (Base(result.X)) target)
    (geom : BigJAssembly.ZeroGeometry req F V β src₀ inv χ coeff target proj result arrow) :
    let need := fun (result : BigJAssembly.Tower req)
        (arrow : StackOver.Hom (Base(result.X)) target) =>
      let n := req.s + 1
      let M := stableMapDMRealization F n β
      let hM := stableMapDMRealization_dm F n β
      ∃ (A : PrestableTheory F n β)
        (ho : ∀ (T : Scheme.{0}) (x : M.X.toSchPseudofunctor.obj (.mk (op T))),
          A.base.str ((A.p.app (.mk (op T))).toFunctor.obj x) = M.str x)
        (s₁ s₀ : ℕ)
        (J : BehrendFantechiConeWitness (E := A.theory.pot) hM A.theory.hB_dim
          (StackOver.Hom.mk' (𝒳 := M) (𝒴 := A.base) A.p ho) s₁ s₀)
        (e : StackOver.Hom (Base(result.X)) M)
        (he : IsProperMorphismDMStacks result.hX hM e)
        (hk : result.k = ((n : ℤ) - 3) + s₀ - s₁)
        (w : StackOver.Hom M (Base(result.X))),
        e.left.IsFiberwiseEquiv ∧ w ≫ e = 𝟙 M.toOver ∧ e ≫ w = 𝟙 (Base(result.X)).toOver ∧
        w ≫ (arrow ≫ proj) = 𝟙 M.toOver ∧
        chowProperPushforward ℂ _ result.hX hM e he (rationalChowReindex hk result.V) =
          behrendFantechiVirtualClass hM A.theory.hB_dim
            (StackOver.Hom.mk' (𝒳 := M) (𝒴 := A.base) A.p ho) A.theory.pot J
    need result arrow := by
  have z := (BigJAssembly.ZeroGeometry_iff req F V β src₀ inv χ coeff target proj result arrow).mp geom
  refine z.elim fun hfree z => ?_
  refine z.elim fun U z => ?_
  refine z.elim fun R z => ?_
  refine z.elim fun E₀ z => ?_
  refine z.elim fun hH z => ?_
  refine z.elim fun hproper z => ?_
  refine z.elim fun p z => ?_
  refine z.elim fun hp z => ?_
  refine z.elim fun Z z => ?_
  refine z.elim fun π₀ z => ?_
  refine z.elim fun hc z => ?_
  refine z.elim fun desc z => ?_
  refine z.elim fun hd z => ?_
  refine z.elim fun E z => ?_
  refine z.elim fun G z => ?_
  refine z.elim fun B z => ?_
  refine z.elim fun fev z => ?_
  have ep := z.1
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  have z := z.2
  refine z.elim fun zc z => ?_
  refine z.elim fun scalar z => ?_
  have z := z.2
  have z := z.2
  have hres := z.1
  refine z.2.elim fun e₀ z => ?_
  have harr := z.1
  have hproj := z.2
  clear z
  intro need
  have tr {α : Type _} {β : α → Type _} (P : ∀ a, β a → Prop)
      {a b : α} {f : β a} {g : β b} (h : a = b) (e : HEq f g) (u : P b g) : P a f := by
    subst b
    cases eq_of_heq e
    exact u
  refine tr need hres harr ?_
  unfold need
  obtain ⟨A,ho,s₁,s₀,J,e,he,hk,hfe,hpe,hep,hclass⟩ :=
    bigJFixed_centre_source F (req.s+1) β hH p hp ep
  obtain ⟨id, hid⟩ := ep
  have hp1 : p = 𝟙 (stableMapDMRealization F (req.s+1) β).toOver := hid.trans (eqToHom_refl _ _)
  refine ⟨A,ho,s₁,s₀,J,e,he,hk,p,hfe,hpe,hep,?_,hclass⟩
  have h5 : cmp p (cmp e₀ proj) = cmp p (𝟙 _) := by
    exact congrArg (fun k => cmp p k) hproj
  have h6 : cmp p (𝟙 _) = p := by
    exact @Category.comp_id (Over (schemeStack S)) inferInstance _ _ p
  exact (h5.trans h6).trans hp1

end HodgeAtoms
