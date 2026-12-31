module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_degree_two
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child1_lam_weight_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api

public section

open CategoryTheory

namespace HodgeAtoms

variable {F Y : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
  [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- Restriction to a locus followed by restriction along a map into it is restriction along the
composite. -/
theorem borelRestriction_comp_apply {E : Type} [TopologicalSpace E] [MulAction ℂˣ E]
    [ContinuousSMul ℂˣ E] (f : C(F, Y)) (hf : ∀ (t : ℂˣ) (x : F), f (t • x) = t • f x)
    (g : C(E, F)) (hg : ∀ (t : ℂˣ) (x : E), g (t • x) = t • g x)
    (h : C(E, Y)) (hh : ∀ (t : ℂˣ) (x : E), h (t • x) = t • h x) (hfg : f.comp g = h) (k : ℕ)
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) Y k) :
    (borelRestriction (ModuleCat.of ℂ ℂ) g hg k).hom
        ((borelRestriction (ModuleCat.of ℂ ℂ) f hf k).hom ξ) =
      (borelRestriction (ModuleCat.of ℂ ℂ) h hh k).hom ξ := by
  subst hfg
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (borelRestriction_comp (ModuleCat.of ℂ ℂ) f hf g hg k)) ξ).symm

/-- Restriction along a composite, read from right to left: if `f ∘ g = h` and `ξ` restricts to
`c` along `h`, then the restriction of `ξ` along `f` restricts to `c` along `g`. The structures on
the three spaces are read off from the goal. -/
theorem borelRestriction_eq_of_comp {E F Y : Type} {tE : TopologicalSpace E}
    {mE : MulAction ℂˣ E} {cE : ContinuousSMul ℂˣ E} {tF : TopologicalSpace F}
    {mF : MulAction ℂˣ F} {cF : ContinuousSMul ℂˣ F} {tY : TopologicalSpace Y}
    {mY : MulAction ℂˣ Y} {cY : ContinuousSMul ℂˣ Y}
    {f : C(F, Y)} {hf : ∀ (t : ℂˣ) (x : F), f (t • x) = t • f x}
    {g : C(E, F)} {hg : ∀ (t : ℂˣ) (x : E), g (t • x) = t • g x}
    {h : C(E, Y)} {hh : ∀ (t : ℂˣ) (x : E), h (t • x) = t • h x} {k : ℕ}
    {ξ : borelCohomology (ModuleCat.of ℂ ℂ) Y k} {c : borelCohomology (ModuleCat.of ℂ ℂ) E k}
    (H : (borelRestriction (ModuleCat.of ℂ ℂ) h hh k).hom ξ = c) (hfg : f.comp g = h) :
    (borelRestriction (ModuleCat.of ℂ ℂ) g hg k).hom
      ((borelRestriction (ModuleCat.of ℂ ℂ) f hf k).hom ξ) = c :=
  (borelRestriction_comp_apply f hf g hg h hh hfg k ξ).trans H

/-- If a degree-two class restricts on a fixed locus `F` to an ordinary class plus `c λ`, then it
restricts to `c λ` at every point of `F`. -/
theorem borelRestriction_point_of_component (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    [MulAction ℂˣ PUnit.{1}] [ContinuousSMul ℂˣ PUnit.{1}]
    (f : C(F, Y)) (hf : ∀ (t : ℂˣ) (x : F), f (t • x) = t • f x)
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) Y 2)
    (x : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (c : ℂ)
    (h : DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
          ((borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom ξ) =
        ordinaryToBorelCohomology F htriv (DirectSum.of (fun k : ℕ =>
          ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 x) +
          c • borelLambda F ℂ) (a : F)
    (hp : ∀ (t : ℂˣ) (q : PUnit.{1}),
      ContinuousMap.const PUnit.{1} (f a) (t • q) = t • ContinuousMap.const PUnit.{1} (f a) q) :
    (borelRestriction (ModuleCat.of ℂ ℂ) (ContinuousMap.const PUnit.{1} (f a)) hp 2).hom ξ =
      c • borelLambda PUnit.{1} ℂ 2 :=
  (borelRestriction_comp_apply f hf (ContinuousMap.const PUnit.{1} a) (fun t _ => (htriv t a).symm)
    (ContinuousMap.const PUnit.{1} (f a)) hp rfl 2 ξ).symm.trans
      (borelRestriction_point_degree_two F htriv a _ _ x c h)

/-- A degree-two class that restricts on `F` to a multiple of `λ` vanishes on the ordinary fibre
of `F`. -/
theorem borelFibre_eq_zero_of_restriction (f : C(F, Y))
    (hf : ∀ (t : ℂˣ) (x : F), f (t • x) = t • f x)
    (ξ : borelCohomology (ModuleCat.of ℂ ℂ) Y 2) (c : ℂ)
    (h : (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom ξ = c • borelLambda F ℂ 2) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom f ≫ borelFibreInclusion Y 2) 2).hom ξ = 0 := by
  rw [← borelFibreInclusion_borelApproximationMap_comp f hf 2, TopCat.singularCohomologyMap_comp]
  have h0 := (borelLambda_fibreInclusion_eq_zero (Y := F)).1
  rw [← DirectSum.apply_eq_component] at h0
  exact ((congrArg (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F 2) 2).hom h).trans
      ((map_smul _ c _).trans (congrArg (c • ·) h0))).trans (smul_zero c)

/-- The image of an ordinary degree-two class in the Borel cohomology ring of a space with trivial
action is concentrated in degree two. -/
theorem of_component_ordinaryToBorelCohomology (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (u : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :
    DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
        (DirectSum.component ℂ ℕ
          (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) 2
          (ordinaryToBorelCohomology F htriv (DirectSum.of (fun k : ℕ =>
            ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type))
              2 u))) =
      ordinaryToBorelCohomology F htriv (DirectSum.of (fun k : ℕ =>
        ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 u) := by
  have gen (A : ℕ → Type) [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
      (x : DirectSum ℕ A) (w : A 2) (h : x = DirectSum.of A 2 w) :
      DirectSum.of A 2 (DirectSum.component ℂ ℕ A 2 x) = x := by
    subst h
    rw [← DirectSum.apply_eq_component, DirectSum.of_eq_same]
  exact gen (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) _ _
    (ordinaryToBorelCohomology_apply_of F htriv 2 u)

end HodgeAtoms
