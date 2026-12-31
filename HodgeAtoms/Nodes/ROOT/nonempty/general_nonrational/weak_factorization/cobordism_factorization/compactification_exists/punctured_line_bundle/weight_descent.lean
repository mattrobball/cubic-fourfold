module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Scheme
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizingComplexRestrictDiagonal

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Pull a weight-one equation for a section back along an open immersion.

Let `k : P ⟶ O` and `f : GP ⟶ GO` be open immersions, with `U` the range of `k`
and `V` the range of `f`.  Let `aO bO : GO ⟶ O`, `aP bP : GP ⟶ P` and `c : GO ⟶ G`
satisfy `f ≫ aO = aP ≫ k` and `f ≫ bO = bP ≫ k`.  If, on the preimage of `U`
under `k`, a section `h` of `O` satisfies the weight-one equation for `aP` and
`bP` with character `chi`, then the same equation holds for `aO` and `bO` on
`V`.  The proof applies `f.appLE V ⊤`, which is an isomorphism, and computes
the two sides with `appLE_comp_appLE`. -/
theorem appLE_eq_mul_of_openImmersion {P O GP GO G : Scheme.{u}}
    (k : P ⟶ O) [IsOpenImmersion k] (f : GP ⟶ GO) [IsOpenImmersion f]
    (aO bO : GO ⟶ O) (aP bP : GP ⟶ P) (c : GO ⟶ G)
    (ha : f ≫ aO = aP ≫ k) (hb : f ≫ bO = bP ≫ k)
    (U : O.Opens) (hU : k.opensRange = U) (V : GO.Opens) (hV : f.opensRange = V)
    (hVa : V ≤ aO ⁻¹ᵁ U) (hVb : V ≤ bO ⁻¹ᵁ U)
    (h : Γ(O, U)) (chi : Γ(G, ⊤)) (hk : (⊤ : P.Opens) ≤ k ⁻¹ᵁ U)
    (hw : aP.appTop (k.appLE U ⊤ hk h)
      = (f ≫ c).appTop chi * bP.appTop (k.appLE U ⊤ hk h)) :
    aO.appLE U V hVa h = c.appLE ⊤ V le_top chi * bO.appLE U V hVb h := by
  have happTop : ∀ {A B : Scheme.{u}} (b : A ⟶ B),
      b.appLE (⊤ : B.Opens) (⊤ : A.Opens) le_top = b.appTop :=
    fun b => Stacks.Smooth.appLE_top_top b
  have hV' : V = f ''ᵁ ⊤ := by
    rw [← hV]
    ext x
    simp [Scheme.Hom.opensRange]
  have hf_top : (⊤ : GP.Opens) ≤ f ⁻¹ᵁ V := by
    rw [← hV, Scheme.Hom.preimage_opensRange]
  have hfinj : Function.Injective (f.appLE V ⊤ hf_top) := by
    haveI : IsIso (f.appLE V ⊤ hf_top) :=
      Stacks.AlgebraicGeometry.Scheme.Hom.DiagonalOpen.isIso_appLE_of_image_eq f
        (V := ⊤) hV'.symm hf_top
    exact (ConcreteCategory.bijective_of_isIso (f.appLE V ⊤ hf_top)).1
  have e1 : f.appLE V ⊤ hf_top (aO.appLE U V hVa h)
      = (f ≫ aO).appLE U ⊤ (hf_top.trans (Scheme.Hom.preimage_mono f hVa)) h := by
    have hcomp := Scheme.Hom.appLE_comp_appLE f aO U V ⊤ hVa hf_top
    simpa only [CategoryTheory.comp_apply] using congrArg (fun m => m h) hcomp
  have e3 : f.appLE V ⊤ hf_top (bO.appLE U V hVb h)
      = (f ≫ bO).appLE U ⊤ (hf_top.trans (Scheme.Hom.preimage_mono f hVb)) h := by
    have hcomp := Scheme.Hom.appLE_comp_appLE f bO U V ⊤ hVb hf_top
    simpa only [CategoryTheory.comp_apply] using congrArg (fun m => m h) hcomp
  have e2 : f.appLE V ⊤ hf_top (c.appLE ⊤ V le_top chi) = (f ≫ c).appTop chi := by
    have hcomp := Scheme.Hom.appLE_comp_appLE f c ⊤ V ⊤ le_top hf_top
    have hm := congrArg (fun m => m chi) hcomp
    simp only [CategoryTheory.comp_apply, happTop] at hm
    exact hm
  have htopA : (⊤ : GP.Opens) ≤ (aP ≫ k) ⁻¹ᵁ U :=
    le_top.trans (Scheme.Hom.preimage_mono aP hk)
  have htopB : (⊤ : GP.Opens) ≤ (bP ≫ k) ⁻¹ᵁ U :=
    le_top.trans (Scheme.Hom.preimage_mono bP hk)
  have e1' : f.appLE V ⊤ hf_top (aO.appLE U V hVa h) = (aP ≫ k).appLE U ⊤ htopA h := by
    rw [e1]
    exact congrArg (fun m => m h) (Stacks.Smooth.appLE_congr ha _ htopA)
  have e3' : f.appLE V ⊤ hf_top (bO.appLE U V hVb h) = (bP ≫ k).appLE U ⊤ htopB h := by
    rw [e3]
    exact congrArg (fun m => m h) (Stacks.Smooth.appLE_congr hb _ htopB)
  have sA : (aP ≫ k).appLE U ⊤ htopA h
      = aP.appTop (k.appLE U ⊤ hk h) := by
    have hcomp := Scheme.Hom.appLE_comp_appLE aP k U ⊤ ⊤ hk le_top
    have hm := congrArg (fun m => m h) hcomp
    simp only [CategoryTheory.comp_apply, happTop] at hm
    exact hm.symm
  have sB : (bP ≫ k).appLE U ⊤ htopB h
      = bP.appTop (k.appLE U ⊤ hk h) := by
    have hcomp := Scheme.Hom.appLE_comp_appLE bP k U ⊤ ⊤ hk le_top
    have hm := congrArg (fun m => m h) hcomp
    simp only [CategoryTheory.comp_apply, happTop] at hm
    exact hm.symm
  apply hfinj
  rw [map_mul, e1', e2, e3', sA, sB]
  exact hw

end HodgeAtoms
