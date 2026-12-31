module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.AlgebraicGeometry.Modules.CocycleTwistPushforward
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic
import TauCeti.AlgebraicGeometry.Modules.Unit

public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HodgeAtoms

/-- Pulling back the components of a section of a cocycle-twisted pushed-forward structure
sheaf gives components satisfying the pulled-back cocycle transition law. -/
@[blueprint "projective_function_section_compat"]
theorem projectiveFunctionSectionCompat
    {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y) {ι : Type}
    (U : ι → Y.Opens) (V : ι → X.Opens)
    (hV : ∀ j, V j = f ⁻¹ᵁ U j)
    (c : Scheme.Modules.Cocycle U) (d : Scheme.Modules.Cocycle V)
    (h : Scheme.Modules.Cocycle.IsPullback f (fun j : ι => j) (fun j => (hV j).le) c d)
    (s : Γ(Scheme.Modules.twist
      ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)) c, ⊤)) :
    let comp : ∀ j, Γ(SheafOfModules.unit X.ringCatSheaf, ⊤ ⊓ V j) :=
      fun j => by
        simpa [hV j] using
          (Scheme.Modules.pushforward_obj_obj (f := f)
            (M := SheafOfModules.unit X.ringCatSheaf) (U := U j) ▸
            (top_inf_eq (U j) ▸
              Scheme.Modules.twistComp (X := Y) (ι := ι)
                (F := (Scheme.Modules.pushforward f).obj
                  (SheafOfModules.unit X.ringCatSheaf))
                (U := U) (c := c) (V := ⊤) s j))
    ∀ j k,
      TopCat.Presheaf.restrictOpen (comp j) (⊤ ⊓ (V j ⊓ V k)) (by order) =
        TopCat.Presheaf.restrictOpen (d.g j k) (⊤ ⊓ (V j ⊓ V k)) (by order) •
          (show Γ(X, ⊤ ⊓ (V j ⊓ V k)) from
            TopCat.Presheaf.restrictOpen (comp k) (⊤ ⊓ (V j ⊓ V k)) (by order)) := by
  have hV_eq : V = fun j => f ⁻¹ᵁ U j := funext hV
  subst V
  intro comp j k
  let M : X.Modules := AlgebraicGeometry.Scheme.Modules.unit X
  -- Compare restrictions before and after changing the source and overlap opens.
  have restrict_transport {A A' T T' : X.Opens} (eA : A = A') (eT : T = T')
      (hTA : T ≤ A) (hTA' : T' ≤ A') (x : Γ(M, A)) :
      cast (congrArg (fun O : X.Opens => (Γ(M, O) : Type _)) eT)
          (TopCat.Presheaf.restrictOpen x T hTA) =
        TopCat.Presheaf.restrictOpen
          (cast (congrArg (fun O : X.Opens => (Γ(M, O) : Type _)) eA) x) T' hTA' := by
    subst A'
    subst T'
    rfl
  have hres {A B : Y.Opens} (hAB : A ≤ B)
      (x : Γ((Scheme.Modules.pushforward f).obj
        (AlgebraicGeometry.Scheme.Modules.unit X), B)) :
      HEq
        (Scheme.Modules.pushforward_obj_obj (f := f)
          (M := AlgebraicGeometry.Scheme.Modules.unit X) (U := A) ▸
            TopCat.Presheaf.restrictOpen x A hAB)
        (TopCat.Presheaf.restrictOpen
          (Scheme.Modules.pushforward_obj_obj (f := f)
            (M := AlgebraicGeometry.Scheme.Modules.unit X) (U := B) ▸ x)
          (f ⁻¹ᵁ A) (f.preimage_mono hAB)) := by
    change ((((Scheme.Modules.pushforward f).obj
        (AlgebraicGeometry.Scheme.Modules.unit X)).presheaf.map (homOfLE hAB).op) x)
      ≍ ((AlgebraicGeometry.Scheme.Modules.unit X).presheaf.map
        ((Opens.map f.base).map (homOfLE hAB)).op
        (Scheme.Modules.pushforward_obj_obj (f := f)
          (M := AlgebraicGeometry.Scheme.Modules.unit X) (U := B) ▸ x))
    rw [Scheme.Modules.pushforward_obj_presheaf_map]
    exact HEq.rfl
  let W : Y.Opens := ⊤ ⊓ (U j ⊓ U k)
  let T : X.Opens := ⊤ ⊓ ((f ⁻¹ᵁ U j) ⊓ (f ⁻¹ᵁ U k))
  have eT : f ⁻¹ᵁ W = T := by simp only [W, T, f.preimage_inf, f.preimage_top]
  have eA (i : ι) : f ⁻¹ᵁ (⊤ ⊓ U i) = ⊤ ⊓ (f ⁻¹ᵁ U i) := by
    simp only [f.preimage_inf, f.preimage_top]
  let t (i : ι) : Γ((Scheme.Modules.pushforward f).obj M, ⊤ ⊓ U i) :=
    Scheme.Modules.twistComp (c := c) s i
  let x (i : ι) : Γ(M, f ⁻¹ᵁ (⊤ ⊓ U i)) :=
    Scheme.Modules.pushforward_obj_obj (f := f) (M := M) (U := ⊤ ⊓ U i) ▸ t i
  have hcomp_cast (i : ι) :
      cast (congrArg (fun O : X.Opens => (Γ(M, O) : Type _)) (eA i)) (x i) =
        comp i := by
    apply eq_of_heq
    dsimp only [x, t, comp]
    simp only [cast_heq_iff_heq, heq_eqRec_iff, Eq.mpr]
    rfl
  have hcomponent (i : ι) (hi : W ≤ ⊤ ⊓ U i) (hi' : T ≤ ⊤ ⊓ (f ⁻¹ᵁ U i)) :
      (show Γ(M, T) from TopCat.Presheaf.restrictOpen (t i) W hi) =
        TopCat.Presheaf.restrictOpen (comp i) T hi' := by
    have hnative : (show Γ(M, T) from TopCat.Presheaf.restrictOpen (t i) W hi) =
        TopCat.Presheaf.restrictOpen (x i) (f ⁻¹ᵁ W) (f.preimage_mono hi) :=
      eq_of_heq (hres hi (t i))
    have htransport := restrict_transport (eA i) eT (f.preimage_mono hi) hi' (x i)
    rw [hcomp_cast i] at htransport
    exact hnative.trans htransport
  -- Pulling back the restricted transition function gives the transition on T.
  have hscalar :
      f.app W (TopCat.Presheaf.restrictOpen (c.g j k) W inf_le_right) =
        TopCat.Presheaf.restrictOpen (d.g j k) T inf_le_right := by
    rw [f.app_eq_appLE, Scheme.Modules.appLE_res]
    exact h j k T inf_le_right
  have hcomp := Scheme.Modules.twistComp_compat (X := Y) (ι := ι)
    (F := (Scheme.Modules.pushforward f).obj M) (U := U) (c := c) (V := ⊤) s j k
  rw [TauCeti.AlgebraicGeometry.pushforward_obj_smul] at hcomp
  change TopCat.Presheaf.restrictOpen (comp j) T _ =
    TopCat.Presheaf.restrictOpen (d.g j k) T inf_le_right •
      (show Γ(M, T) from TopCat.Presheaf.restrictOpen (comp k) T _)
  rw [← hcomponent j (by dsimp only [W]; order) (by dsimp only [T]; order),
    ← hcomponent k (by dsimp only [W]; order) (by dsimp only [T]; order), ← hscalar]
  exact hcomp

end HodgeAtoms
