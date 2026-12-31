module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.h1_pieces

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeAtoms.Stack

/-- On global sections, the canonical map `a_* O_X → (i ≫ a)_* O_Z` of a closed immersion
`i` over a morphism `a` is the map induced by `i` on global functions. -/
theorem pushforwardStructureSheafModuleToComp_appTop
    {Z X P : Scheme.{u}} (i : Z ⟶ X) (a : X ⟶ P) (x : Γ(X, ⊤)) :
    (Stacks.AlgebraicGeometry.pushforwardStructureSheafModuleToComp i a).app (⊤ : P.Opens) x =
      i.appTop x := by
  classical
  let F := AlgebraicGeometry.Scheme.Modules.toPresheaf P
  let G := forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
  have hkey : (F.map (Stacks.AlgebraicGeometry.pushforwardStructureSheafModuleToComp i a)).app
      (Opposite.op (⊤ : P.Opens)) =
      G.map (i.app (a ⁻¹ᵁ (⊤ : P.Opens))) := by
    change ((AlgebraicGeometry.Scheme.Modules.pushforward a).map
        (Stacks.AlgebraicGeometry.Scheme.Hom.structureSheafModuleMap i)).app
          (⊤ : P.Opens) ≫
      ((AlgebraicGeometry.Scheme.Modules.pushforwardComp i a).hom.app _).app
        (⊤ : P.Opens) = _
    have hSM : ∀ {X' P' : Scheme.{u}} (f : X' ⟶ P') (V : P'.Opens),
        (Stacks.AlgebraicGeometry.Scheme.Hom.structureSheafModuleMap f).app V =
          (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).map (f.app V) := by
      intro X' P' f V
      ext y
      rfl
    simp only [AlgebraicGeometry.Scheme.Modules.pushforwardComp_hom_app_app,
      AlgebraicGeometry.Scheme.Modules.pushforward_map_app, hSM]
    rfl
  have hx := congrArg (fun f => f x) hkey
  change ((Stacks.AlgebraicGeometry.pushforwardStructureSheafModuleToComp i a).app
      (⊤ : P.Opens)) x = i.appTop x
  exact hx

/-- For equal morphisms `f = g : Z → P`, the induced isomorphism of pushforwards of the
structure sheaf acts as the identity on global sections. -/
theorem pushforwardCongr_structureSheafModule_appTop
    {Z P : Scheme.{u}} {f g : Z ⟶ P} (hfg : f = g) (z : Γ(Z, ⊤)) :
    ((AlgebraicGeometry.Scheme.Modules.pushforwardCongr hfg).hom.app
      (Stacks.AlgebraicGeometry.Scheme.structureSheafModule Z)).app
        (⊤ : P.Opens) z = z := by
  subst hfg
  have hhom : (AlgebraicGeometry.Scheme.Modules.pushforwardCongr (rfl : f = f)).hom = 𝟙 _ := by
    ext : 3
    simp
  rw [hhom]
  rfl

/-- The vanishing of `H¹` of the structure sheaf on a pushout of two closed immersions over
a field, assuming the two factors and the common piece have the stated `H¹` and section
conditions. -/
theorem h1Pushout_B3 {K : Type u} [Field K] {Z X Y P : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ Y}
    {a : X ⟶ P} {b : Y ⟶ P} [IsClosedImmersion i] [IsClosedImmersion j]
    (h : IsPushout i j a b) (p : P ⟶ Spec (.of K))
    (hX : Subsingleton (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    (hY : Subsingleton (Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1))
    (hZ : ∀ c : Γ(Z, ⊤), ∃ (x : Γ(X, ⊤)) (y : Γ(Y, ⊤)), i.appTop x = c + j.appTop y) :
    Subsingleton (Cohomology (SheafOfModules.unit P.ringCatSheaf) 1) := by
  classical
  let Q := pushout i j
  let pQ : Q ⟶ Spec (.of K) := h.isoPushout.inv ≫ p
  letI : Q.Over (Spec (.of K)) := ⟨pQ⟩
  letI : X.Over (Spec (.of K)) := ⟨pushout.inl i j ≫ pQ⟩
  letI : Y.Over (Spec (.of K)) := ⟨pushout.inr i j ≫ pQ⟩
  haveI : (pushout.inl i j).IsOver (Spec (.of K)) := ⟨rfl⟩
  haveI : (pushout.inr i j).IsOver (Spec (.of K)) := ⟨rfl⟩
  let A : Q.Modules :=
    Stacks.AlgebraicGeometry.Scheme.Hom.pushforwardStructureSheafModule (pushout.inl i j)
  let B : Q.Modules :=
    Stacks.AlgebraicGeometry.Scheme.Hom.pushforwardStructureSheafModule (pushout.inr i j)
  let MX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let MY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  have hA : Subsingleton (Cohomology A 1) := by
    let eA : Cohomology A 1 ≃ₗ[K] Cohomology MX 1 :=
      AlgebraicGeometry.Scheme.Hom.cohomologyPushforwardBaseLinearEquiv
        (pushout.inl i j) K MX 1
    refine ⟨fun x y => ?_⟩
    apply eA.injective
    exact hX.allEq _ _
  have hB : Subsingleton (Cohomology B 1) := by
    let eB : Cohomology B 1 ≃ₗ[K] Cohomology MY 1 :=
      AlgebraicGeometry.Scheme.Hom.cohomologyPushforwardBaseLinearEquiv
        (pushout.inr i j) K MY 1
    refine ⟨fun x y => ?_⟩
    apply eB.injective
    exact hY.allEq _ _
  let T : ShortComplex Q.Modules :=
    ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) (biprod.snd : A ⊞ B ⟶ B) biprod.inl_snd
  have hT : T.ShortExact :=
    ShortComplex.Splitting.shortExact (S := T)
      { r := (biprod.fst : A ⊞ B ⟶ A)
        s := (biprod.inr : B ⟶ A ⊞ B)
        f_r := biprod.inl_fst
        s_g := biprod.inr_snd
        id := biprod.total }
  have hM2 : Subsingleton (Cohomology (A ⊞ B) 1) :=
    TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_X₂
      (S := T) hT 1 hA hB
  obtain ⟨zero, hS⟩ := Stacks.AlgebraicGeometry.pushout_structureSheafModule_shortExact i j
  let S : ShortComplex Q.Modules :=
    ShortComplex.mk (Stacks.AlgebraicGeometry.pushoutStructureSheafModuleToBiprod i j)
      (Stacks.AlgebraicGeometry.pushoutBiprodToIntersection i j) zero
  have hS' : S.ShortExact := hS
  let gpart : B ⟶ S.X₃ :=
    Stacks.AlgebraicGeometry.pushforwardStructureSheafModuleToComp j (pushout.inr i j) ≫
      (AlgebraicGeometry.Scheme.Modules.pushforwardCongr
        (pushout.condition (f := i) (g := j)).symm).hom.app
          (Stacks.AlgebraicGeometry.Scheme.structureSheafModule Z)
  have h1 : (biprod.inl : A ⟶ A ⊞ B) ≫ S.g =
      Stacks.AlgebraicGeometry.pushforwardStructureSheafModuleToComp i (pushout.inl i j) := by
    change (biprod.inl : A ⟶ A ⊞ B) ≫
      Stacks.AlgebraicGeometry.pushoutBiprodToIntersection i j =
        Stacks.AlgebraicGeometry.pushforwardStructureSheafModuleToComp i (pushout.inl i j)
    exact biprod.inl_desc _ _
  have h2 : (biprod.inr : B ⟶ A ⊞ B) ≫ S.g = -gpart := by
    change (biprod.inr : B ⟶ A ⊞ B) ≫
      Stacks.AlgebraicGeometry.pushoutBiprodToIntersection i j = -gpart
    exact biprod.inr_desc _ _
  have hsec : ∀ (x : Γ(X, ⊤)) (y : Γ(Y, ⊤)),
      S.g.app (⊤ : Q.Opens)
        ((biprod.inl : A ⟶ A ⊞ B).app (⊤ : Q.Opens) x +
          (biprod.inr : B ⟶ A ⊞ B).app (⊤ : Q.Opens) y) =
        i.appTop x - j.appTop y := by
    intro x y
    have hleft : S.g.app (⊤ : Q.Opens)
        ((biprod.inl : A ⟶ A ⊞ B).app (⊤ : Q.Opens) x) = i.appTop x := by
      have hcomp := congrArg (fun φ : A ⟶ S.X₃ => (φ.app (⊤ : Q.Opens)) x) h1
      rw [AlgebraicGeometry.Scheme.Modules.Hom.comp_app] at hcomp
      erw [CategoryTheory.ConcreteCategory.comp_apply] at hcomp
      exact hcomp.trans
        (pushforwardStructureSheafModuleToComp_appTop i (pushout.inl i j) x)
    have hgpart : gpart.app (⊤ : Q.Opens) y = j.appTop y := by
      change (Stacks.AlgebraicGeometry.pushforwardStructureSheafModuleToComp j
          (pushout.inr i j) ≫
        (AlgebraicGeometry.Scheme.Modules.pushforwardCongr
          (pushout.condition (f := i) (g := j)).symm).hom.app
            (Stacks.AlgebraicGeometry.Scheme.structureSheafModule Z)).app
              (⊤ : Q.Opens) y = j.appTop y
      rw [AlgebraicGeometry.Scheme.Modules.Hom.comp_app]
      erw [CategoryTheory.ConcreteCategory.comp_apply]
      rw [pushforwardStructureSheafModuleToComp_appTop j (pushout.inr i j) y]
      exact pushforwardCongr_structureSheafModule_appTop
        (pushout.condition (f := i) (g := j)).symm (j.appTop y)
    have hright : S.g.app (⊤ : Q.Opens)
        ((biprod.inr : B ⟶ A ⊞ B).app (⊤ : Q.Opens) y) = -(j.appTop y) := by
      have hcomp := congrArg (fun φ : B ⟶ S.X₃ => (φ.app (⊤ : Q.Opens)) y) h2
      rw [AlgebraicGeometry.Scheme.Modules.Hom.comp_app] at hcomp
      erw [CategoryTheory.ConcreteCategory.comp_apply] at hcomp
      have hneg : ((-gpart).app (⊤ : Q.Opens)) y =
          -(gpart.app (⊤ : Q.Opens) y) := by
        rw [neg_eq_zero_sub]
        rw [AlgebraicGeometry.Scheme.Modules.Hom.sub_app]
        simp
        rfl
      rw [hcomp, hneg, hgpart]
      rfl
    have hadd : S.g.app (⊤ : Q.Opens)
        ((biprod.inl : A ⟶ A ⊞ B).app (⊤ : Q.Opens) x +
          (biprod.inr : B ⟶ A ⊞ B).app (⊤ : Q.Opens) y) =
        S.g.app (⊤ : Q.Opens) ((biprod.inl : A ⟶ A ⊞ B).app (⊤ : Q.Opens) x) +
          S.g.app (⊤ : Q.Opens) ((biprod.inr : B ⟶ A ⊞ B).app (⊤ : Q.Opens) y) := by
      rw [map_add]
    rw [hadd, hleft, hright, sub_eq_add_neg]
    rfl
  have hsurj : Function.Surjective (cohomologyMap S.g 0) := by
    intro w
    let c : Γ(Z, ⊤) := cohomologyZeroEquiv S.X₃ w
    obtain ⟨x, y, hxy⟩ := hZ c
    let sec : Γ(S.X₂, ⊤) :=
      (biprod.inl : A ⟶ A ⊞ B).app (⊤ : Q.Opens) x +
        (biprod.inr : B ⟶ A ⊞ B).app (⊤ : Q.Opens) y
    have hsec_eq : S.g.app (⊤ : Q.Opens) sec = c := by
      change S.g.app (⊤ : Q.Opens)
        ((biprod.inl : A ⟶ A ⊞ B).app (⊤ : Q.Opens) x +
          (biprod.inr : B ⟶ A ⊞ B).app (⊤ : Q.Opens) y) = c
      rw [hsec x y, hxy, add_sub_cancel_right]
    refine ⟨(cohomologyZeroEquiv S.X₂).symm sec, ?_⟩
    apply (cohomologyZeroEquiv S.X₃).injective
    rw [cohomologyZeroEquiv_cohomologyMap]
    change S.g.app (⊤ : Q.Opens) (cohomologyZeroEquiv S.X₂
      ((cohomologyZeroEquiv S.X₂).symm sec)) = cohomologyZeroEquiv S.X₃ w
    rw [(cohomologyZeroEquiv S.X₂).apply_symm_apply sec]
    exact hsec_eq.trans rfl
  have hQ : Subsingleton (Cohomology S.X₁ 1) := by
    have hv : ∀ v : Cohomology S.X₁ 1, v = 0 := by
      intro v
      have himg : cohomologyMap S.f 1 v = 0 := hM2.allEq _ _
      obtain ⟨w, hw⟩ :=
        (TauCeti.AlgebraicGeometry.Scheme.Modules.exact_cohomologyδ_cohomologyMap
          (S := S) hS' 0 1 rfl v).mp himg
      obtain ⟨z, hz⟩ := hsurj w
      have hδw : cohomologyδ hS' 0 1 rfl w = 0 :=
        (TauCeti.AlgebraicGeometry.Scheme.Modules.exact_cohomologyMap_cohomologyδ
          (S := S) hS' 0 1 rfl w).mpr ⟨z, hz⟩
      rw [← hw, hδw]
    exact ⟨fun v v' => by rw [hv v, hv v']⟩
  exact h1Pieces_B1 h.isoPushout.inv p hQ

end HodgeAtoms.Stack
