module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.pushforward_invariant_section_eq
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.sheaf_equalizer_app_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions.api
import Mathlib.Topology.Sheaves.Stalks

/-!
# Invariant functions over opens of a quotient
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- Let `qW : W ⟶ U` be an invariant morphism such that the functions on `U` are the invariant
functions of `W` as sheaves. Then sections of `U` over any open inject into the sections of `W`
over the preimage, and every section of `W` over the preimage on which the action and the second
projection agree comes from `U`. -/
theorem invariantFunctions_sectionwise
    {S : Scheme.{u}} (G W : Over S) [GrpObj G] [ModObj G W]
    (U : Over S) (qW : W ⟶ U)
    (hinv : (γ[G, W]).left ≫ qW.left = (snd G W).left ≫ qW.left)
    (hIso : IsIso (invariantFunctions (G := G) W.hom U.hom (inferInstanceAs (ModObj G W)) qW
      (Over.OverMorphism.ext hinv)).2.1) :
    ∀ (O : U.left.Opens), Function.Injective (qW.left.app O) ∧
      ∀ (s : Γ(W.left, qW.left ⁻¹ᵁ O)),
        ((γ[G, W]).left.app (qW.left ⁻¹ᵁ O)) s =
          ((snd G W).left.appLE (qW.left ⁻¹ᵁ O) _
            (le_of_eq (congrArg (fun h : (G ⊗ W).left ⟶ U.left => h ⁻¹ᵁ O) hinv))) s →
        ∃ t : Γ(U.left, O), (qW.left.app O) t = s := by
  intro O
  let act : ModObj G W := inferInstance
  let hinv' : act.smul ≫ qW = snd G W ≫ qW := by
    ext
    exact hinv
  -- Rebuild the parallel pair; transport `hIso` from the shared `invariantFunctions` comparison.
  let P : Scheme := (G ⊗ W).left
  let sigma : P ⟶ W.left := (ModObj.smul (M := G) (X := W)).left
  let pr : P ⟶ W.left := (snd G W).left
  let h₀ : P ⟶ U.left := pr ≫ qW.left
  have h_invariant : sigma ≫ qW.left = h₀ := hinv
  let pushedY := (TopCat.Sheaf.pushforward CommRingCat qW.left.base).obj W.left.sheaf
  let pushedP := (TopCat.Sheaf.pushforward CommRingCat qW.left.base).obj
      ((TopCat.Sheaf.pushforward CommRingCat pr.base).obj P.sheaf)
  let targetEq : (TopCat.Sheaf.pushforward CommRingCat (sigma ≫ qW.left).base).obj P.sheaf =
      pushedP :=
    congrArg (fun f : P ⟶ U.left =>
      (TopCat.Sheaf.pushforward CommRingCat f.base).obj P.sheaf) h_invariant
  let sigmaC : W.left.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat sigma.base).obj P.sheaf := ⟨sigma.c⟩
  let prC : W.left.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat pr.base).obj P.sheaf := ⟨pr.c⟩
  let a : pushedY ⟶ pushedP :=
    (TopCat.Sheaf.pushforward CommRingCat qW.left.base).map sigmaC ≫ eqToHom targetEq
  let b : pushedY ⟶ pushedP :=
    (TopCat.Sheaf.pushforward CommRingCat qW.left.base).map prC
  let canonical : U.left.sheaf ⟶ pushedY := ObjectProperty.homMk qW.left.c
  have hcanonEq : canonical ≫ a = canonical ≫ b := by
    have hc (f g : P ⟶ U.left) (he : f = g) :
        (ObjectProperty.homMk f.c : U.left.sheaf ⟶
          (TopCat.Sheaf.pushforward CommRingCat f.base).obj P.sheaf) ≫
          eqToHom (congrArg (fun k : P ⟶ U.left =>
            (TopCat.Sheaf.pushforward CommRingCat k.base).obj P.sheaf) he) =
          ObjectProperty.homMk g.c := by
      subst g
      exact Category.comp_id _
    change ObjectProperty.homMk (sigma ≫ qW.left).c ≫ eqToHom targetEq =
      (ObjectProperty.homMk h₀.c : U.left.sheaf ⟶ pushedP)
    exact hc (sigma ≫ qW.left) h₀ h_invariant
  let comparison := Limits.equalizer.lift canonical hcanonEq
  have hI : IsIso comparison := by
    have := (invariantFunctions_snd_fst_isIso W.hom U.hom act qW hinv').mp hIso
    convert this
    · rfl
    · rfl
  refine ⟨?_, ?_⟩
  · -- injectivity of the pullback on sections: the comparison to the invariant sheaf is an
    -- isomorphism, the inclusion of the equalizer is mono, hence the canonical sheaf map
    -- `qW.left.c` is mono, hence injective on every stalk, hence injective on sections.
    intro t t' hsec
    have hlift : comparison ≫ Limits.equalizer.ι a b = canonical :=
      Limits.equalizer.lift_ι canonical hcanonEq
    haveI hmonoι : Mono (Limits.equalizer.ι a b) := inferInstance
    haveI hmonoC : Mono comparison := inferInstance
    have hmonoGF : Mono (comparison ≫ Limits.equalizer.ι a b) := mono_comp _ _
    haveI hmonoCan : Mono canonical := hlift ▸ hmonoGF
    have hstalk : ∀ x : U.left,
        Function.Injective ((TopCat.Presheaf.stalkFunctor CommRingCat x).map canonical.hom) := by
      intro x
      haveI hmono' : Mono ((TopCat.Presheaf.stalkFunctor CommRingCat x).map canonical.hom) :=
        TopCat.Presheaf.stalk_mono_of_mono canonical x
      exact ConcreteCategory.injective_of_mono_of_preservesPullback _
    exact TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective canonical.hom O
      (fun x _ => hstalk x) hsec
  · intro s hs
    -- An invariant section comes from the target. First the transport child shows that `s` has
    -- equal images under `a` and `b`; the equalizer child builds a preimage in the equalizer; the
    -- comparison iso carries it back to a section of the target.
    have haeq : (a.hom.app (op O)) (show pushedY.obj.obj (op O) from s) =
        (b.hom.app (op O)) (show pushedY.obj.obj (op O) from s) :=
      pushforward_invariant_section_eq qW.left sigma pr h_invariant O s hs
    have hEx : ∃ u : (Limits.equalizer a b).obj.obj (op O),
        (Limits.equalizer.ι a b).hom.app (op O) u =
          (show pushedY.obj.obj (op O) from s) := by
      have h := @sheaf_equalizer_app_surjective U.left.toPresheafedSpace pushedY pushedP a b
        (op O) (show pushedY.obj.obj (op O) from s) haeq
      exact h
    obtain ⟨u, hu⟩ := hEx
    refine ⟨(inv comparison).hom.app (op O) u, ?_⟩
    have hcomp : comparison ≫ Limits.equalizer.ι a b = canonical :=
      Limits.equalizer.lift_ι canonical hcanonEq
    have hinv_app : (comparison.hom.app (op O)) ((inv comparison).hom.app (op O) u) = u := by
      have h1 : ((inv comparison).hom.app (op O)) ≫ (comparison.hom.app (op O)) = 𝟙 _ := by
        simpa using (CategoryTheory.Iso.inv_hom_id_app (asIso comparison) (op O))
      have h2 : (((inv comparison).hom.app (op O)) ≫ (comparison.hom.app (op O))).hom u = u := by
        rw [h1]; rfl
      exact h2
    -- `qW.left.app O = canonical.hom.app O = (comparison ≫ ι).hom.app O`.
    have hqc : (qW.left.app O) = ((comparison ≫ Limits.equalizer.ι a b).hom.app (op O)) := by
      rw [hcomp]; rfl
    rw [hqc, TopCat.Sheaf.comp_app]
    -- `(f ≫ g).hom = g.hom.comp f.hom` in `CommRingCat`.
    change ((comparison.hom.app (op O) ≫ (Limits.equalizer.ι a b).hom.app (op O)).hom)
        (((inv comparison).hom.app (op O)).hom u) = s
    rw [CommRingCat.comp_apply]
    simp only [RingHom.comp_apply]
    rw [hinv_app]
    exact hu

end HodgeAtoms
