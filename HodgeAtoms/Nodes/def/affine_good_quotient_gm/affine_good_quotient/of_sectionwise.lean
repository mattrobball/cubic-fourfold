module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.CategoryTheory.ConcreteCategory.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions.api

public section

open CategoryTheory Opposite Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- An affine surjective invariant morphism that identifies invariant sections is an
affine good quotient. The affine hypothesis supplies the affine part of the predicate
and the surjectivity hypothesis supplies the surjective part; the remaining comparison
isomorphism is the converse of `affineGoodQuotient_sectionwise`. -/
@[blueprint "def.affine_good_quotient_gm.affine_good_quotient.of_sectionwise"]
theorem affineGoodQuotient_of_sectionwise
    {S : Scheme.{u}} (G W : Over S) [GrpObj G] [ModObj G W]
    (U : Over S) (qW : W ⟶ U)
    (hinv : (γ[G, W]).left ≫ qW.left = (snd G W).left ≫ qW.left)
    (hAff : IsAffineHom qW.left) (hSurj : Surjective qW.left)
    (hInv : ∀ (O : U.left.Opens), Function.Injective (qW.left.app O) ∧
      ∀ (s : Γ(W.left, qW.left ⁻¹ᵁ O)),
        ((γ[G, W]).left.app (qW.left ⁻¹ᵁ O)) s =
          ((snd G W).left.appLE (qW.left ⁻¹ᵁ O) _
            (le_of_eq (congrArg (fun h : (G ⊗ W).left ⟶ U.left => h ⁻¹ᵁ O) hinv))) s →
        ∃ t : Γ(U.left, O), (qW.left.app O) t = s) :
    affineGoodQuotient G W U inferInstance qW (by
      ext
      exact hinv) := by
  refine ⟨hAff, hSurj, ?_⟩
  let P : Scheme := (G ⊗ W).left
  let sigma : P ⟶ W.left := (ModObj.smul (M := G) (X := W)).left
  let pr : P ⟶ W.left := (snd G W).left
  let h : P ⟶ U.left := pr ≫ qW.left
  let h_invariant : sigma ≫ qW.left = h :=
    congrArg Over.Hom.left
      (show (ModObj.smul (M := G) (X := W)) ≫ qW = snd G W ≫ qW by
        ext
        exact hinv)
  let pushedY := (TopCat.Sheaf.pushforward CommRingCat qW.left.base).obj W.left.sheaf
  let pushedP := (TopCat.Sheaf.pushforward CommRingCat h.base).obj P.sheaf
  let pushedSigma := (TopCat.Sheaf.pushforward CommRingCat sigma.base).obj P.sheaf
  let sigmaC : W.left.sheaf ⟶ pushedSigma := ⟨sigma.c⟩
  let prC : W.left.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat pr.base).obj P.sheaf := ⟨pr.c⟩
  let targetEq :
      (TopCat.Sheaf.pushforward CommRingCat (sigma ≫ qW.left).base).obj P.sheaf = pushedP :=
    congrArg (fun f : P ⟶ U.left =>
      (TopCat.Sheaf.pushforward CommRingCat f.base).obj P.sheaf) h_invariant
  let a : pushedY ⟶ pushedP :=
    (TopCat.Sheaf.pushforward CommRingCat qW.left.base).map sigmaC ≫ eqToHom targetEq
  let b : pushedY ⟶ pushedP :=
    (TopCat.Sheaf.pushforward CommRingCat qW.left.base).map prC
  let canonical : U.left.sheaf ⟶ pushedY := ObjectProperty.homMk qW.left.c
  let canonical_eq : canonical ≫ a = canonical ≫ b := by
    have hc (f g : P ⟶ U.left) (he : f = g) :
        (ObjectProperty.homMk f.c : U.left.sheaf ⟶
          (TopCat.Sheaf.pushforward CommRingCat f.base).obj P.sheaf) ≫
          eqToHom (congrArg (fun k : P ⟶ U.left =>
            (TopCat.Sheaf.pushforward CommRingCat k.base).obj P.sheaf) he) =
          ObjectProperty.homMk g.c := by
      subst g
      exact Category.comp_id _
    change ObjectProperty.homMk (sigma ≫ qW.left).c ≫ eqToHom targetEq =
      (ObjectProperty.homMk h.c : U.left.sheaf ⟶ pushedP)
    exact hc (sigma ≫ qW.left) h h_invariant
  let comparison := equalizer.lift canonical canonical_eq
  have hComparisonIso : IsIso comparison := by
    suffices IsIso ((TopCat.Sheaf.forget CommRingCat U.left).map comparison) by
      exact isIso_of_fully_faithful (TopCat.Sheaf.forget CommRingCat U.left) comparison
    rw [NatTrans.isIso_iff_isIso_app]
    intro O
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨?_, ?_⟩
    · -- Injectivity: `comparison ≫ ι = canonical`, `canonical` is `qW.c`, and `hInv.1`.
      intro t t' h
      have hcomp : comparison ≫ Limits.equalizer.ι a b = canonical :=
        Limits.equalizer.lift_ι canonical canonical_eq
      have h' : ⇑(qW.left.app O.unop) t = ⇑(qW.left.app O.unop) t' := by
        have h1 : ⇑((comparison ≫ Limits.equalizer.ι a b).hom.app O) t =
            ⇑((comparison ≫ Limits.equalizer.ι a b).hom.app O) t' := by
          rw [TopCat.Sheaf.comp_app]
          exact congrArg ⇑((Limits.equalizer.ι a b).hom.app O) h
        rw [hcomp] at h1
        exact h1
      exact (hInv O.unop).1 h'
    · -- Surjectivity: an equalizer section `y` has underlying section `s := ι y`;
      -- its invariance comes from `a s = b s`, so `hInv.2` gives a preimage in `U`.
      intro y
      set s := ⇑((Limits.equalizer.ι a b).hom.app O) y with hs_def
      have he : (Limits.equalizer.ι a b) ≫ a = Limits.equalizer.ι a b ≫ b :=
        Limits.equalizer.condition a b
      have hsab : ⇑(a.hom.app O) s = ⇑(b.hom.app O) s := by
        have h1 : ⇑(((Limits.equalizer.ι a b) ≫ a).hom.app O) y =
            ⇑(((Limits.equalizer.ι a b) ≫ b).hom.app O) y := by rw [he]
        rw [TopCat.Sheaf.comp_app, TopCat.Sheaf.comp_app] at h1
        exact h1
      -- `s`, as a section of `W` over `q ⁻¹ O.unop`, satisfies the action invariance.
      have hs' : ((γ[G, W]).left.app (qW.left ⁻¹ᵁ O.unop))
            (show Γ(W.left, qW.left ⁻¹ᵁ O.unop) from s) =
          ((snd G W).left.appLE (qW.left ⁻¹ᵁ O.unop) _
            (le_of_eq (congrArg (fun h : (G ⊗ W).left ⟶ U.left => h ⁻¹ᵁ O.unop) hinv)))
            (show Γ(W.left, qW.left ⁻¹ᵁ O.unop) from s) := by
        have hσ : ⇑(((TopCat.Sheaf.pushforward CommRingCat qW.left.base).map sigmaC).hom.app O)
            (show pushedY.obj.obj O from s) =
          sigma.app (qW.left ⁻¹ᵁ O.unop) (show Γ(W.left, qW.left ⁻¹ᵁ O.unop) from s) := rfl
        have hπ : ⇑(((TopCat.Sheaf.pushforward CommRingCat qW.left.base).map prC).hom.app O)
            (show pushedY.obj.obj O from s) =
          pr.app (qW.left ⁻¹ᵁ O.unop) (show Γ(W.left, qW.left ⁻¹ᵁ O.unop) from s) := rfl
        have hs0 : ⇑(a.hom.app O) s = ⇑(b.hom.app O) s := hsab
        rw [show a = (TopCat.Sheaf.pushforward CommRingCat qW.left.base).map sigmaC ≫
            eqToHom targetEq from rfl,
          show b = (TopCat.Sheaf.pushforward CommRingCat qW.left.base).map prC from rfl] at hs0
        change ⇑((eqToHom targetEq).hom.app O)
            (⇑(((TopCat.Sheaf.pushforward CommRingCat qW.left.base).map sigmaC).hom.app O)
              (show pushedY.obj.obj O from s)) =
          ⇑(((TopCat.Sheaf.pushforward CommRingCat qW.left.base).map prC).hom.app O)
            (show pushedY.obj.obj O from s) at hs0
        rw [hσ, hπ] at hs0
        have key : ((eqToHom targetEq).hom.app O) =
            eqToHom (congrArg (fun S => S.obj.obj O) targetEq) := by
          have h := CategoryTheory.eqToHom_map
            (F := (CategoryTheory.sheafSections _ CommRingCat).obj O) targetEq
          simpa using h
        rw [key] at hs0
        show sigma.app (qW.left ⁻¹ᵁ O.unop) (show Γ(W.left, qW.left ⁻¹ᵁ O.unop) from s) = _
        have he := congrArg (fun h : (G ⊗ W).left ⟶ U.left => h ⁻¹ᵁ O.unop) hinv
        have e := le_of_eq he
        have hgoal : ((snd G W).left.appLE (qW.left ⁻¹ᵁ O.unop) _ e) (show Γ(W.left, qW.left ⁻¹ᵁ O.unop) from s) =
            (P.presheaf.map (homOfLE e).op)
              ((snd G W).left.app (qW.left ⁻¹ᵁ O.unop) (show Γ(W.left, qW.left ⁻¹ᵁ O.unop) from s)) := by
          rfl
        rw [hgoal, ← hs0]
        have hmapU : P.presheaf.map (homOfLE e).op =
            eqToHom (congrArg P.presheaf.obj (congrArg Opposite.op he.symm)) := by
          have hsub : (homOfLE e : _ ⟶ _) = eqToHom he := Subsingleton.elim _ _
          rw [hsub]
          simp only [CategoryTheory.eqToHom_op]
          simpa using CategoryTheory.eqToHom_map (F := P.presheaf)
            (congrArg Opposite.op he.symm)
        rw [hmapU]
        have h1 : sigma.app (qW.left ⁻¹ᵁ O.unop) (show Γ(W.left, qW.left ⁻¹ᵁ O.unop) from s) ≍
            eqToHom (congrArg (fun S => S.obj.obj O) targetEq) (sigma.app (qW.left ⁻¹ᵁ O.unop) (show Γ(W.left, qW.left ⁻¹ᵁ O.unop) from s)) :=
          (TauCeti.eqToHom_apply_heq _ _).symm
        have h2 : eqToHom (congrArg (fun S => S.obj.obj O) targetEq) (sigma.app (qW.left ⁻¹ᵁ O.unop) (show Γ(W.left, qW.left ⁻¹ᵁ O.unop) from s)) ≍
            eqToHom (congrArg P.presheaf.obj (congrArg Opposite.op he.symm))
              (eqToHom (congrArg (fun S => S.obj.obj O) targetEq)
                (sigma.app (qW.left ⁻¹ᵁ O.unop) (show Γ(W.left, qW.left ⁻¹ᵁ O.unop) from s))) :=
          (TauCeti.eqToHom_apply_heq _ _).symm
        exact eq_of_heq (h1.trans h2)
      obtain ⟨t, ht⟩ := (hInv O.unop).2 (show Γ(W.left, qW.left ⁻¹ᵁ O.unop) from s) hs'
      have hcomp : comparison ≫ Limits.equalizer.ι a b = canonical :=
        Limits.equalizer.lift_ι canonical canonical_eq
      have hιinj : Function.Injective ⇑((Limits.equalizer.ι a b).hom.app O) := by
        have hstalkι : ∀ x : U.left, Function.Injective
            ((TopCat.Presheaf.stalkFunctor CommRingCat x).map (Limits.equalizer.ι a b).hom) := by
          intro x
          haveI := TopCat.Presheaf.stalk_mono_of_mono (Limits.equalizer.ι a b) x
          exact ConcreteCategory.injective_of_mono_of_preservesPullback _
        exact TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective
          (Limits.equalizer.ι a b).hom O.unop (fun x _ => hstalkι x)
      refine ⟨t, ?_⟩
      have hι : ⇑((Limits.equalizer.ι a b).hom.app O)
            (⇑(((TopCat.Sheaf.forget CommRingCat U.left).map comparison).app O) t) =
          ⇑((Limits.equalizer.ι a b).hom.app O) y := by
        have h5 : ⇑((comparison ≫ Limits.equalizer.ι a b).hom.app O) t = s := by
          rw [hcomp]
          exact ht
        have h6 : ⇑((comparison ≫ Limits.equalizer.ι a b).hom.app O) t =
            ⇑((Limits.equalizer.ι a b).hom.app O) (⇑(comparison.hom.app O) t) := by
          rw [TopCat.Sheaf.comp_app]
          exact CategoryTheory.comp_apply _ _ t
        have h7 : ⇑((Limits.equalizer.ι a b).hom.app O) (⇑(comparison.hom.app O) t) = s :=
          h6 ▸ h5
        rw [hs_def] at h7
        exact h7
      exact hιinj hι
  -- The shared comparison is the equalizer lift of the same canonical map.
  let act : ModObj G W := inferInstance
  let hinv' : act.smul ≫ qW = snd G W ≫ qW := by
    ext
    exact hinv
  refine (invariantFunctions_snd_fst_isIso W.hom U.hom act qW hinv').mpr ?_
  -- Local `comparison` and the shared equalizer lift are the same morphism.
  convert hComparisonIso
  · -- action pushforward maps agree
    rfl
  · -- projection pushforward maps agree
    rfl

end HodgeAtoms
