module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.line_combination
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.section_of_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.bundle_pullback_map_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.line_combination.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdHelpers

/-!
# The line family joining two sections of a bundle
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {K : Type} [Field K]

/-- **The line family of two sections.** Let `σ₀` and `σ₁` be sections over `C` of the pullback along
`ζ : C ⟶ W` of a bundle `N` with total space `V`, and let `τ` be a function on the test points of `C × A¹`,
compatible with restriction. There is a map `H : C × A¹ ⟶ V × A¹` over `A¹` whose component in `V` is given
by the section `(1 - τ) σ₀ + τ σ₁`. -/
theorem exists_line_map {W C : StackOver (Spec (CommRingCat.of K))} (hW : IsDeligneMumford W.X) {r : ℕ}
    {N : StackFiniteLocallyFreeModule W.X} (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW r N)
    (ζ : StackOver.Hom C W)
    (σ₀ σ₁ : ((map ζ.left).op ⋙ N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).sections)
    (τ : ∀ z : (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤))
    (hτ : ∀ {z' z : (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor.CoGrothendieck} (f : z' ⟶ z),
      τ z' = (Scheme.Hom.appTop f.base) (τ z)) :
    ∃ H : StackOver.Hom (arrowHomotopyProdA1 (K := K) C)
        (arrowHomotopyProdA1 (K := K) (bundleTotalSpace hW V)),
      Nonempty ((H.left ≫ (arrowHomotopyProdSnd (K := K) (bundleTotalSpace hW V)).left :
          (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor ⟶ _) ≅
        (arrowHomotopyProdSnd (K := K) C).left) ∧
      ∃ χ : @Iso ((arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory
          ((H.left.vcomp (arrowHomotopyProdFst (K := K) (bundleTotalSpace hW V)).left).vcomp V.proj)
          ((arrowHomotopyProdFst (K := K) C).left.vcomp ζ.left),
        ∀ z : (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor.CoGrothendieck,
          V.universal.1 (op ((map (arrowHomotopyProdFst (K := K) (bundleTotalSpace hW V)).left).obj
              ((map H.left).obj z))) =
            (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
              ((coGrothendieckMapIso χ).hom.app z).op
              (lineCombination N ((map ζ.left).obj
                  ((map (arrowHomotopyProdFst (K := K) C).left).obj z)) (τ z)
                (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))
                (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))) := by
  classical
  -- The combined section over `C × A¹`.
  have hscomb_ex : ∃ σ : (((map ((arrowHomotopyProdFst (K := K) C).left.vcomp ζ.left)).op ⋙
        N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).sections),
      ∀ z : (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor.CoGrothendieck,
        σ.1 (op z) = lineCombination N
          ((map ζ.left).obj ((map (arrowHomotopyProdFst (K := K) C).left).obj z)) (τ z)
          (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))
          (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z))) := by
    refine ⟨⟨fun z => lineCombination N
      ((map ζ.left).obj ((map (arrowHomotopyProdFst (K := K) C).left).obj z.unop)) (τ z.unop)
      (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z.unop)))
      (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z.unop))), ?_⟩, fun z => rfl⟩
    intro j j' g
    have hfstmap : (map ((arrowHomotopyProdFst (K := K) C).left.vcomp ζ.left)).map g.unop =
        (map ζ.left).map ((map (arrowHomotopyProdFst (K := K) C).left).map g.unop) := by
      change ((map ((arrowHomotopyProdFst (K := K) C).left ≫ ζ.left)).map g.unop) =
        (((map (arrowHomotopyProdFst (K := K) C).left) ⋙ (map ζ.left)).map g.unop)
      congr 1
      exact Pseudofunctor.CoGrothendieck.map_comp_eq _ _
    change (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((map ((arrowHomotopyProdFst (K := K) C).left.vcomp ζ.left)).map g.unop).op
        (lineCombination N
          ((map ζ.left).obj ((map (arrowHomotopyProdFst (K := K) C).left).obj j.unop)) (τ j.unop)
          (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj j.unop)))
          (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj j.unop)))) =
      lineCombination N
        ((map ζ.left).obj ((map (arrowHomotopyProdFst (K := K) C).left).obj j'.unop)) (τ j'.unop)
        (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj j'.unop)))
        (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj j'.unop)))
    rw [hfstmap]
    have hσ0 : (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        (((map ζ.left).map ((map (arrowHomotopyProdFst (K := K) C).left).map g.unop)).op)
        (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj j.unop))) =
        σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj j'.unop)) :=
      σ₀.2 (((map (arrowHomotopyProdFst (K := K) C).left).map g.unop).op)
    have hσ1 : (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        (((map ζ.left).map ((map (arrowHomotopyProdFst (K := K) C).left).map g.unop)).op)
        (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj j.unop))) =
        σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj j'.unop)) :=
      σ₁.2 (((map (arrowHomotopyProdFst (K := K) C).left).map g.unop).op)
    have hτ' : Scheme.Hom.appTop
        (((map ζ.left).map ((map (arrowHomotopyProdFst (K := K) C).left).map g.unop)).base)
        (τ j.unop) = τ j'.unop := (hτ g.unop).symm
    have hkey := map_lineCombination N
      ((map ζ.left).map ((map (arrowHomotopyProdFst (K := K) C).left).map g.unop)) (τ j.unop)
      (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj j.unop)))
      (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj j.unop)))
    exact hkey.trans (by rw [hτ', hσ0, hσ1])
  obtain ⟨hscomb, hscomb_eq⟩ := hscomb_ex
  obtain ⟨V', hV'⟩ := exists_bundle_with_maps_of_sections W.X hW r N (fun x t => V.rank_eq x t)
  obtain ⟨e', he', hsec'⟩ := hV' ((arrowHomotopyProdFst (K := K) C).left.vcomp ζ.left) hscomb
  have hτiso : (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) =
      (map (𝟙 W.X.toSchPseudofunctor)).op ⋙
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) := by
    rw [Pseudofunctor.CoGrothendieck.map_id_eq]
    exact (CategoryTheory.Functor.id_comp _).symm
  obtain ⟨u, hu_proj, -, hsec_u⟩ := exists_bundleTotal_map_universal_withCell (X := W.X) (Y := W.X)
    hW hW N N V V' (𝟙 W.X.toSchPseudofunctor) (eqToIso hτiso)
  have hvcomp_id : ∀ {A B : SchPseudofunctor.{0}} (η : Pseudofunctor.StrongTrans A B),
      η.vcomp (𝟙 B) = η := by
    intro A B η
    cases η with | mk app nat nn ni nc =>
    simp only [Pseudofunctor.StrongTrans.vcomp,
      Pseudofunctor.StrongTrans.mkOfOplax, Oplax.StrongTrans.vcomp,
      Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
      Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
    congr 1
    funext a b f
    apply Iso.ext
    ext X
    have hid : (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app (𝟙 B) b)).map
          ((nat f).hom.toNatTrans.app X) =
        (nat f).hom.toNatTrans.app X := rfl
    simp [hid]
    exact CategoryTheory.Category.comp_id _
  have he : ((e'.vcomp u).vcomp V.proj) =
      (arrowHomotopyProdFst (K := K) C).left.vcomp ζ.left := by
    rw [strongTrans_vcomp_assoc, hu_proj, ← strongTrans_vcomp_assoc, he', hvcomp_id]
  have hsec_e : ∀ z : (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor.CoGrothendieck,
      ∃ h : (map V.proj).obj ((map (e'.vcomp u)).obj z) =
          (map ((arrowHomotopyProdFst (K := K) C).left.vcomp ζ.left)).obj z,
        V.universal.1 (op ((map (e'.vcomp u)).obj z)) =
          (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op
            (lineCombination N
              ((map ζ.left).obj ((map (arrowHomotopyProdFst (K := K) C).left).obj z)) (τ z)
              (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))
              (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))) := by
    intro z
    obtain ⟨h1, hh1⟩ := hsec' z
    obtain ⟨h2, hh2⟩ := hsec_u ((map e').obj z)
    rw [hscomb_eq] at hh1
    have hh1' : V'.universal.1 (op ((map e').obj z)) =
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h1).op
          (lineCombination N
            ((map ζ.left).obj ((map (arrowHomotopyProdFst (K := K) C).left).obj z)) (τ z)
            (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))
            (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))) := hh1
    have hmid : (map (𝟙 W.X.toSchPseudofunctor)).obj ((map V'.proj).obj ((map e').obj z)) =
        (map V'.proj).obj ((map e').obj z) :=
      congrArg (fun F => F.obj ((map V'.proj).obj ((map e').obj z)))
        (Pseudofunctor.CoGrothendieck.map_id_eq W.X.toSchPseudofunctor)
    have hh2a : V.universal.1 (op ((map u).obj ((map e').obj z))) =
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h2).op
          (eqToHom (congrArg (fun F => F.obj (op ((map V'.proj).obj ((map e').obj z)))) hτiso)
            (V'.universal.1 (op ((map e').obj z)))) := by
      rw [HodgeAtoms.Stack.eqToIso_hom_app_eqToHom] at hh2
      exact hh2
    have hh2' : V.universal.1 (op ((map u).obj ((map e').obj z))) =
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom (h2.trans hmid)).op (V'.universal.1 (op ((map e').obj z))) := by
      rw [hh2a]
      simp only [eqToHom_op, eqToHom_map]
      have keyT : ∀ {X Y Z : Type} (p : X = Y) (q : Y = Z) (s : X = Z) (t : X),
          eqToHom q (eqToHom p t) = eqToHom s t := by
        intro X Y Z p q s t
        subst p
        subst q
        rw [proof_irrel s rfl]
        simp
      exact keyT _ _ _ _
    refine ⟨(h2.trans hmid).trans h1, ?_⟩
    have hgoal : V.universal.1 (op ((map (e'.vcomp u)).obj z)) =
        V.universal.1 (op ((map u).obj ((map e').obj z))) := rfl
    rw [hgoal, hh2', hh1']
    have key : ∀ {a b c : W.X.toSchPseudofunctor.CoGrothendieck} (p : a = b) (q : b = c)
        (s : a = c) (t : (N.carrier.val.presheaf ⋙
          CategoryTheory.forget AddCommGrpCat).obj (op c)),
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom p).op
            ((N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom q).op t) =
          (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom s).op t := by
      intro a b c p q s t
      subst p
      subst q
      simp
    exact key (h2.trans hmid) h1 ((h2.trans hmid).trans h1) _
  have hfVstr : ∀ (T : Scheme.{0})
      (x : (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor.obj (.mk (op T))),
      (bundleTotalSpace hW V).str
          (((e'.vcomp u).app (.mk (op T))).toFunctor.obj x) =
        (arrowHomotopyProdA1 (K := K) C).str x := by
    intro T x
    have h1 : (bundleTotalSpace hW V).str
          (((e'.vcomp u).app (.mk (op T))).toFunctor.obj x) =
        W.str ((V.proj.app (.mk (op T))).toFunctor.obj
          (((e'.vcomp u).app (.mk (op T))).toFunctor.obj x)) := rfl
    rw [h1]
    have h2 : (V.proj.app (.mk (op T))).toFunctor.obj
          (((e'.vcomp u).app (.mk (op T))).toFunctor.obj x) =
        (ζ.left.app (.mk (op T))).toFunctor.obj
          (((arrowHomotopyProdFst (K := K) C).left.app (.mk (op T))).toFunctor.obj x) := by
      have h := congrArg (fun η => (η.app (.mk (op T))).toFunctor.obj x) he
      exact h
    rw [h2, StackOver.Hom.str_app ζ T
      (((arrowHomotopyProdFst (K := K) C).left.app (.mk (op T))).toFunctor.obj x),
      StackOver.Hom.str_app (arrowHomotopyProdFst (K := K) C) T x]
  let fV : StackOver.Hom (arrowHomotopyProdA1 (K := K) C) (bundleTotalSpace hW V) :=
    StackOver.Hom.mk' (e'.vcomp u) hfVstr
  have hθ : Pseudofunctor.StrongTrans.vcomp fV.left (toBaseHomL (bundleTotalSpace hW V)).left =
      Pseudofunctor.StrongTrans.vcomp (arrowHomotopyProdSnd (K := K) C).left
        (toBaseHomL (arrowHomotopyA1Stack (K := K))).left := by
    rw [toBaseHomL_left, toBaseHomL_left]
    exact (CategoryTheory.Over.w fV).trans
      (CategoryTheory.Over.w (arrowHomotopyProdSnd (K := K) C)).symm
  let θ : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (Pseudofunctor.StrongTrans.vcomp fV.left (toBaseHomL (bundleTotalSpace hW V)).left)
      (Pseudofunctor.StrongTrans.vcomp (arrowHomotopyProdSnd (K := K) C).left
        (toBaseHomL (arrowHomotopyA1Stack (K := K))).left) := hθ ▸ Iso.refl _
  obtain ⟨H, ⟨cell2⟩, ⟨cell1⟩⟩ := exists_arrowHomotopyProdA1_lift_cells fV
    (arrowHomotopyProdSnd (K := K) C) θ
  have he' : fV.left.vcomp V.proj =
      (arrowHomotopyProdFst (K := K) C).left.vcomp ζ.left := he
  let χ0 := @CategoryTheory.Bicategory.whiskerRightIso SchPseudofunctor.{0} _ _ _ _
    (Pseudofunctor.StrongTrans.vcomp H.left
      ((arrowHomotopyProdFst (K := K) (bundleTotalSpace hW V)).left)) fV.left
    cell1 V.proj
  refine ⟨H, ⟨cell2⟩, χ0 ≪≫ eqToIso he', ?_⟩
  intro z
  obtain ⟨h_e, hh_e⟩ := hsec_e z
  have hh_e' : V.universal.1 (op ((map fV.left).obj z)) =
      (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h_e).op
        (lineCombination N
          ((map ζ.left).obj ((map (arrowHomotopyProdFst (K := K) C).left).obj z)) (τ z)
          (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))
          (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))) := hh_e
  have hnat := V.universal.2 ((coGrothendieckMapIso cell1).hom.app z).op
  have hχ : (coGrothendieckMapIso (χ0 ≪≫ eqToIso he')).hom.app z =
      (map V.proj).map ((coGrothendieckMapIso cell1).hom.app z) ≫ eqToHom h_e := by
    have step1 : (coGrothendieckMapIso (χ0 ≪≫ eqToIso he')).hom.app z =
        (coGrothendieckMapIso χ0).hom.app z ≫
          (coGrothendieckMapIso (eqToIso he')).hom.app z := by
      rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
        coGrothendieckMapIso_hom_app]
      exact CategoryTheory.Functor.map_comp _ _ _
    have step2 : (coGrothendieckMapIso χ0).hom.app z =
        (map V.proj).map ((coGrothendieckMapIso cell1).hom.app z) := by
      have hι := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι V.proj z.base
        ((cell1.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber)
      rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app]
      exact hι.symm
    have step3 : (coGrothendieckMapIso (eqToIso he')).hom.app z = eqToHom h_e := by
      have key : ∀ {a b : (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor ⟶
            W.X.toSchPseudofunctor} (h : a = b)
          (w : (map a).obj z = (map b).obj z),
          (coGrothendieckMapIso (eqToIso h)).hom.app z = eqToHom w := by
        intro a b h w
        subst h
        rw [proof_irrel w rfl]
        simp [coGrothendieckMapIso_hom_app]
        rfl
      exact key he' h_e
    rw [step1, step2, step3]
  calc V.universal.1 (op ((map (arrowHomotopyProdFst (K := K) (bundleTotalSpace hW V)).left).obj
          ((map H.left).obj z))) =
        (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((map V.proj).map ((coGrothendieckMapIso cell1).hom.app z)).op
          (V.universal.1 (op ((map fV.left).obj z))) := hnat.symm
    _ = (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((map V.proj).map ((coGrothendieckMapIso cell1).hom.app z)).op
          ((N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h_e).op
            (lineCombination N
              ((map ζ.left).obj ((map (arrowHomotopyProdFst (K := K) C).left).obj z)) (τ z)
              (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))
              (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z))))) := by
        rw [hh_e']
    _ = (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (((map V.proj).map ((coGrothendieckMapIso cell1).hom.app z)) ≫ eqToHom h_e).op
          (lineCombination N
            ((map ζ.left).obj ((map (arrowHomotopyProdFst (K := K) C).left).obj z)) (τ z)
            (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))
            (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))) := by
        simp only [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
        rfl
    _ = (N.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((coGrothendieckMapIso
            (χ0 ≪≫ eqToIso he')).hom.app z).op
          (lineCombination N
            ((map ζ.left).obj ((map (arrowHomotopyProdFst (K := K) C).left).obj z)) (τ z)
            (σ₀.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))
            (σ₁.1 (op ((map (arrowHomotopyProdFst (K := K) C).left).obj z)))) := by
        rw [hχ]
        rfl

end HodgeAtoms.Stack
