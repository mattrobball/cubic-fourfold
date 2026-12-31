module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composition_inverse_image_compatibility.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.etale_two_cell_section_pairs

/-!
# Two routes of induced points agree on germs

For a 2-commutative square of Deligne–Mumford stacks `Z → Y → X`, `Z → Y' → X` with 2-cell
`e₀`, and the comparison `δ₁` of composite inverse images built from the composition
isomorphisms and the two-cell isomorphism of `e₀`, a point of `Z` induces points of `X` along
both routes. When the two chains of section pairs through a point of `Z` paste to section pairs
of the composites that correspond under `e₀`, the stalk identifications along the two routes,
compared through `δ₁`, agree on every germ of every sheaf on `X`.
-/

public section

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe w w' u

/-- The map out of a sheafified representable given by a section takes the canonical section
to that section. -/
private theorem classify_unit_app {C : Type w'} [Category.{w} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type w)] {P : Sheaf J (Type w)} (U : C) (x : P.obj.obj (op U)) :
    (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) P).symm
      (yonedaEquiv.symm x)).hom.app (op U)
        (((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op U) (𝟙 U)) = x := by
  have h : (sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U) ≫
      (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) P).symm
        (yonedaEquiv.symm x)).hom = yonedaEquiv.symm x :=
    ((sheafificationAdjunction J (Type w)).homEquiv_unit (yoneda.obj U) P _).symm.trans
      (Equiv.apply_symm_apply _ _)
  have h2 := congrArg (fun m => yonedaEquiv m) h
  simp only [Equiv.apply_symm_apply, yonedaEquiv_apply] at h2
  exact h2

/-- A map out of a sheafified representable is the map given by its value on the canonical
section. -/
private theorem eq_classify_unit_app {C : Type w'} [Category.{w} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type w)] {G : Sheaf J (Type w)} (U : C)
    (f : (presheafToSheaf J (Type w)).obj (yoneda.obj U) ⟶ G) :
    f = ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) G).symm
      (yonedaEquiv.symm (f.hom.app (op U)
        (((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op U) (𝟙 U)))) := by
  apply ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) G).injective
  rw [Equiv.apply_symm_apply]
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_apply, Adjunction.homEquiv_unit]
  rfl

/-- The map given by the image of a section under a sheaf map is the composite. -/
private theorem classify_comp {C : Type w'} [Category.{w} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type w)] {P Q : Sheaf J (Type w)} (m : P ⟶ Q) (U : C)
    (x : P.obj.obj (op U)) :
    ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) Q).symm
        (yonedaEquiv.symm (m.hom.app (op U) x)) =
      ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) P).symm
        (yonedaEquiv.symm x) ≫ m := by
  rw [eq_classify_unit_app U (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) P).symm
        (yonedaEquiv.symm x) ≫ m)]
  change _ = ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) Q).symm
    (yonedaEquiv.symm (m.hom.app (op U)
      ((((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj U) P).symm
        (yonedaEquiv.symm x)).hom.app (op U)
          (((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op U) (𝟙 U)))))
  rw [classify_unit_app]

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor
set_option quotPrecheck false in
local notation "J(" X ")" => etaleTopology (X).toSchPseudofunctor
set_option quotPrecheck false in
local notation "classify(" X ", " U ", " P ", " s ")" =>
  ((sheafificationAdjunction J(X) (Type _)).homEquiv (yoneda.obj U) P).symm
    (yonedaEquiv.symm s)
set_option quotPrecheck false in
local notation "Ind(" g ", " h ", " h' ")" => (inducedEtaleRingedToposMorphism g h h').geometric

set_option backward.isDefEq.respectTransparency false in
/-- Transport an isomorphism of 1-cells along equalities of the 1-cells. -/
def transportIso1Cell {X Z : StackInGroupoids.{u}}
    {f₁ f₂ g₁ g₂ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (h₁ : f₁ = g₁) (h₂ : f₂ = g₂) (e : f₁ ≅ f₂) : g₁ ≅ g₂ :=
  h₁.symm ▸ h₂.symm ▸ e

set_option backward.isDefEq.respectTransparency false in
/-- Along the two routes `Z → Y → X` and `Z → Y' → X` of a 2-commutative square, the stalk
identifications of the induced points, compared through `δ₁`, agree on germs whose fibre points
come from section pairs pasting to section pairs of the composites that match under `e₀`. -/
theorem inducedEtalePoint_twoRoutes_germ {X Y Y' Z : StackInGroupoids.{u}}
    (a : StackInGroupoids.Hom Y X) (b : StackInGroupoids.Hom Z Y)
    (c : StackInGroupoids.Hom Y' X) (k : StackInGroupoids.Hom Z Y')
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hY' : IsDeligneMumford Y')
    (hZ : IsDeligneMumford Z)
    (f₁ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (f₂ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hf₁ : f₁ = b.vcomp a) (hf₂ : f₂ = k.vcomp c)
    (e₀ : f₁ ≅ f₂)
    (δ₁ : Sheaf.RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism a hX hY).comp (inducedEtaleRingedToposMorphism b hY hZ))
      ((inducedEtaleRingedToposMorphism c hX hY').comp (inducedEtaleRingedToposMorphism k hY' hZ)))
    (hδ₁ : ∀ A : Sheaf J(X) (Type (u + 1)),
      δ₁.toGeometricIso.alpha.hom.app A =
        (etaleRingedToposCompositionIso a b hX hY hZ).toGeometricIso.alpha.inv.app A ≫
        (etaleRingedToposTwoCellIso hX hZ (transportIso1Cell hf₁ hf₂ e₀)).toGeometricIso.alpha.hom.app A ≫
        (etaleRingedToposCompositionIso c k hX hY' hZ).toGeometricIso.alpha.hom.app A)
    (p : GrothendieckTopology.Point.{u + 1} J(Z))
    (pY : GrothendieckTopology.Point.{u + 1} J(Y))
    (pX : GrothendieckTopology.Point.{u + 1} J(X))
    (pY' : GrothendieckTopology.Point.{u + 1} J(Y'))
    (pX' : GrothendieckTopology.Point.{u + 1} J(X))
    (e1 : pY.sheafFiber (A := Type (u + 1)) ≅ Ind(b, hY, hZ).L ⋙ p.sheafFiber (A := Type (u + 1)))
    (ι1 : pY.fiber ≅ sectionPairFunctor b hY hZ ⋙ p.sheafFiber (A := Type (u + 1)))
    (h1 : ∀ (F : Sheaf J(Y) (Type (u + 1))) (W : Site(Y)) (W' : Site(Z)) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor b hY hZ).obj W).obj.obj (op W')) (s : F.obj.obj (op W)),
        e1.hom.app F (pY.toPresheafFiber W (ι1.inv.app W
            (p.toPresheafFiber W' z ((sectionPairFunctor b hY hZ).obj W).obj sp)) F.obj s) =
          p.toPresheafFiber W' z (Ind(b, hY, hZ).L.obj F).obj
            ((sectionPairsToEtaleInverseImage hY hZ b W ≫
              Ind(b, hY, hZ).L.map classify(Y, W, F, s)).hom.app (op W') sp))
    (e2 : pX.sheafFiber (A := Type (u + 1)) ≅ Ind(a, hX, hY).L ⋙ pY.sheafFiber (A := Type (u + 1)))
    (ι2 : pX.fiber ≅ sectionPairFunctor a hX hY ⋙ pY.sheafFiber (A := Type (u + 1)))
    (h2 : ∀ (F : Sheaf J(X) (Type (u + 1))) (W : Site(X)) (W' : Site(Y)) (z : pY.fiber.obj W')
        (sp : ((sectionPairFunctor a hX hY).obj W).obj.obj (op W')) (s : F.obj.obj (op W)),
        e2.hom.app F (pX.toPresheafFiber W (ι2.inv.app W
            (pY.toPresheafFiber W' z ((sectionPairFunctor a hX hY).obj W).obj sp)) F.obj s) =
          pY.toPresheafFiber W' z (Ind(a, hX, hY).L.obj F).obj
            ((sectionPairsToEtaleInverseImage hX hY a W ≫
              Ind(a, hX, hY).L.map classify(X, W, F, s)).hom.app (op W') sp))
    (e3 : pY'.sheafFiber (A := Type (u + 1)) ≅ Ind(k, hY', hZ).L ⋙ p.sheafFiber (A := Type (u + 1)))
    (ι3 : pY'.fiber ≅ sectionPairFunctor k hY' hZ ⋙ p.sheafFiber (A := Type (u + 1)))
    (h3 : ∀ (F : Sheaf J(Y') (Type (u + 1))) (W : Site(Y')) (W' : Site(Z)) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor k hY' hZ).obj W).obj.obj (op W')) (s : F.obj.obj (op W)),
        e3.hom.app F (pY'.toPresheafFiber W (ι3.inv.app W
            (p.toPresheafFiber W' z ((sectionPairFunctor k hY' hZ).obj W).obj sp)) F.obj s) =
          p.toPresheafFiber W' z (Ind(k, hY', hZ).L.obj F).obj
            ((sectionPairsToEtaleInverseImage hY' hZ k W ≫
              Ind(k, hY', hZ).L.map classify(Y', W, F, s)).hom.app (op W') sp))
    (e4 : pX'.sheafFiber (A := Type (u + 1)) ≅ Ind(c, hX, hY').L ⋙ pY'.sheafFiber (A := Type (u + 1)))
    (ι4 : pX'.fiber ≅ sectionPairFunctor c hX hY' ⋙ pY'.sheafFiber (A := Type (u + 1)))
    (h4 : ∀ (F : Sheaf J(X) (Type (u + 1))) (W : Site(X)) (W' : Site(Y')) (z : pY'.fiber.obj W')
        (sp : ((sectionPairFunctor c hX hY').obj W).obj.obj (op W')) (s : F.obj.obj (op W)),
        e4.hom.app F (pX'.toPresheafFiber W (ι4.inv.app W
            (pY'.toPresheafFiber W' z ((sectionPairFunctor c hX hY').obj W).obj sp)) F.obj s) =
          pY'.toPresheafFiber W' z (Ind(c, hX, hY').L.obj F).obj
            ((sectionPairsToEtaleInverseImage hX hY' c W ≫
              Ind(c, hX, hY').L.map classify(X, W, F, s)).hom.app (op W') sp))
    (W : Site(X)) (U : Site(Y)) (U' : Site(Y')) (Z' : Site(Z)) (z : p.fiber.obj Z')
    (s1 : ((sectionPairFunctor a hX hY).obj W).obj.obj (op U))
    (t1 : ((sectionPairFunctor b hY hZ).obj U).obj.obj (op Z'))
    (s2 : ((sectionPairFunctor c hX hY').obj W).obj.obj (op U'))
    (t2 : ((sectionPairFunctor k hY' hZ).obj U').obj.obj (op Z'))
    (hcomp : (⟨(etaleCompositeSectionPair a b hX hY hZ W U Z' s1 t1).1,
        (etaleCompositeSectionPair a b hX hY hZ W U Z' s1 t1).2 ≪≫
          Bicategory.whiskerLeftIso (B := Pseudofunctor _ _) Z'.v
            (transportIso1Cell hf₁ hf₂ e₀)⟩ : (sectionPairPresheaf (k.vcomp c) W hX hZ).obj (op Z')) =
      etaleCompositeSectionPair c k hX hY' hZ W U' Z' s2 t2)
    (F : Sheaf J(X) (Type (u + 1))) (s : F.obj.obj (op W)) :
    (p.sheafFiber (A := Type (u + 1))).map (δ₁.toGeometricIso.alpha.hom.app F)
        (e1.hom.app (Ind(a, hX, hY).L.obj F) (e2.hom.app F (pX.toPresheafFiber W (ι2.inv.app W
          (pY.toPresheafFiber U (ι1.inv.app U
            (p.toPresheafFiber Z' z ((sectionPairFunctor b hY hZ).obj U).obj t1))
            ((sectionPairFunctor a hX hY).obj W).obj s1)) F.obj s))) =
      e3.hom.app (Ind(c, hX, hY').L.obj F) (e4.hom.app F (pX'.toPresheafFiber W (ι4.inv.app W
          (pY'.toPresheafFiber U' (ι3.inv.app U'
            (p.toPresheafFiber Z' z ((sectionPairFunctor k hY' hZ).obj U').obj t2))
            ((sectionPairFunctor c hX hY').obj W).obj s2)) F.obj s)) := by
  rw [h2 F W U _ s1 s, h1 _ U Z' z t1 _, h4 F W U' _ s2 s, h3 _ U' Z' z t2 _]
  refine (ConcreteCategory.congr_hom (p.toPresheafFiber_naturality (A := Type (u + 1))
    (δ₁.toGeometricIso.alpha.hom.app F).hom Z' z) _).trans ?_
  refine congrArg (fun w => p.toPresheafFiber Z' z
    (Ind(k, hY', hZ).L.obj (Ind(c, hX, hY').L.obj F)).obj w) ?_
  let canZ := ((sheafificationAdjunction J(Z) (Type (u + 1))).unit.app (yoneda.obj Z')).app
    (op Z') (𝟙 Z')
  let comp1 := etaleCompositeSectionPair a b hX hY hZ W U Z' s1 t1
  let comp2 := etaleCompositeSectionPair c k hX hY' hZ W U' Z' s2 t2
  -- the two composition lemmas, normalized
  have hc1 : classify(Z, Z', (sectionPairFunctor b hY hZ).obj U, t1) ≫
      sectionPairsToEtaleInverseImage hY hZ b U ≫
      Ind(b, hY, hZ).L.map classify(Y, U, (sectionPairFunctor a hX hY).obj W, s1) ≫
      Ind(b, hY, hZ).L.map (sectionPairsToEtaleInverseImage hX hY a W) ≫
      (etaleRingedToposCompositionIso a b hX hY hZ).toGeometricIso.alpha.inv.app ((presheafToSheaf J(X) (Type (u + 1))).obj (yoneda.obj W)) =
      classify(Z, Z', (sectionPairFunctor (b.vcomp a) hX hZ).obj W, comp1) ≫
        sectionPairsToEtaleInverseImage hX hZ (b.vcomp a) W := by
    have h := etaleCompositionGeometricInverseImageIso_inv_sections a b hX hY hZ W U Z' s1 t1
    rw [etaleRingedToposCompositionIso_toGeometricIso_alpha]
    simp only [Functor.map_comp, Category.assoc] at h
    exact h
  have hc2 : classify(Z, Z', (sectionPairFunctor (k.vcomp c) hX hZ).obj W, comp2) ≫
      sectionPairsToEtaleInverseImage hX hZ (k.vcomp c) W ≫
      (etaleRingedToposCompositionIso c k hX hY' hZ).toGeometricIso.alpha.hom.app ((presheafToSheaf J(X) (Type (u + 1))).obj (yoneda.obj W)) =
      classify(Z, Z', (sectionPairFunctor k hY' hZ).obj U', t2) ≫
        sectionPairsToEtaleInverseImage hY' hZ k U' ≫
        Ind(k, hY', hZ).L.map classify(Y', U', (sectionPairFunctor c hX hY').obj W, s2) ≫
        Ind(k, hY', hZ).L.map (sectionPairsToEtaleInverseImage hX hY' c W) := by
    have h := etaleCompositionGeometricInverseImageIso_inv_sections c k hX hY' hZ W U' Z' s2 t2
    rw [etaleRingedToposCompositionIso_toGeometricIso_alpha]
    simp only [Functor.map_comp, Category.assoc] at h
    rw [← Category.assoc, ← h]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    simp
  have hθ : classify(Z, Z', (sectionPairFunctor (b.vcomp a) hX hZ).obj W, comp1) ≫
      sectionPairsToEtaleInverseImage hX hZ (b.vcomp a) W ≫
      (etaleRingedToposTwoCellIso hX hZ (transportIso1Cell hf₁ hf₂ e₀)).toGeometricIso.alpha.hom.app ((presheafToSheaf J(X) (Type (u + 1))).obj (yoneda.obj W)) =
      classify(Z, Z', (sectionPairFunctor (k.vcomp c) hX hZ).obj W, comp2) ≫
        sectionPairsToEtaleInverseImage hX hZ (k.vcomp c) W := by
    rw [eq_classify_unit_app Z' (classify(Z, Z', (sectionPairFunctor (b.vcomp a) hX hZ).obj W,
        comp1) ≫ sectionPairsToEtaleInverseImage hX hZ (b.vcomp a) W ≫
        (etaleRingedToposTwoCellIso hX hZ (transportIso1Cell hf₁ hf₂ e₀)).toGeometricIso.alpha.hom.app ((presheafToSheaf J(X) (Type (u + 1))).obj (yoneda.obj W))),
      eq_classify_unit_app Z' (classify(Z, Z', (sectionPairFunctor (k.vcomp c) hX hZ).obj W,
        comp2) ≫ sectionPairsToEtaleInverseImage hX hZ (k.vcomp c) W)]
    change classify(Z, Z', _, (sectionPairsToEtaleInverseImage hX hZ (b.vcomp a) W ≫
        (etaleRingedToposTwoCellIso hX hZ (transportIso1Cell hf₁ hf₂ e₀)).toGeometricIso.alpha.hom.app ((presheafToSheaf J(X) (Type (u + 1))).obj (yoneda.obj W))).hom.app (op Z')
          (classify(Z, Z', (sectionPairFunctor (b.vcomp a) hX hZ).obj W, comp1).hom.app (op Z')
            canZ)) =
      classify(Z, Z', _, (sectionPairsToEtaleInverseImage hX hZ (k.vcomp c) W).hom.app (op Z')
          (classify(Z, Z', (sectionPairFunctor (k.vcomp c) hX hZ).obj W, comp2).hom.app (op Z')
            canZ))
    rw [classify_unit_app, classify_unit_app, etaleRingedToposTwoCellIso_alpha_sectionPairs]
    exact congrArg (fun v => classify(Z, Z', _,
      (sectionPairsToEtaleInverseImage hX hZ (k.vcomp c) W).hom.app (op Z') v)) hcomp
  have hnat : Ind(b, hY, hZ).L.map (Ind(a, hX, hY).L.map classify(X, W, F, s)) ≫
      δ₁.toGeometricIso.alpha.hom.app F =
      δ₁.toGeometricIso.alpha.hom.app ((presheafToSheaf J(X) (Type (u + 1))).obj (yoneda.obj W)) ≫
        Ind(k, hY', hZ).L.map (Ind(c, hX, hY').L.map classify(X, W, F, s)) :=
    δ₁.toGeometricIso.alpha.hom.naturality classify(X, W, F, s)
  have M : classify(Z, Z', (sectionPairFunctor b hY hZ).obj U, t1) ≫
      sectionPairsToEtaleInverseImage hY hZ b U ≫
      Ind(b, hY, hZ).L.map classify(Y, U, Ind(a, hX, hY).L.obj F,
        (sectionPairsToEtaleInverseImage hX hY a W ≫
          Ind(a, hX, hY).L.map classify(X, W, F, s)).hom.app (op U) s1) ≫
      δ₁.toGeometricIso.alpha.hom.app F =
      classify(Z, Z', (sectionPairFunctor k hY' hZ).obj U', t2) ≫
        sectionPairsToEtaleInverseImage hY' hZ k U' ≫
        Ind(k, hY', hZ).L.map classify(Y', U', Ind(c, hX, hY').L.obj F,
          (sectionPairsToEtaleInverseImage hX hY' c W ≫
            Ind(c, hX, hY').L.map classify(X, W, F, s)).hom.app (op U') s2) := by
    rw [classify_comp, classify_comp]
    simp only [Functor.map_comp, Category.assoc]
    rw [hnat, hδ₁ ((presheafToSheaf J(X) (Type (u + 1))).obj (yoneda.obj W))]
    simp only [Category.assoc]
    rw [reassoc_of% hc1, reassoc_of% hθ, reassoc_of% hc2]
  have hM := congrArg (fun m => m.hom.app (op Z') canZ) M
  change (sectionPairsToEtaleInverseImage hY hZ b U ≫
      Ind(b, hY, hZ).L.map classify(Y, U, Ind(a, hX, hY).L.obj F,
        (sectionPairsToEtaleInverseImage hX hY a W ≫
          Ind(a, hX, hY).L.map classify(X, W, F, s)).hom.app (op U) s1) ≫
      δ₁.toGeometricIso.alpha.hom.app F).hom.app (op Z')
        (classify(Z, Z', (sectionPairFunctor b hY hZ).obj U, t1).hom.app (op Z') canZ) =
      (sectionPairsToEtaleInverseImage hY' hZ k U' ≫
        Ind(k, hY', hZ).L.map classify(Y', U', Ind(c, hX, hY').L.obj F,
          (sectionPairsToEtaleInverseImage hX hY' c W ≫
            Ind(c, hX, hY').L.map classify(X, W, F, s)).hom.app (op U') s2)).hom.app (op Z')
        (classify(Z, Z', (sectionPairFunctor k hY' hZ).obj U', t2).hom.app (op Z') canZ) at hM
  rw [classify_unit_app, classify_unit_app] at hM
  exact hM

end HodgeAtoms.Stack
