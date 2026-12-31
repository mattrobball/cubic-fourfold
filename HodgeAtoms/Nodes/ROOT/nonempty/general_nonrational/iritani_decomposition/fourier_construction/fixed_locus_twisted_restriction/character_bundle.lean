module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.change_group_line.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_triv_forget
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.change_group.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.torsor_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.forget_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.change_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_bundle.change_group_iso
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin n))
set_option quotPrecheck false in
local notation "BG" n:max => quotientSlice (Torus n).X (Over.mk (𝟙 S))
set_option quotPrecheck false in
local notation "BT" n:max => quotientStackOver (Torus n).X (Over.mk (𝟙 S))
local notation "pt" F:max => Pseudofunctor.CoGrothendieck.map F
local notation "Ω" n:max => sliceExtensionTotalComparison (BG n)
set_option quotPrecheck false in
local notation "P[" n ", " F ", " y "]" =>
  (show QuotientStackObj (Torus n).X (Over.mk (𝟙 S)) ((Ω n).obj ((pt F).obj y)).base from
    ((Ω n).obj ((pt F).obj y)).fiber)
set_option quotPrecheck false in
local notation "b[" n ", " F ", " y "]" =>
  (sliceExtensionTotalComparisonProjection (BG n)).app ((pt F).obj y)
set_option quotPrecheck false in
local notation "proj[" n ", " F ", " y "]" =>
  P[n, F, y].π.left ≫ b[n, F, y].hom
set_option quotPrecheck false in
local notation "mapE[" n ", " F ", " f "]" =>
  ((torsorTotalSpace (Torus n)).map ((Ω n).map ((pt F).map f))).hom

set_option backward.isDefEq.respectTransparency false in
/-- A natural family of equivariant maps on the classified torsors identifies
the two character lines whenever the characters correspond under the group map. -/
theorem characterLine_carrierIso_of_torsorMap_comp
    (ρ : Torus 1 ⟶ Torus 1) (χ : ULift.{0} (Fin 1) →₀ ℤ) (ψ : ULift.{0} (Fin 1) →₀ ℤ)
    (h : ρ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) ψ)
    {Z W : StackOver S} (α : StackOver.Hom Z (BT 1))
    (d : StackOver.Hom Z W) (b : StackOver.Hom W (BT 1))
    (φ : ∀ y : Z.X.toSchPseudofunctor.CoGrothendieck, P[1, α.left, y].E ⟶ P[1, (d.left ≫ b.left), y].E)
    (hbase : ∀ y, (φ y).left ≫ proj[1, (d.left ≫ b.left), y] = proj[1, α.left, y])
    (heq : ∀ y {U : Over S} (t : U ⟶ (Torus 1).X) (q : U ⟶ P[1, α.left, y].E),
      (t • q) ≫ φ y = (t ≫ ρ.hom.hom) • (q ≫ φ y))
    (hnat : ∀ {y' y : Z.X.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      mapE[1, α.left, f] ≫ φ y = φ y' ≫ mapE[1, (d.left ≫ b.left), f]) :
    Nonempty ((stackFiniteLocallyFree_pullback α.left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm ψ)).carrier ≅
      (stackFiniteLocallyFree_pullback d.left (stackFiniteLocallyFree_pullback b.left
        (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm χ))).carrier) := by

  generalize hβ : (d.left ≫ b.left : StackInGroupoids.Hom Z.X (BT 1).X) = β at φ hbase heq hnat
  have hmain := characterLine_carrierIso_of_torsorMap (k := ℂ) (r := 1) (s := 1)
    (Z := Z.X) ρ χ ψ h α.left β φ
    (fun y => hbase y) (fun y {_} t q => heq y t q) (fun {_ _} f => hnat f)
  rw [← hβ] at hmain
  obtain ⟨e⟩ := hmain
  exact ⟨e ≪≫ (stackFiniteLocallyFree_pullbackCompIso d.left b.left
    (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm χ)).symm⟩

end HodgeAtoms.Stack

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false in
local notation "L" χ:max => torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm χ
set_option quotPrecheck false in
local notation "P(" X "," A ")" => stackActionQuotientSlicePresentation T X A
set_option quotPrecheck false in
local notation "U(" X "," A ")" => stackActionQuotientSliceStack T X A
set_option cleanup.letToHave false in
/-- A natural equivariant map over the base on the torsors of a change of group map identifies the pulled back character line with the line of the precomposed character. -/
theorem bigJFixed_character_bundle (ρ : T ⟶ T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj T) U(X,A).val).action)
    (χ ψ : ULift.{0} (Fin 1) →₀ ℤ)
    (hχ : ρ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) χ =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) ψ)
    (hmap :
    let R := A.restrictGroup (yonedaGrp.map ρ)
    let d := torsorQuotientCoconeDescentMap ρ X U(X,A) A c
    let F := P(X,R).2.val.functor
    let H := Pseudofunctor.CoGrothendieck.map d ⋙ P(X,A).2.val.functor
    ∃ φ : ∀ t : P(X,R).1.CoGrothendieck,
        ((torsorTotalSpace T).obj (F.obj t).base).X ⟶ ((torsorTotalSpace T).obj (H.obj t).base).X,
      (∀ t, ∃ h : (F.obj t).base.base = (H.obj t).base.base,
        φ t ≫ (H.obj t).base.fiber.π = (F.obj t).base.fiber.π ≫ eqToHom h) ∧
      (∀ t {V : Over S} (g : V ⟶ (T).X) (s : V ⟶ ((torsorTotalSpace T).obj (F.obj t).base).X),
        (g • s) ≫ φ t = (g ≫ ρ.hom.hom) • (s ≫ φ t)) ∧
      ∀ {t t' : P(X,R).1.CoGrothendieck} (m : t ⟶ t'),
        ((torsorTotalSpace T).map (F.map m).base).hom ≫ φ t' =
          φ t ≫ ((torsorTotalSpace T).map (H.map m).base).hom) :
    let R := A.restrictGroup (yonedaGrp.map ρ)
    Nonempty ((stackFiniteLocallyFree_pullback (stackActionQuotientForget T X R).left (L ψ)).carrier ≅
      (stackFiniteLocallyFree_pullback (stackActionQuotientChangeGroupMap T ρ X A c).left
        (stackFiniteLocallyFree_pullback (stackActionQuotientForget T X A).left (L χ))).carrier) := by
  refine Exists.elim hmap ?_
  intro φh hp
  refine HodgeAtoms.Stack.characterLine_carrierIso_of_torsorMap_comp ρ χ ψ hχ
    (stackActionQuotientForget T X (A.restrictGroup (yonedaGrp.map ρ)))
    (stackActionQuotientChangeGroupMap T ρ X A c)
    (stackActionQuotientForget T X A)
    (bigJFixed_characterBundleTorsorMap ρ X A c φh) ?_ ?_ ?_
  · exact bigJFixed_characterBundleTorsorMap_base ρ X A c φh hp.1
  · exact bigJFixed_characterBundleTorsorMap_equivariant ρ X A c φh hp.2.1
  · exact bigJFixed_characterBundleTorsorMap_natural ρ X A c φh hp.2.2

end HodgeAtoms
