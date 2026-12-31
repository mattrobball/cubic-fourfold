module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
import all HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorTotalSpace
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme_total
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.line
import HodgeAtoms.Nodes.«def».chow.torus_character_line.cocycle_square
import HodgeAtoms.Nodes.«def».chow.torus_character_line.change_group_cocycle
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c_pullback_map_helpers.stack_finite_locally_free_carrier_iso_of_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {s r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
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

/-- A natural family of equivariant maps on the classified torsors identifies
the two character lines whenever the characters correspond under the group map. -/
theorem characterLine_carrierIso_of_torsorMap
    (ρ : Torus s ⟶ Torus r) (χ : ULift.{u} (Fin r) →₀ ℤ) (ψ : ULift.{u} (Fin s) →₀ ℤ)
    (h : ρ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := k) χ =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := k) ψ)
    [IsAffineHom (Torus s).X.hom] [Flat (Torus s).X.hom]
    [LocallyOfFinitePresentation (Torus s).X.hom]
    [IsAffineHom (Torus r).X.hom] [Flat (Torus r).X.hom]
    [LocallyOfFinitePresentation (Torus r).X.hom]
    {Z : StackInGroupoids.{u}} (α : StackInGroupoids.Hom Z (BT s).X)
    (β : StackInGroupoids.Hom Z (BT r).X)
    (φ : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, P[s, α, y].E ⟶ P[r, β, y].E)
    (hbase : ∀ y, (φ y).left ≫ proj[r, β, y] = proj[s, α, y])
    (heq : ∀ y {U : Over S} (t : U ⟶ (Torus s).X) (q : U ⟶ P[s, α, y].E),
      (t • q) ≫ φ y = (t ≫ ρ.hom.hom) • (q ≫ φ y))
    (hnat : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      mapE[s, α, f] ≫ φ y = φ y' ≫ mapE[r, β, f]) :
    Nonempty ((stackFiniteLocallyFree_pullback α
      (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin s))).symm ψ)).carrier ≅
      (stackFiniteLocallyFree_pullback β
        (torusCharacterLine (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm χ)).carrier) := by
  classical
  let H := (splitTorusOverSpecIso k (ULift.{u} (Fin s))).symm
  let T := (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm
  obtain ⟨A, i, hi⟩ := characterLineModule_cocycleLine_trans H ψ
  obtain ⟨B, j, hj⟩ := characterLineModule_cocycleLine_trans T χ
  have aff (y : Z.toSchPseudofunctor.CoGrothendieck) : IsAffineHom (proj[s, α, y]) := by
    have : IsAffineHom P[s, α, y].π.left :=
      fppfTorsor_isAffineHom (G := (Torus s).X) P[s, α, y].π
    have comp {U V W : Scheme.{u}} (p : U ⟶ V) (e : V ≅ W) [h : IsAffineHom p] :
        IsAffineHom (p ≫ e.hom) := by infer_instance
    exact @comp _ _ _ P[s, α, y].π.left b[s, α, y] this
  have flat (y : Z.toSchPseudofunctor.CoGrothendieck) : Flat (proj[s, α, y]) := by
    have : Flat P[s, α, y].π.left :=
      IsFppfGTorsor.isFlat (G := (Torus s).X) (π := P[s, α, y].π)
    have comp {U V W : Scheme.{u}} (p : U ⟶ V) (e : V ≅ W) [h : Flat p] :
        Flat (p ≫ e.hom) := by infer_instance
    exact @comp _ _ _ P[s, α, y].π.left b[s, α, y] this
  have surj (y : Z.toSchPseudofunctor.CoGrothendieck) : Surjective (proj[s, α, y]) := by
    have : Surjective P[s, α, y].π.left :=
      IsFppfGTorsor.isSurjective (G := (Torus s).X) (π := P[s, α, y].π)
    have comp {U V W : Scheme.{u}} (p : U ⟶ V) (e : V ≅ W) [h : Surjective p] :
        Surjective (p ≫ e.hom) := by infer_instance
    exact @comp _ _ _ P[s, α, y].π.left b[s, α, y] this
  have hε (y : Z.toSchPseudofunctor.CoGrothendieck) :=
    cocycleLine_iso_over_id (A ((pt α).obj y)) (B ((pt β).obj y)) (φ y).left (hbase y)
      (fun a b hab => torsorCocycle_map_groupHom ρ χ ψ h P[s, α, y].π P[r, β, y].π
        b[s, α, y] b[r, β, y] (φ y) (heq y) a b hab _)
  let ε := fun y => (hε y).choose
  let M := stackFiniteLocallyFree_pullback α (characterLineModule H ψ)
  let N := stackFiniteLocallyFree_pullback β (characterLineModule T χ)
  let δ : ∀ y, N.pullback y ≅ M.pullback y :=
    fun y => j ((pt β).obj y) ≪≫ ε y ≪≫ (i ((pt α).obj y)).symm
  suffices hδ : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).mapIso (δ y) ≪≫ stackFiniteLocallyFree_trans M f =
        stackFiniteLocallyFree_trans N f ≪≫ δ y' by
    exact ⟨(stackFiniteLocallyFree_carrierIso_of_pullbackIso (M₀ := N) (M₁ := M) δ hδ).choose.symm⟩
  intro y' y f
  obtain ⟨ha, t, ht, ht'⟩ := hi ((pt α).map f)
  obtain ⟨hb, w, hw, hw'⟩ := hj ((pt β).map f)
  have hs : mapE[s, α, f].left ≫ (φ y).left = (φ y').left ≫ mapE[r, β, f].left :=
    congrArg CommaMorphism.left (hnat f)
  have sq := cocycleLine_iso_square (A ((pt α).obj y)) (B ((pt β).obj y))
    (A ((pt α).obj y')) (B ((pt β).obj y')) f.base (φ y).left (φ y').left
    mapE[s, α, f].left mapE[r, β, f].left (hbase y) (hbase y') ha hb hs
    (ε y) (ε y') t w (hε y).choose_spec (hε y').choose_spec ht' hw'
  have sq' := flf_iso_square_of_module_square f.base (ε y) (ε y') t w sq
  exact iso_square_change_presentation (FiniteLocallyFreeSheaf.pullback f.base)
    (i ((pt α).obj y)) (j ((pt β).obj y)) (i ((pt α).obj y')) (j ((pt β).obj y'))
    (ε y) (ε y') (stackFiniteLocallyFree_trans M f) (stackFiniteLocallyFree_trans N f)
    _ _ (ht.trans (congrArg (· ≪≫ i ((pt α).obj y'))
      (stackFiniteLocallyFree_trans_pullback α (characterLineModule H ψ) f).symm))
    (hw.trans (congrArg (· ≪≫ j ((pt β).obj y'))
      (stackFiniteLocallyFree_trans_pullback β (characterLineModule T χ) f).symm)) sq'

end HodgeAtoms.Stack
