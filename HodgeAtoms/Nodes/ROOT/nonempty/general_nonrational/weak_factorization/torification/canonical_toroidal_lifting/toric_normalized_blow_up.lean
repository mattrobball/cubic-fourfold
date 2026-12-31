module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».normalized_blow_up
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import HodgeAtoms.Nodes.«def».normalized_blow_up.iso_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toric_modification
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.split_torus_irreducible

/-!
# The normalized blow-up of an invariant ideal on a toric variety is toric
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- Let `X` be a complex toric variety and `J` a torus-invariant ideal that is the unit ideal on the
torus. Then the normalized blow-up of `X` along `J` is a toric variety with the same torus, and its
morphism to `X` is equivariant. -/
theorem ToricVarietyOver.exists_normalizedBlowUp (X : ToricVarietyOver 𝐒)
    {J : X.X.left.IdealSheafData}
    (hJ : J.comap X.action.smul.left =
      J.comap (snd (splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))).X X.X).left)
    (hT : ∀ x ∈ Set.range X.embedding.left, x ∉ J.support) {Z : Scheme} {f : Z ⟶ X.X.left}
    (hf : IsNormalizedBlowUp J f) :
    ∃ (Y : ToricVarietyOver 𝐒) (i : Y.X.left ≅ Z) (ρ : Y.X ⟶ X.X)
      (g : splitTorusOver 𝐒 (ULift.{0} (Fin Y.rank)) ⟶ splitTorusOver 𝐒 (ULift.{0} (Fin X.rank)))
      (_ : IsIso g),
      ρ.left = i.hom ≫ f ∧ Y.embedding ≫ ρ = (Grp.forget (Over 𝐒)).map g ≫ X.embedding ∧
      ((Grp.forget (Over 𝐒)).map g ⊗ₘ ρ) ≫ X.action.smul = Y.action.smul ≫ ρ ∧
      ∀ y : Y.X.left,
        ρ.left y ∈ Set.range X.embedding.left ↔ y ∈ Set.range Y.embedding.left := by
  have hint : AlgebraicGeometry.IsIntegral X.X.left := X.integral
  have hnor : TauCeti.AlgebraicGeometry.IsNormalScheme X.X.left := X.normal
  have : LocallyOfFiniteType X.X.hom := X.locallyOfFiniteType
  let G := splitTorusOver 𝐒 (ULift.{0} (Fin X.rank))
  let eT : G.X ≅ (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin X.rank))).X :=
    (Grp.forget (Over 𝐒)).mapIso (splitTorusOverSpecIso ℂ (ULift.{0} (Fin X.rank)))
  have : IsIso eT.hom.left := ((Over.forget 𝐒).mapIso eT).isIso_hom
  have hGsm : Smooth G.X.hom := smooth_splitTorusOver X.rank
  have hGI : GeometricallyIrreducible
      (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin X.rank))).X.hom :=
    splitTorus_geometricallyIrreducible _
  have hGirr : GeometricallyIrreducible G.X.hom := by
    rw [← Over.w eT.hom]
    rw [GeometricallyIrreducible.eq_geometrically]
    refine (MorphismProperty.cancel_left_of_respectsIso _ _ _).2 ?_
    rw [← GeometricallyIrreducible.eq_geometrically]
    exact hGI
  obtain ⟨act, hact⟩ : ∃ act : ModObj G.X (Over.mk (f ≫ X.X.hom)),
      act.smul ≫ (Over.homMk f rfl : Over.mk (f ≫ X.X.hom) ⟶ X.X) =
        G.X ◁ (Over.homMk f rfl : Over.mk (f ≫ X.X.hom) ⟶ X.X) ≫ X.action.smul := by
    let : ModObj G.X (Over.mk X.X.hom) := X.action
    obtain ⟨act, h⟩ := hf.exists_action G.X X.X.hom hJ
    exact ⟨act, h.smul_hom⟩
  have hprop : IsProper f := hf.isProper X.X.hom
  obtain ⟨hZ, hZn, -⟩ := (isNormalizedBlowUp_iff J f).mp hf
  have : TauCeti.AlgebraicGeometry.IsNormalScheme Z := ⟨fun _ => inferInstance, hZn⟩
  have hemb : IsOpenImmersion X.embedding.left := X.embedding_isOpenImmersion
  have : IsIso (f ∣_ X.embedding.left.opensRange) :=
    hf.isIso_restrict X.embedding.left.opensRange fun x hx => hT x hx
  exact X.exists_of_action f X.embedding.left.opensRange rfl act hact

end HodgeAtoms
