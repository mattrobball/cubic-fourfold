module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack
import HodgeAtoms.Nodes.«def».chow.torus_character_line.action
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import Mathlib.AlgebraicGeometry.AffineSpace

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

/-- The affine line over `Spec k` with the coordinate split torus acting through
the character `χ`, as an equivariant Deligne-Mumford stack. -/
noncomputable def equivariantChowCharacterAffineLine
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
    AffineEquivariantDMStack k r := by
  letI := splitTorus_isAffineHom (K := k) r
  letI := splitTorus_flat (K := k) r
  letI := splitTorus_locallyOfFinitePresentation (K := k) r
  let split : TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)) ≅
      splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r)) :=
    (splitTorusOverSpecIso k (ULift.{u} (Fin r))).symm
  letI := characterAct split χ
  letI : IsSeparated (Over.mk ((AffineSpace (ULift (Fin 1)) (Spec (CommRingCat.of k))) ↘
      (Spec (CommRingCat.of k)))).hom :=
    inferInstanceAs (IsSeparated ((AffineSpace (ULift (Fin 1)) (Spec (CommRingCat.of k))) ↘
      (Spec (CommRingCat.of k))))
  letI : LocallyOfFiniteType (Over.mk ((AffineSpace (ULift (Fin 1)) (Spec (CommRingCat.of k))) ↘
      (Spec (CommRingCat.of k)))).hom :=
    inferInstanceAs (LocallyOfFiniteType ((AffineSpace (ULift (Fin 1)) (Spec (CommRingCat.of k))) ↘
      (Spec (CommRingCat.of k))))
  letI : QuasiCompact (Over.mk ((AffineSpace (ULift (Fin 1)) (Spec (CommRingCat.of k))) ↘
      (Spec (CommRingCat.of k)))).hom :=
    inferInstanceAs (QuasiCompact ((AffineSpace (ULift (Fin 1)) (Spec (CommRingCat.of k))) ↘
      (Spec (CommRingCat.of k))))
  exact schemeActionEquivariantChowStack
    (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))
    (Over.mk ((AffineSpace (ULift (Fin 1)) (Spec (CommRingCat.of k))) ↘
      (Spec (CommRingCat.of k)))) (𝟙 _)

end HodgeAtoms.Stack
