module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_map
import Mathlib.Topology.KrullDimension
import StacksFrontier.AlgebraicGeometry.Variety.AffineSpaceDimension

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "T" r => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin r)))
local notation "V" n => Over.mk ((AffineSpace (ULift (Fin n)) S) ↘ S)

/-- Given an open torsor for a linear action of the split torus on affine `n`-space with
quotient `B`, package it as a stable pair with parameters `(d + 1, d)` and codimension zero. -/
theorem stablePairOfOpenTorsor_marked {r : ℕ} {d : ℤ} {n : ℕ}
    (action : ModObj (M := T r) (V n))
    (linear : EdidinGrahamLinearAction S (T r) n action)
    (B : Over S)
    (separated : IsSeparated B.hom)
    (finiteType : LocallyOfFiniteType B.hom)
    (quasiCompact : QuasiCompact B.hom)
    (P : @QuotientStackObj S (T r) (V n) B _ action)
    (isOpen : IsOpenImmersion P.eps.left) :
    ∃ a : EdidinGrahamStablePair (K := K) r (d + 1) d,
      a.codim = 0 ∧ a.pair.dimension = n ∧ a.pair.quotient = B ∧
        HEq a.pair.openTorsor P ∧
        ∃ (e : a.pair.quotient ≅ B) (l : a.pair.torsorObject.E ≅ P.E),
          l.hom ≫ P.π = a.pair.torsorObject.π ≫ e.hom ∧
          a.pair.torsorObject.act.smul ≫ l.hom = (T r) ◁ l.hom ≫ P.act.smul := by
  let pair : EdidinGrahamGoodPair (T r) 0 := {
    dimension := n
    action := action
    linear := linear
    quotient := B
    separated := separated
    finiteType := finiteType
    quasiCompact := quasiCompact
    openTorsor := P
    isOpen := isOpen
    codimension := by
      have hdim : topologicalKrullDim
          ((Set.range P.eps.left)ᶜ : Set (AffineSpace (ULift.{u} (Fin n)) S)) ≤
            (n : WithBot ℕ∞) := by
        calc
          topologicalKrullDim
              ((Set.range P.eps.left)ᶜ : Set (AffineSpace (ULift.{u} (Fin n)) S))
              ≤ topologicalKrullDim (AffineSpace (ULift.{u} (Fin n)) S) :=
            topologicalKrullDim_subspace_le _ _
          _ = (n : WithBot ℕ∞) :=
            Stacks.AlgebraicGeometry.topologicalKrullDim_affineSpace_fin K n
      simpa using hdim }
  let _ := pair.action
  have : IsAffine (T r).left :=
    inferInstanceAs (IsAffine (TauCeti.DiagonalizableGroup.groupScheme K
      (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))).X.left)
  obtain ⟨classifying, hclassifies⟩ :=
    torsor_classifyingMap_exists (T r) B pair.torsorObject
  refine ⟨{
    codim := 0
    stableRange := by omega
    pair := pair
    classifying := classifying
    classifies := hclassifies
  }, rfl, rfl, rfl, HEq.rfl, Iso.refl _, Iso.refl _, ?_, ?_⟩
  · change 𝟙 P.E ≫ P.π = P.π ≫ 𝟙 B
    rw [Category.id_comp, Category.comp_id]
  · change P.act.smul ≫ 𝟙 P.E = (T r) ◁ 𝟙 P.E ≫ P.act.smul
    rw [whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- Given an open torsor for a linear action of the split torus on affine `n`-space with
quotient `B`, package it as a stable pair with parameters `(d + 1, d)` and codimension zero. -/
theorem stablePairOfOpenTorsor {r : ℕ} {d : ℤ} {n : ℕ}
    (action : ModObj (M := T r) (V n))
    (linear : EdidinGrahamLinearAction S (T r) n action)
    (B : Over S)
    (separated : IsSeparated B.hom)
    (finiteType : LocallyOfFiniteType B.hom)
    (quasiCompact : QuasiCompact B.hom)
    (P : @QuotientStackObj S (T r) (V n) B _ action)
    (isOpen : IsOpenImmersion P.eps.left) :
    ∃ a : EdidinGrahamStablePair (K := K) r (d + 1) d,
      a.codim = 0 ∧ a.pair.dimension = n ∧ a.pair.quotient = B ∧
        HEq a.pair.openTorsor P := by
  obtain ⟨a,hc,hn,hb,hp,_⟩ :=
    stablePairOfOpenTorsor_marked (d := d) action linear B separated finiteType quasiCompact P isOpen
  exact ⟨a,hc,hn,hb,hp⟩

end HodgeAtoms.Stack
