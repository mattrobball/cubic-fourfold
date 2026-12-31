module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Glue.Global
public import Hironaka.Scheme.Defs
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory

/-- Finite sequences of actual smooth-center blowups over `Spec ℂ`, with equality transports at
the endpoints and with every center disjoint from the inverse image of the specified open. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain"]
public structure HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
    (X Xprime : Scheme)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (sXprime : Xprime ⟶ Spec (CommRingCat.of ℂ))
    (hXintegral : IsIntegral X)
    (hXseparated : Scheme.IsSeparated X)
    (hXfinite : FiniteType sX)
    (hXsmooth : Smooth sX)
    (hXprimeintegral : IsIntegral Xprime)
    (hXprimeseparated : Scheme.IsSeparated Xprime)
    (hXprimefinite : FiniteType sXprime)
    (hXprimesmooth : Smooth sXprime)
    (g : Xprime ⟶ X)
    (hg : sXprime = g ≫ sX)
    (V : X.Opens) where
  length : ℕ
  vertex : Fin (length + 1) → Scheme
  structureMap : (j : Fin (length + 1)) → vertex j ⟶ Spec (CommRingCat.of ℂ)
  vertex_integral : ∀ j, IsIntegral (vertex j)
  vertex_separated : ∀ j, Scheme.IsSeparated (vertex j)
  vertex_finite_type : ∀ j, FiniteType (structureMap j)
  vertex_smooth : ∀ j, Smooth (structureMap j)
  start : vertex 0 = X
  finish : vertex (Fin.last length) = Xprime
  start_structure : start ▸ structureMap 0 = sX
  finish_structure : finish ▸ structureMap (Fin.last length) = sXprime
  step : ∀ j : Fin length, vertex (Fin.succ j) ⟶ vertex (Fin.castSucc j)
  step_over : ∀ j : Fin length,
    structureMap (Fin.succ j) = step j ≫ structureMap (Fin.castSucc j)
  center : ∀ j : Fin length, (vertex (Fin.castSucc j)).IdealSheafData
  center_nonzero : ∀ j : Fin length, center j ≠ 0
  center_closed_immersion : ∀ j : Fin length,
    IsClosedImmersion (center j).subschemeι
  center_smooth : ∀ j : Fin length,
    Smooth ((center j).subschemeι ≫ structureMap (Fin.castSucc j))
  blowup_iso : ∀ j : Fin length,
    ∃ e : vertex (Fin.succ j) ≅
      (center j).blowUp,
      e.hom ≫
        (center j).blowUpπ = step j
  composite : ∀ j : Fin (length + 1), vertex j ⟶ X
  composite_start : composite 0 = start.symm ▸ (𝟙 X)
  composite_step : ∀ j : Fin length,
    composite (Fin.succ j) = step j ≫ composite (Fin.castSucc j)
  composite_finish : finish ▸ composite (Fin.last length) = g
  centers_avoid_open : ∀ j : Fin length,
    Disjoint (Set.range (center j).subschemeι.base)
      (Set.preimage (composite (Fin.castSucc j)).base (V : Set X))
