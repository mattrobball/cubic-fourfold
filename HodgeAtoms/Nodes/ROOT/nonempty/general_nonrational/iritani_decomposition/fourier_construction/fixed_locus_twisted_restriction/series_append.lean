module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_append

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)


open CategoryTheory.Pretriangulated


/-- A comparison for the prefix extends to any indexing of the
given centre and arms, by restricting that indexing to the prefix. -/
theorem bigJFixed_series_append {Q : StackInGroupoids.{0}} {n : ℕ} {I : Type*}
    {X U A : D[Q]} {src : Prop} {B : Fin (n+2) → D[Q]} {C : BigJFixedBasedPiece X (B 0)}
    (R : ∀ j : Fin (n+1), BigJFixedBasedPiece X (B j.succ))
    (F : BigJFixedBasedPiece X U) {E : BigJFixedBasedPiece X A}
    (s : I → ∀ X : D[Q], X ⟶ X) (L : Fin (n+1) → I → D[Q])
    (nat : ∀ ι {X Y : D[Q]} (f : X ⟶ Y), s ι X ≫ f = f ≫ s ι Y)
    (last : (R (Fin.last n)).P.IsGE (-1)) (first : E.P.IsGE (-1))
    (tr : Triangle.mk (R (Fin.last n)).p (R (Fin.last n)).t (R (Fin.last n)).m ∈ distTriang D[Q])
    (reg : src → ∀ d : E.P ⟶ E.P, ∃ z : ℤ, IsIso (𝟙 E.P + z • d) ∧ IsIso (𝟙 E.P + (1-z) • d))
    {res : ∀ i, U ⟶ B i} {r₁ : ∀ i : Fin (n+1), A ⟶ B i.castSucc}
    {a : U ⟶ A} {b : U ⟶ B (Fin.last (n+1))}
    (hs : ∀ i : Fin (n+1), res i.castSucc = a ≫ r₁ i) (hb : res (Fin.last (n+1)) = b)
    (step : bigJFixed_based_cut s (L (Fin.last n)) F.p F.t F.l F.ψ E.p E.t E.l E.ψ
      (R (Fin.last n)).t (R (Fin.last n)).l (R (Fin.last n)).ψ (R (Fin.last n)).m a b)
    (ih : bigJFixed_based_series src (fun i => B i.castSucc) C (fun j => R j.castSucc)
      E s (fun j => L j.castSucc) r₁) :
    bigJFixed_based_series src B C R F s L res := by
  refine (bigJFixed_based_series_iff ..).mpr fun D hC hR => ?_
  have h := (bigJFixed_based_series_iff ..).mp ih (fun i => D i.castSucc) hC
    (fun j => hR j.castSucc)
  have he : D (Fin.last (n+1)) = R (Fin.last n) := hR (Fin.last n)
  refine bigJFixed_based_append src (fun i => (D i).P) (fun i => (D i).G)
    (fun i => (D i).t) (fun i => (D i).l) (fun i => (D i).ψ)
    (fun i => (D i).p) (fun i => (D i).m) s L nat ?_ ?_ first ?_ reg hs hb ?_ h
  · exact fun M N hm hn => DerivedCategory.TStructure.t.isGE₂ _
      (binaryBiproductTriangle_distinguished M N) (-1) hm hn
  · rw [he]
    exact last
  · rw [he]
    exact tr
  · rw [he]
    exact step

end HodgeAtoms.Stack
