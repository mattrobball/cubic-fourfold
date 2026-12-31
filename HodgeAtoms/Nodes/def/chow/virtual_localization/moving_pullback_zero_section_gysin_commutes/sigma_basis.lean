module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import StacksFrontier.AlgebraicGeometry.Etale.ElementaryNeighborhood.ProjectiveSectionsAlongFibre
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.GenusDisjointUnion
import TauCeti.AlgebraicGeometry.Limits.Coproduct
public import Mathlib.LinearAlgebra.Basis.Fin

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Bases of the same size on all components of a coproduct give a basis
of the pullback over the ring of functions of the coproduct. -/
theorem sigmaFrameBasis {ι : Type} {X : Scheme.{0}} (Y : ι → Scheme.{0})
    (g : ∀ i, Y i ⟶ X) (F : X.Modules) {r : ℕ}
    (b : ∀ i, Module.Basis (Fin r) Γ(Y i, ⊤) Γ((Scheme.Modules.pullback (g i)).obj F, ⊤)) :
    Nonempty (Module.Basis (Fin r) Γ((∐ Y : Scheme.{0}), ⊤)
      Γ((Scheme.Modules.pullback (Sigma.desc g)).obj F, ⊤)) := by
  classical
  let M := (Scheme.Modules.pullback (Sigma.desc g)).obj F
  let q (z : Γ(M, ⊤)) (i : ι) :=
    (componentSectionIso Y g F i).hom
      (M.presheaf.map (homOfLE (le_top : Sigma.ι Y i ''ᵁ ⊤ ≤ ⊤)).op z)
  have hq : Function.Bijective q := componentSectionMap_bijective Y g F
  let a (z : Γ((∐ Y : Scheme.{0}), ⊤)) (i : ι) := (Sigma.ι Y i).appTop z
  have ha : Function.Bijective a := by
    apply sections_bijective_of_disjoint_cover Y (Sigma.ι Y)
      (TauCeti.AlgebraicGeometry.sigmaι_jointly_surjective Y) _ ⊤
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hx hy =>
      (show _ ∈ (⊥ : (∐ Y).Opens) from (disjoint_opensRange_sigmaι Y i j hij).le_bot
        (show _ ∈ (Sigma.ι Y i).opensRange ⊓ (Sigma.ι Y j).opensRange from ⟨hx,hy⟩))
  let e := Equiv.ofBijective a ha
  let f : Γ(M, ⊤) ≃ (Fin r → Γ((∐ Y : Scheme.{0}), ⊤)) :=
    (Equiv.ofBijective q hq).trans
      ((Equiv.piCongrRight fun i => (b i).equivFun.toEquiv).trans
        ((Equiv.piComm (fun i (_ : Fin r) => ↥Γ(Y i, ⊤))).trans
          (Equiv.piCongrRight fun _ => e.symm)))
  have ef (z : Γ(M, ⊤)) (k : Fin r) (i : ι) :
      (Sigma.ι Y i).appTop (f z k) = (b i).equivFun (q z i) k :=
    congrFun (e.apply_symm_apply (fun j => (b j).equivFun (q z j) k)) i
  refine ⟨Module.Basis.ofEquivFun ({ f with map_add' := ?_, map_smul' := ?_ } :
    Γ(M, ⊤) ≃ₗ[Γ((∐ Y : Scheme.{0}), ⊤)] (Fin r → Γ((∐ Y : Scheme.{0}), ⊤)))⟩
  · intro x y
    funext k
    apply ha.1
    funext i
    change (Sigma.ι Y i).appTop (f (x+y) k) = (Sigma.ι Y i).appTop (f x k + f y k)
    rw [map_add (Sigma.ι Y i).appTop.hom, ef, ef, ef]
    simp [q]
  · intro c x
    funext k
    apply ha.1
    funext i
    let j := Sigma.ι Y i
    have hs : q (c • x) i = j.appTop c • q x i := by
      have hc := componentSectionMap_smul Y g F (𝟙 (∐ Y)) j (𝟙 (∐ Y)) rfl c x
      simpa only [Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.id_apply] using hc
    change (Sigma.ι Y i).appTop (f (c • x) k) = (Sigma.ι Y i).appTop (c * f x k)
    rw [map_mul, ef, ef, hs, map_smul]
    rfl
end HodgeAtoms.Stack
