module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.graph_product

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T(" B "," Y ")" => Functor.obj (Over.map (Over.hom B)) Y
local notation "b(" B "," Y ")" => (Over.homMk (Over.hom Y) rfl : T(B,Y) ⟶ B)
local notation "P(" Y "," n ")" => (∏ᶜ fun _ : Fin n => Y)
local notation "pr(" B "," Y "," n "," k ")" => CategoryTheory.Functor.map (Over.map (Over.hom B)) (Pi.π (fun _ : Fin n => Y) k)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A section of a Cartesian comparison of families, compatible with a second
projection, lifts to a section on all fibre powers inducing the prescribed graph. -/
theorem exists_fibrePower_section {B C W : Over S} (n : ℕ)
    (Y : Over B.left) (Z : Over C.left) (M : Over W.left)
    {q : W ⟶ B} {r : W ⟶ C} {σ : B ⟶ W} {j : B ⟶ C}
    (hq : σ ≫ q = 𝟙 B) (hr : σ ≫ r = j)
    {u : T(W,M) ⟶ T(B,Y)} {v : T(W,M) ⟶ T(C,Z)}
    (hu : IsPullback u b(W,M) b(B,Y) q)
    (hv : IsPullback v b(W,M) b(C,Z) r)
    {s : T(B,Y) ⟶ T(W,M)} {f : T(B,Y) ⟶ T(C,Z)}
    (hs : s ≫ u = 𝟙 _) (ht : s ≫ b(W,M) = b(B,Y) ≫ σ) (hf : s ≫ v = f)
    (F : T(B,P(Y,n)) ⟶ T(C,P(Z,n)))
    (hF : F ≫ b(C,P(Z,n)) = b(B,P(Y,n)) ≫ j)
    (hp : ∀ k : Fin n, F ≫ pr(C,Z,n,k) = pr(B,Y,n,k) ≫ f) :
    ∃ (p : T(W,P(M,n)) ⟶ T(B,P(Y,n))) (p' : T(W,P(M,n)) ⟶ T(C,P(Z,n)))
      (τ : T(B,P(Y,n)) ⟶ T(W,P(M,n))),
      IsPullback p b(W,P(M,n)) b(B,P(Y,n)) q ∧
      IsPullback p' b(W,P(M,n)) b(C,P(Z,n)) r ∧
      τ ≫ p = 𝟙 _ ∧ τ ≫ p' = F ∧
      (∀ k : Fin n, p ≫ pr(B,Y,n,k) = pr(W,M,n,k) ≫ u) ∧
      (∀ k : Fin n, p' ≫ pr(C,Z,n,k) = pr(W,M,n,k) ≫ v) := by
  obtain ⟨p,pb,pu⟩ := exists_fibrePower_graph q n M Y u hu
  obtain ⟨p',pb',pv⟩ := exists_fibrePower_graph r n M Z v hv
  let a := b(B,P(Y,n))
  let t := b(W,P(M,n))
  have hw : 𝟙 _ ≫ a = (a ≫ σ) ≫ q := by rw [Category.assoc, hq, Category.comp_id, Category.id_comp]
  let τ := pb.lift (𝟙 _) (a ≫ σ) hw
  have hτ : τ ≫ p = 𝟙 _ := pb.lift_fst _ _ _
  have hπ : τ ≫ t = a ≫ σ := pb.lift_snd _ _ _
  refine ⟨p,p',τ,pb,pb',hτ,?_,pu,pv⟩
  have ht' : (τ ≫ p') ≫ b(C,P(Z,n)) = a ≫ j := by
    rw [Category.assoc, pb'.w, ← Category.assoc, hπ, Category.assoc, hr]
  have hk (k : Fin n) : τ ≫ pr(W,M,n,k) = pr(B,Y,n,k) ≫ s := by
    apply hu.hom_ext
    · rw [Category.assoc, ← pu, ← Category.assoc, hτ, Category.id_comp, Category.assoc, hs,
        Category.comp_id]
    · have hm : pr(W,M,n,k) ≫ b(W,M) = t := Over.OverMorphism.ext (by exact Over.w (Pi.π (fun _ : Fin n => M) k))
      have hy : pr(B,Y,n,k) ≫ b(B,Y) = a := Over.OverMorphism.ext (by exact Over.w (Pi.π (fun _ : Fin n => Y) k))
      rw [Category.assoc, hm, hπ, Category.assoc, ht, ← Category.assoc, hy]
  let D : Over C.left := Over.mk (a ≫ j).left
  let g : D ⟶ P(Z,n) := Over.homMk (τ ≫ p').left (congrArg Over.Hom.left ht')
  let g' : D ⟶ P(Z,n) := Over.homMk F.left (congrArg Over.Hom.left hF)
  have hgg : g = g' := by
    apply Pi.hom_ext
    intro k
    have h : (τ ≫ p') ≫ pr(C,Z,n,k) = F ≫ pr(C,Z,n,k) := by
      rw [Category.assoc, pv, ← Category.assoc, hk, Category.assoc, hf, hp]
    have he := congrArg Over.Hom.left h
    exact Over.OverMorphism.ext he
  have he := congrArg Over.Hom.left hgg
  exact Over.OverMorphism.ext he

end HodgeAtoms.Stack
