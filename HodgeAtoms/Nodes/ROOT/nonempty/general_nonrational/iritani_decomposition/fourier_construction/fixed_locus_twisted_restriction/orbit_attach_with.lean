module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_pull
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option quotPrecheck false

set_option cleanup.letToHave false in
/-- Extend the equivariant normalization and its surviving evaluations
while retaining a property of the very same restrictions. It suffices to
check this property on the composites from the chosen cut. -/
theorem bigJFixed_orbit_attach_with {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (Y : SmoothProjectiveComplexVariety) (n k h : ℕ) (m : Fin (n+2) → ℕ)
    (u : Fin (n+1) ↪ Fin (m 0)) (v : ∀ w : Fin (n+1), Fin (m w.succ))
    (c : Fin k → Fin (n+2)) (a : ∀ j, Fin (m (c j)))
    (C : Fin h → Fin (n+1)) (A : ∀ j, Fin (m (C j).castSucc))
    (l : Fin h) (e : OneNodeMarks l (v (Fin.last n)) ≃ Fin k)
    (hl : (⟨(C l).castSucc,A l⟩ : Σ i, Fin (m i)) = ⟨0,u (Fin.last n)⟩)
    (hinl : ∀ t : {t // t ≠ l},
      (⟨(C t.val).castSucc,A t.val⟩ : Σ i, Fin (m i)) = ⟨c (e (.inl t)),a (e (.inl t))⟩)
    (hinr : ∀ t : {t // t ≠ v (Fin.last n)},
      (⟨Fin.last (n+1),t.val⟩ : Σ i, Fin (m i)) = ⟨c (e (.inr t)),a (e (.inr t))⟩) :
    let I := StackInGroupoids.Hom Q.X (schemeStack Y.scheme)
    ∀ (T : I → D[Q.X]) (y : ∀ i, Fin (m i) → I) (z : Fin k → I) (z' : Fin h → I)
      (_cells : ∀ i, Nonempty Cell(Q.X,schemeStack Y.scheme;z' i,y (C i).castSucc (A i)))
      (A₀ B' : D[Q.X]) (B : Fin (n+2) → D[Q.X])
      (w : ∀ i (s : I), Cell(Q.X,schemeStack Y.scheme;z i,s) → (A₀ ⟶ T s))
      (w' : ∀ i (s : I), Cell(Q.X,schemeStack Y.scheme;z' i,s) → (B' ⟶ T s))
      (b : ∀ i j (s : I), Cell(Q.X,schemeStack Y.scheme;y i j,s) → (B i ⟶ T s))
      (t : Fin (n+1) → I)
      (L : ∀ j, Cell(Q.X,schemeStack Y.scheme;y 0 (u j),t j))
      (R : ∀ j, Cell(Q.X,schemeStack Y.scheme;y j.succ (v j),t j))
      (x : A₀ ⟶ A₀) (x' : B' ⟶ B') (d : ∀ i, B i ⟶ B i) (opZ : ∀ j, T (t j) ⟶ T (t j))
      (res' : ∀ i : Fin (n+1), B' ⟶ B i.castSucc),
    let left := fun r => b 0 (u r) (t r) (L r)
    let right := fun r => b r.succ (v r) (t r) (R r)
    bigJFixed_equivariant_normalization (fun i : Fin (n+1) => B i.castSucc)
      (fun r : Fin n => T (t r.castSucc)) x' (fun i => d i.castSucc)
      (fun r => opZ r.castSucc) res' (fun r => left r.castSucc) (fun r => right r.castSucc) →
    (∀ i s (ε : Cell(Q.X,schemeStack Y.scheme;z' i,s))
        (η : Cell(Q.X,schemeStack Y.scheme;y (C i).castSucc (A i),s)),
        w' i s ε = res' (C i) ≫ b (C i).castSucc (A i) s η) →
    ∀ P : (∀ i, A₀ ⟶ B i) → Prop,
    (∀ ξ : Cell(Q.X,schemeStack Y.scheme;z' l,t (Fin.last n)),
      let v' := w' l (t (Fin.last n)) ξ
      ∃ (lft : A₀ ⟶ B') (r : A₀ ⟶ B (Fin.last (n+1))) (δ : T (t (Fin.last n)) ⟶ A₀⟦(1 : ℤ)⟧),
        (∀ sf : ∀ i, A₀ ⟶ B i, (∀ i : Fin (n+1), sf i.castSucc = lft ≫ res' i) →
          sf (Fin.last (n+1)) = r → P sf) ∧
        bigJFixed_cut_squares lft r v' (right (Fin.last n)) δ x x' (d (Fin.last (n+1))) (opZ (Fin.last n)) ∧
        Triangle.mk (biprod.lift lft r) ((biprod.fst : B' ⊞ B (Fin.last (n+1)) ⟶ B') ≫ v' -
          (biprod.snd : B' ⊞ B (Fin.last (n+1)) ⟶ B (Fin.last (n+1))) ≫ right (Fin.last n))
          δ ∈ distTriang D[Q.X] ∧
        (∀ (j : {j // j ≠ l}) s (ε : Cell(Q.X,schemeStack Y.scheme;z (e (.inl j)),s))
          (η : Cell(Q.X,schemeStack Y.scheme;z' j.val,s)),
          w (e (.inl j)) s ε = lft ≫ w' j.val s η) ∧
        (∀ (j : {j // j ≠ v (Fin.last n)}) s (ε : Cell(Q.X,schemeStack Y.scheme;z (e (.inr j)),s))
          (η : Cell(Q.X,schemeStack Y.scheme;y (Fin.last (n+1)) j.val,s)),
          w (e (.inr j)) s ε = r ≫ b (Fin.last (n+1)) j.val s η)) →
    ∃ sf : ∀ i, A₀ ⟶ B i, P sf ∧ bigJFixed_equivariant_normalization B (fun r => T (t r)) x d opZ sf left right ∧
      ∀ i s (ε : Cell(Q.X,schemeStack Y.scheme;z i,s))
        (η : Cell(Q.X,schemeStack Y.scheme;y (c i) (a i),s)),
        w i s ε = sf (c i) ≫ b (c i) (a i) s η := by
  intro I T y z z' cells A₀ B' B w w' b t L R x x' d opZ res' left right tri' sur' P step
  let M := fun i : Fin (n+1) => m i.castSucc
  have hl' : (⟨C l, A l⟩ : Σ i : Fin (n+1), Fin (m i.castSucc)) = ⟨0, u (Fin.last n)⟩ :=
    bigJFixed_prefix_mark_eq (κ := fun i => Fin (m i)) (j := 0) hl
  obtain ⟨⟨ζ⟩, hnode⟩ := Eq.subst
    (motive := fun q : Σ i : Fin (n+1), Fin (m i.castSucc) =>
      Nonempty Cell(Q.X,schemeStack Y.scheme;
        z' l, y q.1.castSucc q.2) ∧
      ∀ (ε : Cell(Q.X,schemeStack Y.scheme;
          z' l, t (Fin.last n)))
        (η : Cell(Q.X,schemeStack Y.scheme; y q.1.castSucc q.2, t (Fin.last n))),
        w' l (t (Fin.last n)) ε = res' q.1 ≫ b q.1.castSucc q.2 (t (Fin.last n)) η)
    hl' ⟨cells l, fun ε η => sur' l (t (Fin.last n)) ε η⟩

  obtain ⟨lft,r,δ₀,keep,sq,tri₀,sl,sr⟩ := step (ζ ≪≫ L (Fin.last n))
  obtain ⟨sf,hs,hlast,tri⟩ := bigJFixed_equivariant_step B (fun r => T (t r))
    x x' d opZ res' left right lft r _ (hnode (ζ ≪≫ L (Fin.last n)) (L (Fin.last n))) sq tri₀ tri'
  refine ⟨sf,keep sf hs hlast,tri,?_⟩
  intro l' σ ε η
  obtain ⟨o, rfl⟩ := e.surjective l'
  rcases o with o | o
  · obtain ⟨⟨ζ'⟩, hq⟩ := Eq.subst
      (motive := fun q : Σ i, Fin (m i) =>
        Nonempty Cell(Q.X,schemeStack Y.scheme;
          z' o.val, y q.1 q.2) ∧
        ∀ (σ : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
          (ε' : Cell(Q.X,schemeStack Y.scheme;
            z' o.val, σ))
          (η' : Cell(Q.X,schemeStack Y.scheme; y q.1 q.2, σ)),
          lft ≫ w' o.val σ ε' = sf q.1 ≫ b q.1 q.2 σ η')
      (hinl o) ⟨cells o.val, fun σ ε' η' =>
        (congrArg (fun φ => lft ≫ φ) (sur' o.val σ ε' η')).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (fun φ => φ ≫ b (C o.val).castSucc (A o.val) σ η') (hs (C o.val)).symm))⟩
    exact (sl o σ ε (ζ' ≪≫ η)).trans (hq σ (ζ' ≪≫ η) η)
  · exact Eq.subst
      (motive := fun q : Σ i, Fin (m i) =>
        ∀ (σ : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
          (ε : Cell(Q.X,schemeStack Y.scheme; z (e (.inr o)), σ))
          (η' : Cell(Q.X,schemeStack Y.scheme; y q.1 q.2, σ)),
          w (e (.inr o)) σ ε = sf q.1 ≫ b q.1 q.2 σ η')
      (hinr o) (fun σ ε η' => (sr o σ ε η').trans
        (congrArg (fun φ => φ ≫ b (Fin.last (n+1)) o.val σ η') hlast.symm)) σ ε η

end HodgeAtoms.Stack
