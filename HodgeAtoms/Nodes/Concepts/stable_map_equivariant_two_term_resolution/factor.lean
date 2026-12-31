module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.sums
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.recover
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.orbit_compare

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- For a finite scalar expansion of a conjugate satisfying the unit and iterated
conjugation identities, independence on both products and closure under twisting and
binary sums give a factorization by a single intertwiner killed by the differential. -/
theorem orbitFactorOfExpansion {C E Z : Type*} [Category* C] [Category* E] [Category* Z]
    [Preadditive C] [Preadditive E] [Preadditive Z] [HasBinaryBiproducts C]
    (P A : C ⥤ E) (U : E ⥤ C) (M D R : E ⥤ Z)
    [P.Additive] [A.Additive] [U.Additive] [M.Additive] [D.Additive] [R.Additive]
    (Q : C → Prop) (hQ : ∀ {X Y}, Q X → Q Y → Q (X ⊞ Y))
    (L : C → Type*) (u : ∀ {N}, L N → (P.obj N ≅ A.obj N))
    (join : ∀ (X Y : C) (m : L X) (n : L Y), ∃ z : L (X ⊞ Y),
        P.map biprod.fst ≫ (u m).hom = (u z).hom ≫ A.map biprod.fst ∧
        P.map biprod.snd ≫ (u n).hom = (u z).hom ≫ A.map biprod.snd)
    {B F H : C} (hB : Q B) (b : L B) (l : L F) (r : L H)
    (d : F ⟶ H) (hd : P.map d ≫ (u r).hom = (u l).hom ≫ A.map d)
    (v : B ⟶ F) (hv : v ≫ d = 0)
    (he : ∀ w : B ⟶ F, U.map ((u b).hom ≫ A.map v ≫ (u l).inv) = U.map (P.map w) ↔ v = w)
    (γ : P ⋙ M ≅ P ⋙ R) (δ : P ⋙ D ≅ A ⋙ R)
    (hx : let x := (u b).hom ≫ A.map v ≫ (u l).inv
          γ.inv.app B ≫ M.map x ≫ γ.hom.app F =
          R.map (u b).hom ≫ δ.inv.app B ≫ D.map x ≫ δ.hom.app F ≫ R.map (u l).inv)
    {I : Type} (c : I → (𝟭 E ≅ 𝟭 E)) (z y : I → (𝟭 Z ≅ 𝟭 Z))
    (hu : ∀ i N, U.map ((c i).hom.app N) = 𝟙 (U.obj N))
    (ho : ∀ i N, D.map ((c i).hom.app N) = (z i).hom.app (D.obj N))
    (hi : ∀ i N, R.map ((c i).hom.app N) = (y i).hom.app (R.obj N))
    (hm : ∀ i N, M.map ((c i).hom.app N) = (z i).hom.app (M.obj N) ≫ (y i).hom.app (M.obj N))
    (ht : ∀ i, ∃ e : L B, (u e).hom = (c i).inv.app (P.obj B) ≫ (u b).hom)
    (hex : ∃ (s : Finset I) (w : I → (B ⟶ F)),
      (u b).hom ≫ A.map v ≫ (u l).inv = ∑ i ∈ s, P.map (w i) ≫ (c i).hom.app (P.obj F))
    (hin : ∀ (s : Finset I) (w : I → (B ⟶ H)),
      (∑ i ∈ s, P.map (w i) ≫ (c i).hom.app (P.obj H)) = 0 → ∀ i ∈ s, w i = 0)
    (hout : ∀ (s : Finset I) (w : I → (P.obj B ⟶ P.obj F)),
      (∑ i ∈ s, R.map (w i) ≫ (z i).hom.app (R.obj (P.obj F))) = 0 → ∀ i ∈ s, w i = 0) :
    ∃ (N : C) (_ : Q N) (e : L N) (j : B ⟶ N) (w : N ⟶ F),
      j ≫ w = v ∧ w ≫ d = 0 ∧ P.map w ≫ (u l).hom = (u e).hom ≫ A.map w := by
  obtain ⟨s,w,hw⟩ := hex
  have hc := dmOrbitCompare P A M D R γ δ (u b) (u l) _ hx c z y ho hi hm s w hw (hout s)
  obtain ⟨hs,hz⟩ := dmOrbitRecover P A U (u b) (u l) (u r) d hd v hv he c hu s w hw (hin s)
  refine linearizedSumFactor P A Q hQ L (fun a => (u a).hom) join B F H hB b l d w s ?_ v hs
  intro i h
  obtain ⟨e,he'⟩ := ht i
  exact ⟨hz i h,e,(hc i h).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ A.map (w i)) he'.symm))⟩

end HodgeAtoms
