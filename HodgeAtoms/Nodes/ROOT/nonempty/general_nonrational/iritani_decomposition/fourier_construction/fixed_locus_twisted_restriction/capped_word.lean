module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_endpoint.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.point_continuous_map_comp

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
local notation "Poly(" A ")" => Polynomial (OrdinaryCohomologyRing A ℂ)
set_option quotPrecheck false
local notation "pb(" f ")" => (ordinaryCohomologyPullback ℂ f).toRingHom
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "pt(" f "," z ")" => (((Over.Hom.left f).app ⟨op S⟩).toFunctor.obj z).down.as
set_option backward.isDefEq.respectTransparency false

/-- The two evaluation squares on complex objects suffice for the capped
word recursion. In particular one needs no scheme map between the two
coarse presentations. -/
theorem bigJFixed_capped_word {F W R : Over S} {n s : ℕ}
    {I : Type} [Fintype I] (deg : I → ℕ) (u : Fin n ↪ Fin s)
    (v : List I) (l : Fin n) (hl : l.val = v.length)
    (L : Fin n → Over S) (r : W ⟶ R) (a : W ⟶ L l) (b : R ⟶ F)
    {H D : StackOver S} (hH : IsSeparatedDMFiniteType H) (hD : IsSeparatedDMFiniteType D)
    {MH MD : Over (AlgSpace.ofScheme.obj S)}
    (πH : StackOver.Hom H (StackOver.ofAlgSpace MH))
    (hcH : coarseModuliSpaceDMStack H hH.1 hH.2.1 hH.2.2 MH.left πH.left)
    (πD : StackOver.Hom D (StackOver.ofAlgSpace MD))
    (hcD : coarseModuliSpaceDMStack D hD.1 hD.2.1 hD.2.2 MD.left πD.left)
    (h : StackOver.Hom H Rep(W)) (g : StackOver.Hom D Rep(R))
    (cH : Fin s → StackOver.Hom H Rep(F)) (cD : Fin s → StackOver.Hom D Rep(F))
    (p : Fin s → (R ⟶ F))
    (hpH : ∀ i z, pt(h,z) ≫ r.left ≫ (p i).left = pt(cH i,z))
    (hpD : ∀ i z, pt(g,z) ≫ (p i).left = pt(cD i,z))
    (hb : ∀ z, pt(g,z) ≫ b.left = pt(cD (u l),z)) :
    let K := complexAlgebraicSpaceRealization.obj MH
    let B := complexAlgebraicSpaceRealization.obj MD
    let eh := fun (Z : Over S) (f : StackOver.Hom H Rep(Z)) =>
      (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hH πH hcH f).val).hom
    let ed := fun (Z : Over S) (f : StackOver.Hom D Rep(Z)) =>
      (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hD πD hcD f).val).hom
    ∀ (A : ∀ j, Poly(ComplexPoint (L j))) (x : Fin n → Poly(K)) (y : Fin n → Poly(B)),
    (∃ f : StackOver.Hom H Rep(L l), (∀ z, pt(h,z) ≫ a.left = pt(f,z)) ∧
      x l = (A l).map pb(eh (L l) f)) →
    (∀ j, l < j → ∃ (q : R ⟶ L j) (f : StackOver.Hom H Rep(L j)) (t : StackOver.Hom D Rep(L j)),
      (∀ z, pt(h,z) ≫ r.left ≫ q.left = pt(f,z)) ∧ (∀ z, pt(g,z) ≫ q.left = pt(t,z)) ∧
      x j = (A j).map pb(eh (L j) f) ∧ y j = (A j).map pb(ed (L j) t)) →
    ∀ (free : Fin s → Poly(ComplexPoint F)) (dual : I → OrdinaryCohomologyRing (ComplexPoint F) ℂ)
      (ev : Poly(K) → Laur) (tail : Poly(B) → Laur) (arm : I → Laur),
    (∀ P Q : Poly(ComplexPoint R),
      ev ((P.map pb(Point.continuousMap r) * (A l).map pb(Point.continuousMap a) *
        Q.map pb(Point.continuousMap r)).map pb(eh W h)) =
        ∑ i, (-1 : ℤ)^deg i • (arm i *
          tail ((P * Polynomial.C (ordinaryCohomologyPullback ℂ (Point.continuousMap b) (dual i)) *
            Q).map pb(ed R g)))) →
    let wordH := Function.extend u
      (fun j => v[j.val]?.elim (x j) (fun i =>
        Polynomial.C (ordinaryCohomologyPullback ℂ (eh F (cH (u j))) (dual i))))
      (fun i => (free i).map pb(eh F (cH i)))
    let wordD := fun i => Function.extend u
      (fun j => (v ++ [i])[j.val]?.elim (y j) (fun z =>
        Polynomial.C (ordinaryCohomologyPullback ℂ (ed F (cD (u j))) (dual z))))
      (fun j => (free j).map pb(ed F (cD j)))
    ev (List.ofFn wordH).prod =
      ∑ i, (-1 : ℤ)^deg i • (arm i * tail (List.ofFn (wordD i)).prod) := by
  intro K B eh ed A x y hx hxy free dual ev tail arm diag wordH wordD
  have cmp {Z : Over S} (q : R ⟶ Z) (f : StackOver.Hom H Rep(Z))
      (eq : ∀ z, pt(h,z) ≫ r.left ≫ q.left = pt(f,z)) :
      eh Z f = (Point.continuousMap q).comp ((Point.continuousMap r).comp (eh W h)) := by
    have e : eh Z f = (Point.continuousMap (r ≫ q)).comp (eh W h) :=
      (bigJFixed_branch_endpoint hH πH hcH (r ≫ q) f).2 h eq
    rw [e,Point_continuousMap_comp]
    rfl
  refine bigJFixed_diagonal_word (F := TopCat.of (ComplexPoint F)) (H := K) (D := B)
    (W := TopCat.of (ComplexPoint W)) (R := TopCat.of (ComplexPoint R)) deg u v l hl
    (fun j => TopCat.of (ComplexPoint (L j))) (Point.continuousMap r) (Point.continuousMap a)
    (Point.continuousMap b) (eh W h) (ed R g) (fun i => eh F (cH i)) (fun i => ed F (cD i))
    (fun i => Point.continuousMap (p i)) (fun i => cmp _ _ (hpH i))
    (fun i => (bigJFixed_branch_endpoint hD πD hcD (p i) (cD i)).2 g (hpD i))
    ((bigJFixed_branch_endpoint hD πD hcD b (cD (u l))).2 g hb)
    A x y ?_ ?_ free dual ev tail arm diag
  · obtain ⟨f,hf,eq⟩ := hx
    have hh : eh (L l) f = (Point.continuousMap a).comp (eh W h) :=
      (bigJFixed_branch_endpoint hH πH hcH a f).2 h hf
    rw [eq,hh]
  · intro j hj
    obtain ⟨q,f,t,hf,ht,e₁,e₂⟩ := hxy j hj
    have hh : ed (L j) t = (Point.continuousMap q).comp (ed R g) :=
      (bigJFixed_branch_endpoint hD πD hcD q t).2 g ht
    exact ⟨Point.continuousMap q,by rw [e₁,cmp q f hf],by rw [e₂,hh]⟩

end HodgeAtoms
