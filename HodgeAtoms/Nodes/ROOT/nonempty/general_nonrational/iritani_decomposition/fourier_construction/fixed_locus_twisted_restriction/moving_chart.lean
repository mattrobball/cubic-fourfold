module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_tangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scalar_jet
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.refinement_jet

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- Choose a torsion label on the stable fibre. In every ambient family
preserving this branch and attachment the two projections of the common
chart differ on a dual number test, even after mapping to the node model. -/
theorem bigJFixed_moving_chart (Y : Over S) [IsSeparated Y.hom] [ModObj (T).X Y]
    {n : ℕ} (ξ : MarkedMapObject Y.hom (𝟙 S) n) (hs : ξ.of.obj.IsStableMap)
    (Q : Over S) [IsIntegral Q.left] [UniversallyOpen Q.hom]
    [LocallyOfFiniteType Q.hom] [IsSeparated Q.hom]
    (j : Q.left ⟶ ξ.of.obj.curve.total) [Mono j] (hj : j ≫ ξ.of.obj.curve.toBase = Q.hom)
    (f : Q ⟶ Y) (hf : j ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left)
    (hm : f ∉ (fixedPointFunctor (T).X Y).obj (op Q)) :
    let A := TargetPresheafAction.ofModObj T Y
    ∃ g : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder g ∧
    ∀ φ : ξ.of.obj.curve ≅ ξ.of.obj.curve,
      φ.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) g).hom →
    ∀ e : Q.left ⟶ Q.left, e ≫ j = j ≫ φ.hom.hom →
    ∀ s : S ⟶ Q.left, s ≫ Q.hom = 𝟙 _ → s ≫ e = s →
    ∀ {X W Z : Scheme.{0}} (k : Q.left ⟶ X) [Mono k] (σ : X ⟶ X), e ≫ k = k ≫ σ →
    ∀ (r : W ⟶ X) [Etale r] (ψ : W ⟶ Z) [Etale ψ] (w : S ⟶ W), w ≫ r = s ≫ k →
    let D := Spec (.of (TrivSqZeroExt ℂ ℂ))
    let i := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
    let p := pullback.fst (r ≫ σ) r
    let q := pullback.snd (r ≫ σ) r
    ∃ (v : D ⟶ Q.left) (u : D ⟶ pullback (r ≫ σ) r),
      v ≫ Q.hom = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom ℂ ℂ)) ∧ i ≫ v = s ∧
      i ≫ u ≫ p = w ∧ i ≫ u ≫ q = w ∧
      u ≫ p ≫ r = v ≫ k ∧ u ≫ q ≫ r = v ≫ e ≫ k ∧
      u ≫ p ≫ ψ ≠ u ≫ q ≫ ψ := by
  intro A
  obtain ⟨g,hg,test⟩ := bigJFixed_moving_tangent Y ξ hs Q j hj f hf hm
  refine ⟨g,hg,?_⟩
  intro φ lift e he s hq se X W Z k _ σ ek r _ ψ _ w hw D i p q
  obtain ⟨N,a,base,pt,mv⟩ := test φ lift e he s hq se
  let : Module (MulOpposite ℂ) N := Module.compHom N (RingEquiv.toOpposite ℂ).symm.toRingHom
  let : IsCentralScalar ℂ N := ⟨fun _ _ => rfl⟩
  obtain ⟨v,hv,hz,ne⟩ := bigJFixed_scalar_jet Q.hom s e se a base pt mv
  have fix : w ≫ r ≫ σ = w ≫ r := by
    rw [← Category.assoc,hw,Category.assoc,← ek,← Category.assoc,se]
  have red : i ≫ v ≫ k = w ≫ r := by rw [← Category.assoc,hz,hw]
  have : IsFirstOrderThickening i := IsFirstOrderThickening.SpecMap_fstHom (R := ℂ) (M := ℂ)
  obtain ⟨u,hu,up,uq,_,det⟩ := bigJFixed_refinement_jet i r ψ σ w fix (v ≫ k) red
  refine ⟨v,u,hv,hz,?_,?_,up,?_,?_⟩
  · rw [← Category.assoc,hu]; exact pullback.lift_fst _ _ _
  · rw [← Category.assoc,hu]; exact pullback.lift_snd _ _ _
  · rw [uq,Category.assoc,ek]
  · intro eq
    apply ne
    apply (cancel_mono k).mp
    rw [Category.assoc,ek,← Category.assoc]
    exact (det.mp eq).symm

end HodgeAtoms
