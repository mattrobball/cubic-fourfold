module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_interface
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.singular_section
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_smooth_collision
import TauCeti.AlgebraicGeometry.Noetherian

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj
open TauCeti TauCeti.NodeAlgebra IsLocalRing
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- A detecting torsion symmetry at a moving branch and the identity on
the adjacent branch give a smooth local decomposition of the whole family
through the specified attachment. -/
theorem bigJFixed_interface_cut (Y : Over S) [IsSeparated Y.hom] [ModObj (T).X Y]
    {n : ℕ} (ξ : MarkedMapObject Y.hom (𝟙 S) n) (hs : ξ.of.obj.IsStableMap)
    (Q : Over S) [IsIntegral Q.left] [Smooth Q.hom]
    [IsSeparated Q.hom]
    (j : Q.left ⟶ ξ.of.obj.curve.total) [Mono j] (hj : j ≫ ξ.of.obj.curve.toBase = Q.hom)
    (f : Q ⟶ Y) (hf : j ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left)
    (B : Over S) [IsIntegral B.left] [Nontrivial B.left] [Smooth B.hom] [IsSeparated B.hom]
    (t : S ⟶ B.left) (ht : t ≫ B.hom = 𝟙 _)
    (hm : f ∉ (fixedPointFunctor (T).X Y).obj (op Q)) :
    let A := TargetPresheafAction.ofModObj T Y
    ∃ g : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder g ∧
    ∀ φ : ξ.of.obj.curve ≅ ξ.of.obj.curve,
      φ.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) g).hom →
    ∀ e : Q.left ⟶ Q.left, e ≫ j = j ≫ φ.hom.hom →
    ∀ s : S ⟶ Q.left, s ≫ Q.hom = 𝟙 _ → s ≫ e = s →
    ∀ {R : Type} [CommRing R] [IsNoetherianRing R] (base : Spec (.of R) ⟶ S) (r : S ⟶ Spec (.of R)),
    r ≫ base = 𝟙 _ →
    ∀ {X : Scheme.{0}} (π : X ⟶ Spec (.of R)) [PrestableFamily π] (hg : Stack.GenusZero π)
      (b : Q.left ⟶ X) [Mono b] (k : B.left ⟶ X) [Mono k],
    b ≫ π = Q.hom ≫ r → k ≫ π = B.hom ≫ r →
    ∀ σ : X ≅ X, σ.hom ≫ π = π → e ≫ b = b ≫ σ.hom → k ≫ σ.hom = k →
    s ≫ b = t ≫ k → (s ≫ b) (closedPoint ℂ) ∉ π.smoothLocus →
    ∃ (L : Type) (_ : CommRing L) (_ : IsNoetherianRing L) (_ : ConnectedSpace (Spec (.of L)))
      (v : Spec (.of L) ⟶ Spec (.of R)), Smooth v ∧
      ∃ (Z : Scheme.{0}) (p : Z ⟶ X) (q : Z ⟶ Spec (.of L))
        (t : Spec (.of L) ⟶ Z) (U : Fin 2 → Z.Opens),
        IsPullback p q π v ∧
        (s ≫ b) (closedPoint ℂ) ∈ Set.range (t ≫ p) ∧ t ≫ q = 𝟙 _ ∧
        (∀ w, QuasiCompact (U w).ι) ∧ Disjoint (U 0 : Set Z) (U 1) ∧
        (U 0 : Set Z) ∪ U 1 = (Set.range t)ᶜ ∧
        let X := fun w => (U w).ι.ker.subscheme
        let i := fun w => (U w).ι.ker.subschemeι
        ∃ l : ∀ w, Spec (.of L) ⟶ X w, (∀ w, l w ≫ i w = t) ∧
          IsPullback (l 0) (l 1) (i 0) (i 1) ∧ IsPushout (l 0) (l 1) (i 0) (i 1) ∧
          ∀ w, ∃ _ : PrestableFamily (i w ≫ q), Stack.GenusZero (i w ≫ q) ∧
            Set.range (l w) ⊆ (i w ≫ q).smoothLocus ∧
            (∃ e : (U w).toScheme ⟶ X w, IsOpenImmersion e ∧ e ≫ i w = (U w).ι ∧
              Set.range e = (Set.range (l w))ᶜ) ∧
            ∀ {H : Scheme.{0}} (g : H ⟶ Spec (.of L)),
              (pullback.fst (pullback.fst q g) (U w).ι).ker = (i w).ker.comap (pullback.fst q g) := by
  intro A
  obtain ⟨g,hg,test⟩ := bigJFixed_family_interface Y ξ hs Q j hj f hf B t ht hm
  refine ⟨g,hg,?_⟩
  intro φ lift e he s hq se R _ _ base r split X π hπ gen b _ k _ hb hk σ hσ eb ks meet sing
  let : X.Over (Spec (.of R)) := ⟨π⟩
  letI : PrestableFamily (X ↘ Spec (.of R)) := hπ
  haveI : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr inferInstance
  obtain ⟨L,_,_,_,C,_,_,p,pb,D,d,hd,hx⟩ :=
    test φ lift e he s hq se base r split π b k hb hk σ hσ eb ks meet sing
  obtain ⟨M,_,a,W,_,_,u,δ,ha,pu,sec,_,_,x,hx⟩ :=
    bigJFixed_singular_section (R := R) (L := L) pb d hd hx
  have : IsNoetherianRing M :=
    isLocallyNoetherian_Spec.mp (LocallyOfFiniteType.isLocallyNoetherian a)
  obtain ⟨K,_,_,y,hy⟩ := Stack.exists_spec_isAlgClosed _ x
  obtain ⟨N,_,_,conn,v,z,hv,hz,Z,w,q,τ,U,pw,hw,rest⟩ :=
    bigJFixed_smooth_cut (Stack.GenusZero.of_isPullback pu gen) δ sec y
  refine ⟨N, inferInstance, inferInstance, conn, v ≫ a, inferInstance,
    Z, w ≫ u, q, τ, U, pw.paste_horiz pu, ⟨z (closedPoint K), ?_⟩, rest⟩
  have hit : z ≫ τ ≫ w ≫ u = y ≫ δ ≫ (W.singularLocus M).subschemeι ≫ u := by
    rw [← Category.assoc τ,hw,← hz]
    simp only [Category.assoc]
  rw [← Scheme.Hom.comp_apply,hit,Scheme.Hom.comp_apply,hy]
  exact hx

end HodgeAtoms
