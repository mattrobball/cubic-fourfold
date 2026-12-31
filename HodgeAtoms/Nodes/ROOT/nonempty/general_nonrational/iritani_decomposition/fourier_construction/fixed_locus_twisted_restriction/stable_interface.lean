module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_persistence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nonconstant_jet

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
/-- A torsion label detecting motion on a stable branch forces the node
to persist wherever a family symmetry lifts it, fixes the attachment,
and acts trivially on the adjacent smooth branch. -/
theorem bigJFixed_stable_interface (Y : Over S) [IsSeparated Y.hom] [ModObj (T).X Y]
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
    ∀ {R : Type} [CommRing R] (a : R) (ρ : R →+* ℂ) (base : Spec (.of R) ⟶ S),
    Spec.map (CommRingCat.ofHom ρ) ≫ base = 𝟙 _ → ρ a = 0 →
    ∀ {X W : Scheme.{0}} [X.Over (Spec (.of R))] [W.Over (Spec (.of R))]
      [PrestableFamily (X ↘ Spec (.of R))] [SyntomicOfRelativeDimension 1 (W ↘ Spec (.of R))]
      (g : W ⟶ X) [Etale g] [g.IsOver (Spec (.of R))]
      (ψ : W ⟶ Spec (.of (NodeAlgebra R a))) [Etale ψ],
    ψ ≫ Spec.algebraMap R (NodeAlgebra R a) = (W ↘ Spec (.of R)) →
    ∀ (b : Q.left ⟶ X) [Mono b] (k : B.left ⟶ X) [Mono k],
    b ≫ (X ↘ Spec (.of R)) = Q.hom ≫ Spec.map (CommRingCat.ofHom ρ) →
    k ≫ (X ↘ Spec (.of R)) = B.hom ≫ Spec.map (CommRingCat.ofHom ρ) →
    ∀ σ : X ≅ X, σ.hom ≫ (X ↘ Spec (.of R)) = (X ↘ Spec (.of R)) →
    e ≫ b = b ≫ σ.hom → k ≫ σ.hom = k →
    ∀ w : S ⟶ W, w ≫ g = s ≫ b → w ≫ g = t ≫ k →
    (∀ l, coord a l ∈ (ψ (w (closedPoint ℂ))).asIdeal) →
    g (w (closedPoint ℂ)) ∉ (X ↘ Spec (.of R)).smoothLocus →
    ∃ (D : Scheme.{0}) (d : D ⟶ (X.singularLocus R).subscheme),
      Etale (d ≫ (X.singularLocus R).subschemeι ≫ (X ↘ Spec (.of R))) ∧
      g (w (closedPoint ℂ)) ∈ Set.range (d ≫ (X.singularLocus R).subschemeι) := by
  intro A
  obtain ⟨l,hl,test⟩ := bigJFixed_moving_chart Y ξ hs Q j hj f hf hm
  refine ⟨l,hl,?_⟩
  intro φ lift e he s hq se R _ a ρ base split ha X W _ _ _ _ g _ _ ψ _ h b _ k _ hb hk σ hσ eb ks w wb wk origin sing
  let i := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
  let c := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom ℂ ℂ))
  let p := pullback.fst (g ≫ σ.hom) g
  let q := pullback.snd (g ≫ σ.hom) g
  have fix : w ≫ g ≫ σ.hom = w ≫ g := by rw [← Category.assoc,wk,Category.assoc,ks]
  let z := pullback.lift w w fix
  have zp : z ≫ p = w := pullback.lift_fst _ _ _
  have zq : z ≫ q = w := pullback.lift_snd _ _ _
  obtain ⟨U,u,hU,iU,up,uq,ub,ub',ne⟩ := test φ lift e he s hq se b σ.hom eb g ψ w wb
  have iu : i ≫ u = z := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans (up.trans zp.symm)
    · exact (Category.assoc _ _ _).trans (uq.trans zq.symm)
  obtain ⟨V,hV,iV,hne⟩ := bigJFixed_nonconstant_jet B.hom t ht
  have : IsFirstOrderThickening i := IsFirstOrderThickening.SpecMap_fstHom (R := ℂ) (M := ℂ)
  obtain ⟨v,iv,vk,_,eq,_⟩ := bigJFixed_refinement_jet i g ψ σ.hom w fix (V ≫ k)
    (by rw [← Category.assoc,iV,wk])
  have non : c ≫ i ≫ v ≠ v := by
    intro hh
    apply hne
    apply (cancel_mono k).mp
    rw [Category.assoc,Category.assoc,← wk,← Category.assoc,hV,← vk]
    change (c ≫ w) ≫ g = v ≫ p ≫ g
    have vi : i ≫ v = z := iv
    rw [← zp,← Category.assoc,← vi,hh,Category.assoc]
  have hg : g ≫ (X ↘ Spec (.of R)) = (W ↘ Spec (.of R)) := HomIsOver.comp_over
  have over : p ≫ (W ↘ Spec (.of R)) = q ≫ (W ↘ Spec (.of R)) := by
    have pq : p ≫ g ≫ σ.hom = q ≫ g := pullback.condition
    rw [← hg,← Category.assoc q,← pq,Category.assoc,Category.assoc,hσ]
  have hz : z ≫ p ≫ (W ↘ Spec (.of R)) = Spec.map (CommRingCat.ofHom ρ) := by
    rw [← Category.assoc,zp,← hg,← Category.assoc,wb,Category.assoc,hb,← Category.assoc,hq,Category.id_comp]
  have pt : p (z (closedPoint ℂ)) = w (closedPoint ℂ) := by rw [← Scheme.Hom.comp_apply,zp]
  have res := bigJFixed_branch_persistence a g ψ h p q over (p ≫ (W ↘ Spec (.of R)) ≫ base) z
    (by rw [← Category.assoc p,← Category.assoc,hz,split]) (zp.trans zq.symm)
    (by rw [pt]; exact sing) v u iv iu
    (by rw [hz,← hg,← Category.assoc p,← Category.assoc v,vk,Category.assoc,hk,← Category.assoc,hV])
    (by rw [hz,← hg,← Category.assoc p,← Category.assoc u,ub,Category.assoc,hb,← Category.assoc,hU])
    (eq.mpr (by rw [Category.assoc,ks]))
    (fun hh => ne (by rw [← Category.assoc,hh,Category.assoc])) non ρ hz.symm ha
    (by rw [pt]; exact origin) B.hom Q.hom k b hk hb V U (U ≫ e) vk.symm ub.symm
    (by rw [Category.assoc,ub']) (by rw [← Category.assoc,iU,se])
  rw [pt] at res
  exact res

end HodgeAtoms
