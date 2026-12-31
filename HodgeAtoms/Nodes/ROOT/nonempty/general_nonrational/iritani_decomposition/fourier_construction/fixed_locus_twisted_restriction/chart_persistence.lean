module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jet_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relative_jet
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stalk_comparison

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry TauCeti.NodeAlgebra
open IsLocalRing
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- On an étale refinement of a node chart, a stationary nonzero test
on one axis and motion within the transverse axis force an étale section
of the singular locus. All tests are taken in the original affine model. -/
theorem bigJFixed_chart_persistence {R K : Type} [CommRing R] [Field K] (a : R)
    {X W : Scheme.{0}} [X.Over (Spec (.of R))] [W.Over (Spec (.of R))]
    [PrestableFamily (X ↘ Spec (.of R))] [SyntomicOfRelativeDimension 1 (W ↘ Spec (.of R))]
    (g : W ⟶ X) [Etale g] [g.IsOver (Spec (.of R))]
    (ψ : W ⟶ Spec (.of (NodeAlgebra R a))) [Etale ψ]
    (h : ψ ≫ Spec.algebraMap R (NodeAlgebra R a) = (W ↘ Spec (.of R)))
    {P : Scheme.{0}} (p q : P ⟶ W) [Etale p] [Etale q]
    (over : p ≫ (W ↘ Spec (.of R)) = q ≫ (W ↘ Spec (.of R)))
    (r : P ⟶ Spec (.of K)) (s : Spec (.of K) ⟶ P) (hs : s ≫ r = 𝟙 _)
    (same : s ≫ p = s ≫ q) :
    let z := s (closedPoint K)
    let w := p z
    let π := p ≫ (W ↘ Spec (.of R))
    g w ∉ (X ↘ Spec (.of R)).smoothLocus →
    let i := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)
    let j := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K))
    ∀ v u : Spec (.of (TrivSqZeroExt K K)) ⟶ P, i ≫ v = s → i ≫ u = s →
      v ≫ π = j ≫ s ≫ π → u ≫ π = j ≫ s ≫ π →
      v ≫ p = v ≫ q → u ≫ p ≠ u ≫ q →
    ∀ d e e' : NodeAlgebra R a →+* TrivSqZeroExt K K,
      Spec.map (CommRingCat.ofHom d) = v ≫ p ≫ ψ →
      Spec.map (CommRingCat.ofHom e) = u ≫ p ≫ ψ →
      Spec.map (CommRingCat.ofHom e') = u ≫ q ≫ ψ →
      (∀ l, (d (coord a l)).fst = 0) →
      (d (coord a 0)).snd ≠ 0 → (d (coord a 1)).snd = 0 →
      (e (coord a 0)).snd = 0 → (e' (coord a 0)).snd = 0 →
      ∃ (D : Scheme.{0}) (t : D ⟶ (X.singularLocus R).subscheme),
        Etale (t ≫ (X.singularLocus R).subschemeι ≫ (X ↘ Spec (.of R))) ∧
        g w ∈ Set.range (t ≫ (X.singularLocus R).subschemeι) := by
  intro z w π hw i j v u hv hu bv bu fix move d e e' hd he he' node dn dz ez ez'
  let ρ := W ↘ Spec (.of R)
  let I := (ρ w).asIdeal
  have : I.IsPrime := (ρ w).isPrime
  let L := Localization.AtPrime I
  let b := algebraMap R L a
  let B := P.presheaf.stalk z
  let C := W.presheaf.stalk w
  have qw : q z = w := congrArg (fun k : Spec (.of K) ⟶ W => k (closedPoint K)) same.symm
  obtain ⟨algC,locC,c,f,ce,cf,tf,co,hC⟩ := bigJFixed_node_stalk a ρ ψ h w
  let : Algebra L B := ((p.stalkMap z).hom.comp (algebraMap L C)).toAlgebra
  have : IsLocalHom (algebraMap L B) := RingHom.isLocalHom_comp (p.stalkMap z).hom (algebraMap L C)
  have hB : Spec.algebraMap L B ≫ Spec.algebraMap R L = P.fromSpecStalk z ≫ π := by
    change Spec.map (CommRingCat.ofHom (algebraMap L C) ≫ p.stalkMap z) ≫ _ = _
    rw [Spec.map_comp,Category.assoc]
    change Spec.map (p.stalkMap z) ≫ Spec.algebraMap L C ≫ Spec.algebraMap R L = _
    rw [hC,← Category.assoc,Scheme.SpecMap_stalkMap_fromSpecStalk p,Category.assoc]
  obtain ⟨l,le,lf,tl⟩ := bigJFixed_stalk_comparison (L := L) I.primeCompl ρ p z w rfl hC hB
  obtain ⟨m,me,_,tm⟩ := bigJFixed_stalk_comparison (L := L) I.primeCompl ρ q z w qw hC
    (hB.trans (congrArg (P.fromSpecStalk z ≫ ·) over))
  let k := ResidueField B
  obtain ⟨θ,τ,ht,tests⟩ := bigJFixed_relative_jet (L := L) r s hs I.primeCompl π hB
  obtain ⟨D,hD,tD⟩ := tests v hv bv
  obtain ⟨E,hE,tE⟩ := tests u hu bu
  let t := Spec.map (CommRingCat.ofHom τ.toRingHom)
  have project (a₁ : B →ₐ[L] TrivSqZeroExt k k) (v₁ : Spec (.of (TrivSqZeroExt K K)) ⟶ P)
      (t₁ : Spec.map (CommRingCat.ofHom a₁.toRingHom) ≫ P.fromSpecStalk z = t ≫ v₁)
      (l₁ : C →ₐ[L] B) (p₁ : P ⟶ W)
      (tl₁ : Spec.map (CommRingCat.ofHom l₁.toRingHom) ≫ W.fromSpecStalk w = P.fromSpecStalk z ≫ p₁) :
      Spec.map (CommRingCat.ofHom (a₁.comp l₁).toRingHom) ≫ W.fromSpecStalk w = t ≫ v₁ ≫ p₁ := by
    change Spec.map (CommRingCat.ofHom l₁.toRingHom ≫ CommRingCat.ofHom a₁.toRingHom) ≫ _ = _
    rw [Spec.map_comp,Category.assoc,tl₁,← Category.assoc,t₁,Category.assoc]
  have val (F : C →ₐ[L] TrivSqZeroExt k k) (y : Spec (.of (TrivSqZeroExt K K)) ⟶ W)
      (hy : Spec.map (CommRingCat.ofHom F.toRingHom) ≫ W.fromSpecStalk w = t ≫ y)
      (δ : NodeAlgebra R a →+* TrivSqZeroExt K K) (hδ : Spec.map (CommRingCat.ofHom δ) = y ≫ ψ)
      (o : Fin 2) : F (c (coord b o)) = τ (δ (coord a o)) := by
    have eq : f ≫ CommRingCat.ofHom F.toRingHom =
        CommRingCat.ofHom δ ≫ CommRingCat.ofHom τ.toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_comp,Spec.map_comp,tf,hδ,← Category.assoc,hy,Category.assoc]
    rw [co]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) _
  have vd := val _ _ (project D v tD l p tl) d (by rw [Category.assoc]; exact hd)
  have ve := val _ _ (project E u tE l p tl) e (by rw [Category.assoc]; exact he)
  have ve' := val _ _ (project E u tE m q tm) e' (by rw [Category.assoc]; exact he')
  have eqD : D.comp l = D.comp m := by
    have eq : CommRingCat.ofHom (D.comp l).toRingHom = CommRingCat.ofHom (D.comp m).toRingHom := by
      apply Spec.map_injective
      apply (cancel_mono (W.fromSpecStalk w)).mp
      rw [project D v tD l p tl,project D v tD m q tm,fix]
    apply AlgHom.ext
    intro u
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) u
  have neE : E.comp l ≠ E.comp m := by
    intro eq
    have hh := project E u tE l p tl
    rw [eq,project E u tE m q tm] at hh
    have : IsIso (CommRingCat.ofHom τ.toRingHom) := τ.toCommRingCatIso.isIso_hom
    apply move
    exact (cancel_epi t).mp hh.symm
  let : Algebra (NodeAlgebra L b) C := c.toRingHom.toAlgebra
  have : IsScalarTower L (NodeAlgebra L b) C := .of_algebraMap_eq fun a => (c.commutes a).symm
  have : Algebra.FormallyEtale (NodeAlgebra L b) C := ce
  let : Algebra (NodeAlgebra L b) B := (l.comp c).toRingHom.toAlgebra
  have : IsScalarTower L (NodeAlgebra L b) B := .of_algebraMap_eq fun a => ((l.comp c).commutes a).symm
  have : Algebra.FormallyEtale (NodeAlgebra L b) B := ce.comp le
  have : Module.Flat (NodeAlgebra L b) B := cf.comp lf
  refine bigJFixed_jet_section a g ψ h w hw (m.comp c) (ce.comp me) ?_ l m
    (fun _ => rfl) (fun _ => rfl) D E hD hE ?_ eqD neE ?_ ?_ ?_
  · intro o
    change residue B (l (c (coord b o))) = 0
    rw [← hD]
    exact (congrArg TrivSqZeroExt.fst (vd o)).trans ((ht _).1.trans (by rw [node,map_zero]))
  · refine ⟨l (c (coord b 0)),fun hz => dn (θ.injective ?_)⟩
    rw [map_zero,← (ht _).2,← vd]; exact hz
  · exact (congrArg TrivSqZeroExt.snd (vd 1)).trans ((ht _).2.trans (by rw [dz,map_zero]))
  · exact (congrArg TrivSqZeroExt.snd (ve 0)).trans ((ht _).2.trans (by rw [ez,map_zero]))
  · exact (congrArg TrivSqZeroExt.snd (ve' 0)).trans ((ht _).2.trans (by rw [ez',map_zero]))

end HodgeAtoms
