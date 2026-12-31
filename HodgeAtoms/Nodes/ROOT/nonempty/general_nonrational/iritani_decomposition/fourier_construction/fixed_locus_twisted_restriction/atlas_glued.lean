module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transport_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.periodic_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_singular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_partition
import TauCeti.AlgebraicGeometry.Noetherian
import Mathlib.Analysis.Complex.Polynomial.Basic

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
set_option backward.isDefEq.respectTransparency false

/-- Convert the local cut into two stable marked maps on the chosen
chart with ordered inputs, periodic lifts and the original attaching section. -/
theorem bigJFixed_atlas_glued (Y B : Over S) [LocallyOfFiniteType Y.hom] [ModObj (T).X Y]
    {n : ℕ} (F : MarkedMapObject Y.hom B.hom n) (stable : F.of.obj.IsStableMap)
    {L : Type} [CommRing L] [IsNoetherianRing L] [ConnectedSpace (Spec (.of L))]
    (v : Spec (.of L) ⟶ B.left)
    {Z : Scheme.{0}} (p : Z ⟶ F.of.obj.curve.total) (q : Z ⟶ Spec (.of L))
    (t : Spec (.of L) ⟶ Z) (U : Fin 2 → Z.Opens)
    (pull : IsPullback p q F.of.obj.curve.toBase v) (sec : t ≫ q = 𝟙 _)
    (hd : Disjoint (U 0 : Set Z) (U 1)) (hc : (U 0 : Set Z) ∪ U 1 = (Set.range t)ᶜ)
    {X : Fin 2 → Scheme.{0}} (i : ∀ w, X w ⟶ Z) [∀ w, IsClosedImmersion (i w)]
    (l : ∀ w, Spec (.of L) ⟶ X w) (el : ∀ w, l w ≫ i w = t)
    (pb : IsPullback (l 0) (l 1) (i 0) (i 1)) (po : IsPushout (l 0) (l 1) (i 0) (i 1))
    (pieces : ∀ w, ∃ _ : PrestableFamily (i w ≫ q),
      Set.range (l w) ⊆ (i w ≫ q).smoothLocus ∧
      ∃ e : (U w).toScheme ⟶ X w, IsOpenImmersion e ∧ e ≫ i w = (U w).ι ∧
        Set.range e = (Set.range (l w))ᶜ) :
    let D := Over.mk (v ≫ B.hom)
    let a : D ⟶ B := Over.homMk v rfl
    let ξ := (markedMapPull Y.hom n a).obj F
    let fam := fun {k} (M : MarkedMapObject Y.hom D.hom k) =>
      (⟨D,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom k))
    let A := TargetPresheafAction.ofModObj T Y
    let periodic := fun (W : Over S) {k} (M : MarkedMapObject Y.hom W.hom k) =>
      ∀ g : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder g →
        ∃ z : M.of.obj.curve ≅ M.of.obj.curve, IsOfFinOrder (End.of z.hom.hom) ∧
          z.hom.hom ≫ M.of.obj.map = M.of.obj.map ≫
            (A.act W (SemiCartesianMonoidalCategory.toUnit W ≫ g)).hom
    periodic B F →
    ∃ (m : Fin 2 → ℕ) (u : ∀ w, Fin (m w) ↪ Fin n)
      (P : ∀ w, MarkedMapObject Y.hom D.hom (m w + 1))
      (e : OneNodeMarks (Fin.last (m 0)) (Fin.last (m 1)) ≃ Fin n)
      (d : OneNodeGlued (Fin.last _) (Fin.last _) e (fam (P 0)) (fam (P 1)) (fam ξ)),
      (∀ w, StrictMono (u w)) ∧ (∀ w, (P w).of.obj.IsStableMap) ∧
      (∀ w, periodic D (P w)) ∧ d.baseLeft = Iso.refl D ∧ d.baseRight = Iso.refl D ∧
      (∀ j, e (.inl (finSuccAboveEquiv (Fin.last _) j)) = u 0 j) ∧
      (∀ j, e (.inr (finSuccAboveEquiv (Fin.last _) j)) = u 1 j) ∧
      (P 0).of.obj.curve.marking (Fin.last _) ≫ d.left = t ≫ pull.isoPullback.hom ∧
      (P 1).of.obj.curve.marking (Fin.last _) ≫ d.right = t ≫ pull.isoPullback.hom ∧
      Set.range d.left ∩ Set.range d.right = Set.range (t ≫ pull.isoPullback.hom) := by
  intro D a ξ fam A periodic h
  let G := ξ.of.obj
  let σ : D.left ⟶ G.curve.total := t ≫ pull.isoPullback.hom
  let j : ∀ w, X w ⟶ G.curve.total := fun w => i w ≫ pull.isoPullback.hom
  obtain ⟨V,hs,dis,cov,es,bic,glue,pieces'⟩ :=
    bigJFixed_transport_cut q G.curve.toBase pull.isoPullback pull.isoPullback_hom_snd
      t sec U hd hc i l el pb po pieces
  have sing (y : Spec (.of L)) : σ y ∉ G.curve.toBase.smoothLocus := by
    obtain ⟨h₀,sm,_⟩ := pieces' 0
    obtain ⟨h₁,tm,_⟩ := pieces' 1
    unfold σ
    rw [← es 0]
    exact bigJFixed_cut_singular G.curve.toBase _ _ _ _
      (by rw [← Category.assoc,es,hs]) (by rw [← Category.assoc,es,hs]) sm tm glue y
  have : ConnectedSpace D.left := inferInstanceAs (ConnectedSpace (Spec (.of L)))
  have : IsNoetherian D.left := inferInstanceAs (IsNoetherian (Spec (.of L)))
  have : ∀ w, IsClosedImmersion (j w) := by intro w; unfold j; infer_instance
  obtain ⟨m,u,ord,full,hu⟩ := bigJFixed_cut_partition G.curve σ sing V
    (dis (show (0 : Fin 2) ≠ 1 by decide)) cov
  obtain ⟨P,e,d,st,bl,br,ul,ur,sl,sr,rl,rr⟩ :=
    bigJFixed_remark_glued («T» := D) ξ σ hs V dis cov j l es bic glue pieces' u full hu
  have : IsNoetherian G.curve.total := isNoetherian_of_finiteType G.curve.toBase
  refine ⟨m,u,P,e,d,ord,st.mp (HilbertGraph.markedMapPull_isStableMap Y.hom n a F stable),
    bigJFixed_periodic_pieces Y B D F a P d bl br h,bl,br,ul,ur,sl,sr,?_⟩
  rw [rl,rr,← Set.inter_union_distrib_right,(Set.disjoint_iff_inter_eq_empty.mp
    (dis (show (0 : Fin 2) ≠ 1 by decide))),Set.empty_union]
  rfl
end HodgeAtoms
