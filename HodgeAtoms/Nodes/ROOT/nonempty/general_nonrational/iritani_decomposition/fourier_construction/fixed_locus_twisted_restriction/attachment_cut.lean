module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.atlas_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_branch
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_translation
import Mathlib.Analysis.Complex.Polynomial.Basic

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
/-- A stationary component adjacent to a moving one produces a connected
smooth chart of the fixed family with stable periodic pieces at that node. -/
theorem bigJFixed_attachment_cut (Y : Over S) [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [ModObj (T).X Y]
    {R : Type} [CommRing R] [IsNoetherianRing R] (base : Spec (.of R) ⟶ S)
    {n : ℕ} (F : MarkedMapObject Y.hom base n) (r : Over.mk (𝟙 S) ⟶ Over.mk base) :
    let A := TargetPresheafAction.ofModObj T Y
    let ξ := (markedMapPull Y.hom n r).obj F
    let C := ξ.of.obj.curve
    let π := F.of.obj.curve.toBase
    let p := pullback.fst π r.left
    let periodic := fun (W : Over S) {k} (M : MarkedMapObject Y.hom W.hom k) =>
      ∀ g : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder g →
        ∃ z : M.of.obj.curve ≅ M.of.obj.curve, IsOfFinOrder (End.of z.hom.hom) ∧
          z.hom.hom ≫ M.of.obj.map = M.of.obj.map ≫
            (A.act W (SemiCartesianMonoidalCategory.toUnit W ≫ g)).hom
    F.of.obj.IsStableMap → periodic (Over.mk base) F →
    ∀ {E D : Set C.total} (hE : E ∈ irreducibleComponents C.total)
      (hD : D ∈ irreducibleComponents C.total),
    let ν := (C.total.fromSpecResidueField hE.1.genericPoint).fromNormalization
    let j := (C.total.fromSpecResidueField hD.1.genericPoint).fromNormalization
    let Q := Over.mk (j ≫ C.toBase)
    let B := Over.mk (ν ≫ C.toBase)
    ∀ (s : S ⟶ Q.left) (_ : s ≫ Q.hom = 𝟙 _) (t : S ⟶ B.left) (_ : t ≫ B.hom = 𝟙 _),
    s ≫ j = t ≫ ν → (s ≫ j) (closedPoint ℂ) ∉ C.toBase.smoothLocus →
    ∀ (f : Q ⟶ Y) (c : B ⟶ Y), j ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left →
      ν ≫ ξ.of.obj.map ≫ pullback.fst _ _ = c.left →
      f ∉ (fixedPointFunctor (T).X Y).obj (op Q) →
      c ∈ (fixedPointFunctor (T).X Y).obj (op B) →
    ∃ (L : Type) (_ : CommRing L) (_ : IsNoetherianRing L) (_ : ConnectedSpace (Spec (.of L)))
      (v : Spec (.of L) ⟶ Spec (.of R)), Smooth v ∧
    let D := Over.mk (v ≫ base)
    let a : D ⟶ Over.mk base := Over.homMk v rfl
    let ξ' := (markedMapPull Y.hom n a).obj F
    let fam := fun {k} (M : MarkedMapObject Y.hom D.hom k) =>
      (⟨D,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom k))
    ∃ (m : Fin 2 → ℕ) (u : ∀ w, Fin (m w) ↪ Fin n)
      (P : ∀ w, MarkedMapObject Y.hom D.hom (m w + 1))
      (e : OneNodeMarks (Fin.last (m 0)) (Fin.last (m 1)) ≃ Fin n)
      (d : OneNodeGlued (Fin.last _) (Fin.last _) e (fam (P 0)) (fam (P 1)) (fam ξ')),
      (∀ w, StrictMono (u w)) ∧ (∀ w, (P w).of.obj.IsStableMap) ∧
      (∀ w, periodic D (P w)) ∧ d.baseLeft = Iso.refl D ∧ d.baseRight = Iso.refl D ∧
      (∀ j, e (.inl (finSuccAboveEquiv (Fin.last _) j)) = u 0 j) ∧
      (∀ j, e (.inr (finSuccAboveEquiv (Fin.last _) j)) = u 1 j) ∧
      (s ≫ j ≫ p) (closedPoint ℂ) ∈ pullback.fst π v '' (Set.range d.left ∩ Set.range d.right) := by
  intro A ξ C π p periodic stable lift E D hE hD ν j Q B s hq t ht meet sing f c hf hc hm fixed
  obtain ⟨iq,_,_,sq,eq⟩ := bigJFixed_normalized_branch Y.hom (𝟙 S) n ξ hD
  obtain ⟨ib,nb,_,sb,eb⟩ := bigJFixed_normalized_branch Y.hom (𝟙 S) n ξ hE
  have : IsIntegral Q.left := iq
  have : IsIntegral B.left := ib
  have : Nontrivial B.left := nb
  have : Smooth Q.hom := sq
  have : IsSeparated Q.hom := eq
  have : Smooth B.hom := sb
  have : IsSeparated B.hom := eb
  have fix (g : Over.mk (𝟙 S) ⟶ (T).X) (_ : IsOfFinOrder g) :
      ν ≫ ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) g).hom = ν ≫ ξ.of.obj.map := by
    rw [← Category.assoc]
    apply bigJFixed_fixed_translation T Y B g c fixed
    · rw [Category.assoc]; exact hc
    · erw [Category.assoc,ξ.of.obj.w]; rfl
  obtain ⟨L,_,_,_,v,hv,Z,u,q,τ,U,pb,hit,sec,_,dis,cov,l,el,bc,po,pieces⟩ :=
    bigJFixed_family_cut Y base F r (HilbertGraph.markedMapPull_isStableMap Y.hom n r F stable)
      (fun g hg => (lift g hg).imp fun _ he => he.2) hE hD s hq t ht meet sing fix f hf hm
  let X := fun w => (U w).ι.ker.subscheme
  let i := fun w => (U w).ι.ker.subschemeι
  have : ∀ w, IsClosedImmersion (i w) := by intro w; unfold i; infer_instance
  have sides (w) : ∃ _ : PrestableFamily (i w ≫ q),
      Set.range (l w) ⊆ (i w ≫ q).smoothLocus ∧
      ∃ e : (U w).toScheme ⟶ X w, IsOpenImmersion e ∧ e ≫ i w = (U w).ι ∧
        Set.range e = (Set.range (l w))ᶜ := by
    obtain ⟨hp,_,sm,o,_⟩ := pieces w
    exact ⟨hp,sm,o⟩
  obtain ⟨m,w,P,e,d,ord,st,per,bl,br,ul,ur,_,_,ran⟩ :=
    bigJFixed_atlas_glued Y (Over.mk base) F stable v u q τ U pb sec dis cov i l el bc po sides lift
  refine ⟨L,inferInstance,inferInstance,inferInstance,v,hv,m,w,P,e,d,ord,st,per,bl,br,ul,ur,?_⟩
  rw [ran,← Set.range_comp]
  change _ ∈ Set.range ((τ ≫ pb.isoPullback.hom) ≫ pullback.fst _ _)
  rw [Category.assoc,pb.isoPullback_hom_fst]
  exact hit
end HodgeAtoms
