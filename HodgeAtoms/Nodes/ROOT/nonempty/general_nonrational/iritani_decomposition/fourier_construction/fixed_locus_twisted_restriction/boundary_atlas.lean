module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.attachment_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_node
import Mathlib.Analysis.Complex.Polynomial.Basic

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option backward.isDefEq.respectTransparency false
open Stack

/-- At an output with stationary germ whose map leaves the fixed
component, extend a boundary node of the output core to a gluing
of stable periodic families on a connected smooth affine chart. -/
theorem bigJFixed_boundary_atlas :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left],
        IsTorusFixedComponent Y F₀ i₀ →
    ∀ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    ∀ {R : Type} [CommRing R] [IsNoetherianRing R] (base : Spec (.of R) ⟶ S)
      (m₀ : ℕ) (F : MarkedMapObject Y.over.hom base (m₀+1))
      (r : Over.mk (𝟙 S) ⟶ Over.mk base),
    let n := m₀ + 1
    let A := TargetPresheafAction.ofModObj T' Y.over
    let ξ := (markedMapPull Y.over.hom n r).obj F
    let C := ξ.of.obj.curve
    let π := F.of.obj.curve.toBase
    let p := pullback.fst π r.left
    let periodic := fun (W : Over S) {k} (M : MarkedMapObject Y.over.hom W.hom k) =>
      ∀ g : Over.mk (𝟙 S) ⟶ (T').X, IsOfFinOrder g →
        ∃ z : M.of.obj.curve ≅ M.of.obj.curve, IsOfFinOrder (End.of z.hom.hom) ∧
          z.hom.hom ≫ M.of.obj.map = M.of.obj.map ≫
            (A.act W (SemiCartesianMonoidalCategory.toUnit W ≫ g)).hom
    F.of.obj.IsStableMap → periodic (Over.mk base) F →
      (∃ q : ComplexPoint F₀.over, ξ.of.obj.curve.marking (Fin.last m₀) ≫
        ξ.of.obj.map ≫ pullback.fst _ _ = (Point.map i₀ q).left) →
      (∀ (Q' : Over S) [IsIntegral Q'.left] [UniversallyOpen Q'.hom]
        (j : Q'.left ⟶ ξ.of.obj.curve.total) (_ : j ≫ ξ.of.obj.curve.toBase = Q'.hom)
        (_ : ξ.of.obj.curve.marking (Fin.last m₀) (IsLocalRing.closedPoint ℂ) ∈ Set.range j)
        (f : Q' ⟶ Y.over), j ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left →
        f ∈ (fixedPointFunctor (T').X Y.over).obj (op Q')) →
      ¬ Set.range (ξ.of.obj.map ≫ pullback.fst _ _) ⊆ Set.range i₀.left →
      let core := connectedComponentIn ((ξ.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left)
        (C.marking (Fin.last m₀) (IsLocalRing.closedPoint ℂ))
      ∃ σ : S ⟶ C.total, σ ≫ C.toBase = 𝟙 _ ∧
        (∀ y, σ y ∉ C.toBase.smoothLocus) ∧ Set.range σ ⊆ core ∧
      (∃ U : Fin 2 → C.total.Opens, (∀ w, (U w : Set C.total).Nonempty) ∧
        Disjoint (U 0 : Set C.total) (U 1) ∧
        (U 0 : Set C.total) ∪ U 1 = (Set.range σ)ᶜ ∧
        Set.range (C.marking (Fin.last m₀)) ⊆ U 0 ∧ core ⊆ (U 0 : Set C.total) ∪ Set.range σ) ∧
    ∃ (L : Type) (_ : CommRing L) (_ : IsNoetherianRing L) (_ : ConnectedSpace (Spec (.of L)))
      (v : Spec (.of L) ⟶ Spec (.of R)), Smooth v ∧
    let D := Over.mk (v ≫ base)
    let a : D ⟶ Over.mk base := Over.homMk v rfl
    let ξ' := (markedMapPull Y.over.hom n a).obj F
    let fam := fun {k} (M : MarkedMapObject Y.over.hom D.hom k) =>
      (⟨D,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.over.hom k))
    ∃ (m : Fin 2 → ℕ) (u : ∀ w, Fin (m w) ↪ Fin n)
      (P : ∀ w, MarkedMapObject Y.over.hom D.hom (m w + 1))
      (e : OneNodeMarks (Fin.last (m 0)) (Fin.last (m 1)) ≃ Fin n)
      (d : OneNodeGlued (Fin.last _) (Fin.last _) e (fam (P 0)) (fam (P 1)) (fam ξ')),
      (∀ w, StrictMono (u w)) ∧ (∀ w, (P w).of.obj.IsStableMap) ∧
      (∀ w, periodic D (P w)) ∧ d.baseLeft = Iso.refl D ∧ d.baseRight = Iso.refl D ∧
      (∀ j, e (.inl (finSuccAboveEquiv (Fin.last _) j)) = u 0 j) ∧
      (∀ j, e (.inr (finSuccAboveEquiv (Fin.last _) j)) = u 1 j) ∧
      (σ ≫ p) (IsLocalRing.closedPoint ℂ) ∈ pullback.fst π v '' (Set.range d.left ∩ Set.range d.right) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have boundary := bigJFixed_boundary_pair Y F₀ i₀ hfix b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro R _ _ base m₀ F r n A ξ C π p periodic stable lift hit germ leaves core
  have hs := HilbertGraph.markedMapPull_isStableMap Y.over.hom n r F stable
  obtain ⟨σ,U,⟨E,hE,D,hD,inside,outside,meet⟩,sec,sing,_,_,hd,cov,rep,last,node,subcore⟩ :=
    boundary m₀ ξ hs hit germ leaves
  have sub : core ⊆ (ξ.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left :=
    connectedComponentIn_subset _ _
  obtain ⟨s,f,hq,es,hf,mov⟩ := bigJFixed_branch_test Y F₀ i₀ hfix b ξ hD σ sec (meet.trans Set.inter_subset_right) (node.trans sub)
  obtain ⟨t,c,ht,et,hc,stat⟩ := bigJFixed_branch_test Y F₀ i₀ hfix b ξ hE σ sec (meet.trans Set.inter_subset_left) (node.trans sub)
  refine ⟨σ,sec,sing,node,⟨U,?_,hd (show (0 : Fin 2) ≠ 1 by decide),cov,last,subcore⟩,?_⟩
  · intro w
    obtain ⟨x,_,hx⟩ := rep w (IsLocalRing.closedPoint ℂ)
    exact ⟨x,hx⟩
  have cut := bigJFixed_attachment_cut Y.over base F r stable lift hE hD s hq t ht
    (es.trans et.symm) (by rw [es]; exact sing _) f c hf hc (mt mov.mp outside)
    (stat.mpr (inside.trans sub))
  rw [← Category.assoc s,es] at cut
  exact cut
end HodgeAtoms
