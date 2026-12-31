module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.output_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fibre_side
import Mathlib.Logic.Equiv.Fin.Basic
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
of stable periodic families on a connected smooth affine chart. The first branch retains the output and the whole core and has fewer components on the chosen fibre. -/
theorem bigJFixed_output_atlas :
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
    ∃ (L : Type) (_ : CommRing L) (_ : IsNoetherianRing L) (_ : ConnectedSpace (Spec (.of L)))
      (v : Spec (.of L) ⟶ Spec (.of R)), Smooth v ∧
    let D := Over.mk (v ≫ base)
    let a : D ⟶ Over.mk base := Over.homMk v rfl
    let ξ' := (markedMapPull Y.over.hom n a).obj F
    let fam := fun {k} (M : MarkedMapObject Y.over.hom D.hom k) =>
      (⟨D,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.over.hom k))
    let W := Over.mk (𝟙 S)
    let geo := fun {k} (M : MarkedMapObject Y.over.hom (𝟙 S) k) =>
      (⟨W,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.over.hom k))
    ∃ (l k : ℕ) (P : MarkedMapObject Y.over.hom D.hom (l+1+1))
      (Q : MarkedMapObject Y.over.hom D.hom (k+1))
      (e : OneNodeMarks (Fin.last (l+1)) (Fin.last k) ≃ Fin n)
      (d : OneNodeGlued (Fin.last _) (Fin.last _) e (fam P) (fam Q) (fam ξ')),
      d.baseLeft = Iso.refl D ∧ d.baseRight = Iso.refl D ∧
      (P.of.obj.IsStableMap ∧ periodic D P) ∧ (Q.of.obj.IsStableMap ∧ periodic D Q) ∧
      (StrictMono (fun x => e (.inl (finSuccAboveEquiv (Fin.last _) x))) ∧
       StrictMono (fun x => e (.inr (finSuccAboveEquiv (Fin.last _) x)))) ∧
      e (.inl (finSuccAboveEquiv (Fin.last _) (Fin.last l))) = Fin.last m₀ ∧
    ∃ s : W ⟶ D, s ≫ a = r ∧
    let X := (markedMapPull Y.over.hom _ s).obj P
    let Z := (markedMapPull Y.over.hom _ s).obj Q
    ∃ c : OneNodeGlued (Fin.last _) (Fin.last _) e (geo X) (geo Z) (geo ξ),
      c.baseLeft = Iso.refl W ∧ c.baseRight = Iso.refl W ∧
      Set.range (X.of.obj.curve.marking (Fin.last _) ≫ c.left) ⊆ core ∧
      core ⊆ Set.range c.left ∧
      Nat.card (irreducibleComponents X.of.obj.curve.total) <
        Nat.card (irreducibleComponents C.total) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  intro R _ _
  have boundary := bigJFixed_boundary_atlas Y F₀ i₀ hfix b (R := R)
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro base m₀ F r n A ξ C π p periodic stable lift hit germ leaves core
  obtain ⟨σ,sec,_,node,opens,L,inst,noeth,con,v,sm,rest⟩ :=
    boundary base m₀ F r stable lift hit germ leaves
  refine ⟨L,inst,noeth,con,v,sm,?_⟩
  as_aux_lemma =>
    let D := Over.mk (v ≫ base)
    let a : D ⟶ Over.mk base := Over.homMk v rfl
    let ξ' := (markedMapPull Y.over.hom n a).obj F
    obtain ⟨m,u,B,z,g,hg⟩ := rest
    have meet := hg.2.2.2.2.2.2.2
    have inc := hg.1
    have ul := hg.2.2.2.2.2.1
    have ur := hg.2.2.2.2.2.2.1
    let H := fun {j} (M : MarkedMapObject Y.over.hom D.hom (j+1)) =>
      M.of.obj.IsStableMap ∧ periodic D M
    obtain ⟨l,k,P,Q,e,d,bl,br,hP,hQ,ord,out,same⟩ :=
      bigJFixed_output_gluing (V := D) ξ' (@H) B (fun w => ⟨hg.2.1 w,hg.2.2.1 w⟩) g hg.2.2.2.1 hg.2.2.2.2.1
        ⟨fun x y h => (ul x).trans_lt ((inc 0 h).trans_eq (ul y).symm),
         fun x y h => (ur x).trans_lt ((inc 1 h).trans_eq (ur y).symm)⟩
    rw [← same] at meet
    have : LocallyOfFiniteType a.left := inferInstanceAs (LocallyOfFiniteType v)
    refine ⟨l,k,P,Q,e,d,bl,br,hP,hQ,ord,out,?_⟩
    obtain ⟨U,ne,hd,hc,last,sub⟩ := opens
    exact bigJFixed_fibre_side (m₀ := m₀) (l := l) (k := k)
       (f := Y.over.hom) (B := Over.mk base) (D := D) (e := e) F a r P Q out d bl br σ sec meet core node U ne hd hc last sub
end HodgeAtoms
