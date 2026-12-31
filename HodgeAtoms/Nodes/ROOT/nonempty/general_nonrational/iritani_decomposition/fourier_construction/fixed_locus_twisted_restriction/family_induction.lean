module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inherit_output
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.marked_map_pull_reindex
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.reindex_perm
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


/-- Induction for periodic stable families with stationary output germ.
It suffices to handle fibres contained in the fixed component and to
reattach a single branch on a connected smooth chart. The induction
hypothesis is on the output family with its output made last again. -/
theorem bigJFixed_family_induction :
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
    let A := TargetPresheafAction.ofModObj T' Y.over
    let periodic := fun (W : Over S) {k} (M : MarkedMapObject Y.over.hom W.hom k) =>
      ∀ g : Over.mk (𝟙 S) ⟶ (T').X, IsOfFinOrder g →
        ∃ z : M.of.obj.curve ≅ M.of.obj.curve, IsOfFinOrder (End.of z.hom.hom) ∧
          z.hom.hom ≫ M.of.obj.map = M.of.obj.map ≫
            (A.act W (SemiCartesianMonoidalCategory.toUnit W ≫ g)).hom
    ∀ K : ∀ (B : Over S) (m : ℕ), MarkedMapObject Y.over.hom B.hom (m+1) →
        (Over.mk (𝟙 S) ⟶ B) → Prop,
    (∀ (R : Type) [CommRing R] [IsNoetherianRing R] [ConnectedSpace (Spec (.of R))] (base : Spec (.of R) ⟶ S)
      (m₀ : ℕ) (F : MarkedMapObject Y.over.hom base (m₀+1))
      (r : Over.mk (𝟙 S) ⟶ Over.mk base),
    let n := m₀ + 1
    let ξ := (markedMapPull Y.over.hom n r).obj F
    let C := ξ.of.obj.curve
    F.of.obj.IsStableMap → periodic (Over.mk base) F →
      (∃ q : ComplexPoint F₀.over, ξ.of.obj.curve.marking (Fin.last m₀) ≫
        ξ.of.obj.map ≫ pullback.fst _ _ = (Point.map i₀ q).left) →
      (∀ (Q' : Over S) [IsIntegral Q'.left] [UniversallyOpen Q'.hom]
        (j : Q'.left ⟶ ξ.of.obj.curve.total) (_ : j ≫ ξ.of.obj.curve.toBase = Q'.hom)
        (_ : ξ.of.obj.curve.marking (Fin.last m₀) (IsLocalRing.closedPoint ℂ) ∈ Set.range j)
        (f : Q' ⟶ Y.over), j ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left →
        f ∈ (fixedPointFunctor (T').X Y.over).obj (op Q')) →
    (Set.range (ξ.of.obj.map ≫ pullback.fst _ _) ⊆ Set.range i₀.left ∨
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
      let τ := Equiv.swap (Fin.last l).castSucc (Fin.last (l+1))
      K D (l+1) ⟨⟨P.of.obj.reindex τ.toEmbedding,P.of.property⟩⟩ s) →
    K (Over.mk base) m₀ F r) →
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [ConnectedSpace (Spec (.of R))] (base : Spec (.of R) ⟶ S)
      (m₀ : ℕ) (F : MarkedMapObject Y.over.hom base (m₀+1))
      (r : Over.mk (𝟙 S) ⟶ Over.mk base),
    let n := m₀ + 1
    let ξ := (markedMapPull Y.over.hom n r).obj F
    F.of.obj.IsStableMap → periodic (Over.mk base) F →
      (∃ q : ComplexPoint F₀.over, ξ.of.obj.curve.marking (Fin.last m₀) ≫
        ξ.of.obj.map ≫ pullback.fst _ _ = (Point.map i₀ q).left) →
      (∀ (Q' : Over S) [IsIntegral Q'.left] [UniversallyOpen Q'.hom]
        (j : Q'.left ⟶ ξ.of.obj.curve.total) (_ : j ≫ ξ.of.obj.curve.toBase = Q'.hom)
        (_ : ξ.of.obj.curve.marking (Fin.last m₀) (IsLocalRing.closedPoint ℂ) ∈ Set.range j)
        (f : Q' ⟶ Y.over), j ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left →
        f ∈ (fixedPointFunctor (T').X Y.over).obj (op Q')) →
    K (Over.mk base) m₀ F r := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have atlas := fun (R : Type) [CommRing R] [IsNoetherianRing R] =>
    bigJFixed_output_atlas Y F₀ i₀ hfix b (R := R)
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro A periodic K step R ring noe conn base m₀ F r n ξ
  generalize size : Nat.card (irreducibleComponents ξ.of.obj.curve.total) = q
  induction q using Nat.strong_induction_on generalizing R m₀ with
  | ind q ih =>
    intro stable per hit germ
    apply step R base m₀ F r stable per hit germ
    by_cases inside : Set.range (ξ.of.obj.map ≫ pullback.fst _ _) ⊆ Set.range i₀.left
    · exact Or.inl inside
    right
    as_aux_lemma =>
      obtain ⟨L,inst,noeth,con,v,sm,rest⟩ := atlas R base m₀ F r stable per hit germ inside
      refine ⟨L,inst,noeth,con,v,sm,?_⟩
      let D := Over.mk (v ≫ base)
      obtain ⟨l,k,P,Q,e,d,bl,br,hP,hQ,ord,out,s,sv,rest'⟩ := rest
      refine ⟨l,k,P,Q,e,d,bl,br,hP,hQ,ord,out,s,sv,?_⟩
      obtain ⟨c,cl,cr,node,sub,lt⟩ := rest'
      refine ⟨c,cl,cr,node,sub,?_⟩
      as_aux_lemma =>
        let τ := Equiv.swap (Fin.last l).castSucc (Fin.last (l+1))
        let M : MarkedMapObject Y.over.hom D.hom (l+1+1) :=
          ⟨⟨P.of.obj.reindex τ.toEmbedding,P.of.property⟩⟩
        have h := bigJFixed_inherit_output Y F₀ i₀ ξ
          ((markedMapPull Y.over.hom _ s).obj P) ((markedMapPull Y.over.hom _ s).obj Q)
          (e := e) out c cl ⟨hit,germ⟩
        rw [size] at lt
        have smaller : Nat.card (irreducibleComponents
            ((markedMapPull Y.over.hom _ s).obj M).of.obj.curve.total) < q := by
          unfold M
          rw [markedMapPull_reindex]
          exact lt
        apply ih _ smaller L (v ≫ base) (l+1) M s rfl
        · exact isStableMap_reindex_perm P.of.obj τ hP.1
        · intro g hg
          obtain ⟨z,hz,hm⟩ := hP.2 g hg
          exact ⟨(PointedPrestableFamily.reindexFunctor τ.toEmbedding).mapIso z,hz,hm⟩
        · unfold M
          rw [markedMapPull_reindex]
          exact h.1
        · unfold M
          rw [markedMapPull_reindex]
          exact h.2
end HodgeAtoms
