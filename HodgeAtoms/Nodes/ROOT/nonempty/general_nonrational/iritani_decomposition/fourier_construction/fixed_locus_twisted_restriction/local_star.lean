module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_induction
import HodgeAtoms.Nodes.«def».stable_map_marking_relabeling.marked_map_pull_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graft_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graft_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_marked
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_centre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fibre_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_period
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

/-- A periodic stable family with stationary output germ admits a
star decomposition over a connected smooth chart through the specified
point. Original inputs on the output core are free central slots. -/
theorem bigJFixed_local_star_power :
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
    let moving := fun (H : Prop) (V : Over S) (s : Over.mk (𝟙 S) ⟶ V) {n : ℕ}
        (Q : MarkedMapObject Y.over.hom V.hom (n+1)) =>
      let Z := (markedMapPull Y.over.hom _ s).obj Q
      let z := Z.of.obj.curve.marking (Fin.last n) (IsLocalRing.closedPoint ℂ)
      periodic V Q ∧ connectedComponentIn ((Z.of.obj.map ≫ pullback.fst _ _) ⁻¹'
        Set.range i₀.left) z = {z} ∧ (H → BigJFixedPowerSymmetry A Q)
    let K := fun (B : Over S) (m : ℕ) (F : MarkedMapObject Y.over.hom B.hom (m+1))
        (r : Over.mk (𝟙 S) ⟶ B) =>
      ∀ H : Prop, (H → BigJFixedPowerSymmetry A F) →
      let X := (markedMapPull Y.over.hom _ r).obj F
      let y := IsLocalRing.closedPoint ℂ
      let core := connectedComponentIn ((X.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left)
        (X.of.obj.curve.marking (Fin.last m) y)
      ∃ (V : Over S) (_ : ConnectedSpace V.left) (_ : IsAffine V.left) (v : V ⟶ B), Smooth v.left ∧
        ∃ s : Over.mk (𝟙 S) ⟶ V, s ≫ v = r ∧
        let G := (markedMapPull Y.over.hom _ v).obj F
        ∃ d : BigJFixedStarFamily i₀ (B := V) G,
          (∀ j (b : Fin (d.count j)) (x : V.left),
            d.right j ((d.arm j).of.obj.curve.marking b.castSucc x) ∉ Set.range d.left) ∧
          (∀ j, moving H V s (d.arm j)) ∧
          ∀ a : Fin m, X.of.obj.curve.marking a.castSucc y ∈ core →
            ∃ w : Fin d.slots, w ∉ Set.range d.slot ∧
              d.centre.of.obj.curve.marking w.castSucc ≫ d.left = G.of.obj.curve.marking a.castSucc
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
  have inductionStep := bigJFixed_family_induction Y F₀ i₀ hfix b
  have central := bigJFixed_central_marked Y F₀ i₀ hfix b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro A periodic moving K
  apply inductionStep K
  intro R ring noe conn base m F r n ξ C stable per hit germ cases H hpow
  rcases cases with inside|cut
  · as_aux_lemma =>
      let B := Over.mk base
      have : IsNoetherian B.left := inferInstanceAs (IsNoetherian (Spec (.of R)))
      have : ConnectedSpace B.left := conn
      obtain ⟨P,hu,st,eq⟩ := central B F r stable per inside
      let u := pullback.map F₀.over.hom B.hom Y.over.hom B.hom i₀.left (𝟙 B.left) (𝟙 S)
        (by simp only [Category.comp_id, Over.w]) (by simp)
      obtain ⟨d,avoid,empty,free⟩ := bigJFixed_pull_centre i₀ F P st u hu (by simp [u]) eq (𝟙 B)
      exact ⟨B,conn,inferInstanceAs (IsAffine (Spec (.of R))),𝟙 B,inferInstanceAs (Smooth (𝟙 B.left)),r,Category.comp_id _,d,avoid,fun j => (empty.false j).elim,fun a _ => free a⟩
  as_aux_lemma =>
    obtain ⟨L,inst,noeth,con,v,sm,rest⟩ := cut
    let D := Over.mk (v ≫ base)
    let a : D ⟶ Over.mk base := Over.homMk v rfl
    let G := (markedMapPull Y.over.hom n a).obj F
    obtain ⟨l,k,P,Q,e,d,bl,br,hP,hQ,ord,out,s,sv,rest'⟩ := rest
    obtain ⟨c,cl,cr,node,sub,ih⟩ := rest'
    let X := (markedMapPull Y.over.hom _ s).obj P
    let Z := (markedMapPull Y.over.hom _ s).obj Q
    let y := IsLocalRing.closedPoint ℂ
    obtain ⟨hn,hl⟩ := bigJFixed_graft_core (Set.range i₀.left) y ξ X Z
      (e := e) out c cl cr node sub
    have pieces (hh : H) := bigJFixed_power_pieces A G P Q d bl br
      (bigJFixed_power_pull A F a (hpow hh))
    let perm := Equiv.swap (Fin.last l).castSucc (Fin.last (l+1))
    let P' : MarkedMapObject Y.over.hom D.hom (l+1+1) :=
      ⟨⟨P.of.obj.reindex perm.toEmbedding,P.of.property⟩⟩
    have hp' : H → BigJFixedPowerSymmetry A P' := by
      intro hh
      constructor
      intro W hw π g
      unfold P'
      rw [markedMapPull_reindex]
      obtain ⟨r',hr',z,hz⟩ := (pieces hh).1.lift W π g
      exact ⟨r',hr',(PointedPrestableFamily.reindexFunctor perm.toEmbedding).mapIso z,hz⟩
    obtain ⟨V,connected,aff,w,sw,t,tw,star⟩ := ih H hp'
    have smooth : Smooth (w ≫ a).left := by
      change Smooth (w.left ≫ v)
      infer_instance
    refine ⟨V,connected,aff,w ≫ a,smooth,t,by rw [← Category.assoc,tw,sv],?_⟩
    as_aux_lemma =>
      obtain ⟨g,gl,gr,_,_⟩ := bigJFixed_pull_glued P Q G w d bl br
      obtain ⟨u,hu,_⟩ := bigJFixed_fibre_comp F a w (w ≫ a) rfl
      obtain ⟨p,⟨pl,pr⟩,_,_⟩ := g.transport (Iso.refl _) (Iso.refl _) u
      have left : p.baseLeft = Iso.refl V := by
        apply Iso.ext
        rw [pl,gl,hu]
        exact (Category.id_comp _).trans (Category.id_comp _)
      have right : p.baseRight = Iso.refl V := by
        apply Iso.ext
        rw [pr,gr,hu]
        exact (Category.id_comp _).trans (Category.id_comp _)
      let τ := Equiv.swap (Fin.last l).castSucc (Fin.last (l+1))
      let M := X.of.obj.reindex τ.toEmbedding
      let U := connectedComponentIn ((M.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left)
        (M.curve.marking (Fin.last (l+1)) y)
      let O := connectedComponentIn ((ξ.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left)
        (C.marking (Fin.last m) y)
      have arm : moving H V t ((markedMapPull Y.over.hom _ w).obj Q) := by
        constructor
        · intro g hg
          obtain ⟨z,hz,hm⟩ := hQ.2 g hg
          obtain ⟨u,hu,he⟩ := bigJFixed_pull_period A Q w _ z hz hm
          let T₀ := yonedaGrp.obj T'
          have eq : T₀.map w.op (show T₀.obj (op D) from
              SemiCartesianMonoidalCategory.toUnit D ≫ g) =
              (show T₀.obj (op V) from SemiCartesianMonoidalCategory.toUnit V ≫ g) := by
            change w ≫ SemiCartesianMonoidalCategory.toUnit D ≫ g =
              SemiCartesianMonoidalCategory.toUnit V ≫ g
            rw [← Category.assoc,SemiCartesianMonoidalCategory.comp_toUnit]
          rw [eq] at he
          exact ⟨u,hu,he⟩
        · refine ⟨?_, fun hh => bigJFixed_power_pull A Q w (pieces hh).2⟩
          apply bigJFixed_arm_pull Q w t s tw (Set.range i₀.left) (Fin.last k) y
          have : Subsingleton (Over.mk (𝟙 S)).left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
          exact bigJFixed_arm_point (Set.range i₀.left) y ξ X Z (e := e) c cl cr
            (C.marking (Fin.last m) y) node sub
      exact bigJFixed_graft_family i₀ ((markedMapPull Y.over.hom n (w ≫ a)).obj F)
        ((markedMapPull Y.over.hom _ w).obj P) ((markedMapPull Y.over.hom _ w).obj Q)
        (e := e) out p left right (fun {_} => moving H V t) (fun j => M.curve.marking j.castSucc y ∈ U)
        (fun j => C.marking j.castSucc y ∈ O) hn hl
        (HilbertGraph.markedMapPull_isStableMap Y.over.hom _ w Q hQ.1) arm star
/-- A periodic stable family with stationary output germ admits a
star decomposition over a connected smooth chart through the specified
point. Original inputs on the output core are free central slots. -/
theorem bigJFixed_local_star :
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
    let moving := fun (V : Over S) (s : Over.mk (𝟙 S) ⟶ V) {n : ℕ}
        (Q : MarkedMapObject Y.over.hom V.hom (n+1)) =>
      let Z := (markedMapPull Y.over.hom _ s).obj Q
      let z := Z.of.obj.curve.marking (Fin.last n) (IsLocalRing.closedPoint ℂ)
      periodic V Q ∧ connectedComponentIn ((Z.of.obj.map ≫ pullback.fst _ _) ⁻¹'
        Set.range i₀.left) z = {z}
    let K := fun (B : Over S) (m : ℕ) (F : MarkedMapObject Y.over.hom B.hom (m+1))
        (r : Over.mk (𝟙 S) ⟶ B) =>
      let X := (markedMapPull Y.over.hom _ r).obj F
      let y := IsLocalRing.closedPoint ℂ
      let core := connectedComponentIn ((X.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left)
        (X.of.obj.curve.marking (Fin.last m) y)
      ∃ (V : Over S) (_ : ConnectedSpace V.left) (_ : IsAffine V.left) (v : V ⟶ B), Smooth v.left ∧
        ∃ s : Over.mk (𝟙 S) ⟶ V, s ≫ v = r ∧
        let G := (markedMapPull Y.over.hom _ v).obj F
        ∃ d : BigJFixedStarFamily i₀ (B := V) G,
          (∀ j (b : Fin (d.count j)) (x : V.left),
            d.right j ((d.arm j).of.obj.curve.marking b.castSucc x) ∉ Set.range d.left) ∧
          (∀ j, moving V s (d.arm j)) ∧
          ∀ a : Fin m, X.of.obj.curve.marking a.castSucc y ∈ core →
            ∃ w : Fin d.slots, w ∉ Set.range d.slot ∧
              d.centre.of.obj.curve.marking w.castSucc ≫ d.left = G.of.obj.curve.marking a.castSucc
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
  have step := bigJFixed_local_star_power Y F₀ i₀ hfix b
  intro A periodic moving K R ring noe conn base m F r n ξ stable per hit germ
  obtain ⟨V,cv,av,v,sv,s,hs,d,havoid,hm,hfree⟩ :=
    step R base m F r stable per hit germ False False.elim
  exact ⟨V,cv,av,v,sv,s,hs,d,havoid,fun j => ⟨(hm j).1,(hm j).2.1⟩,hfree⟩
end HodgeAtoms
