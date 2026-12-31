module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.local_star
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reference_tuple_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_singleton
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_iso
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open Stack IsLocalRing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

/-- A periodic family with power symmetry and stationary output admits
a smooth chart through the chosen point with a single ordered tuple
and projections realizing it over every complex fibre. -/
theorem bigJFixed_reference_local_lift :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
    ∀ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let act := TargetPresheafAction.ofModObj T' Y.over
    let periodic := fun (W : Over S) {k} (M : MarkedMapObject Y.over.hom W.hom k) =>
      ∀ g : Over.mk (𝟙 S) ⟶ (T').X, IsOfFinOrder g →
        ∃ z : M.of.obj.curve ≅ M.of.obj.curve, IsOfFinOrder (End.of z.hom.hom) ∧
          z.hom.hom ≫ M.of.obj.map = M.of.obj.map ≫
            (act.act W (SemiCartesianMonoidalCategory.toUnit W ≫ g)).hom
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [ConnectedSpace (Spec (.of R))] (base : Spec (.of R) ⟶ S) [LocallyOfFiniteType base]
      (m : ℕ) (H : MarkedMapObject Y.over.hom base (m+1))
      (r : Over.mk (𝟙 S) ⟶ Over.mk base),
    let m₁ := m + 1
    let ξ := (markedMapPull Y.over.hom m₁ r).obj H
    H.of.obj.IsStableMap → periodic (Over.mk base) H →
      (∃ q : ComplexPoint F.over, ξ.of.obj.curve.marking (Fin.last m) ≫
        ξ.of.obj.map ≫ pullback.fst _ _ = (Point.map i q).left) →
      (∀ (Q' : Over S) [IsIntegral Q'.left] [UniversallyOpen Q'.hom]
        (j : Q'.left ⟶ ξ.of.obj.curve.total) (_ : j ≫ ξ.of.obj.curve.toBase = Q'.hom)
        (_ : ξ.of.obj.curve.marking (Fin.last m) (IsLocalRing.closedPoint ℂ) ∈ Set.range j)
        (f : Q' ⟶ Y.over), j ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left →
        f ∈ (fixedPointFunctor (T').X Y.over).obj (op Q')) →
    BigJFixedPowerSymmetry (U := Over.mk base) act H →
    ∀ {n s : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s)
      (e : effectiveNumericalCurveClasses F.over.hom)
      (d : Fin s → effectiveNumericalCurveClasses Y.over.hom),
    (∀ w, w ∉ Set.range u ↔ (Finset.univ.filter fun a => σ a = w).card = 1 ∧ d w = 0) →
    IsBigJFixedShape Y F i ξ ⟨s,e,σ,d⟩ →
    let thin := fun (U : Over S) {k : ℕ} (B : MarkedMapObject Y.over.hom U.hom (k+1)) (p : Over.mk (𝟙 S) ⟶ U) =>
      let Q := (markedMapPull Y.over.hom (k+1) p).obj B
      let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
      connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z}
    ∀ (A : ℕ → ↥(effectiveNumericalCurveClasses Y.over.hom) → Type)
      (tag : ∀ k d, A k d → MarkedMapObject Y.over.hom (𝟙 S) (k+1) → Prop)
      (Lift : ∀ (V : Over S) k d, A k d → MarkedMapObject Y.over.hom V.hom (k+1) → Prop),
    (∀ (U : Over S) [ConnectedSpace U.left] [IsAffine U.left] [LocallyOfFiniteType U.hom],
      ∀ k d (B : MarkedMapObject Y.over.hom U.hom (k+1)),
      B.of.obj.IsStableMap → BigJFixedPowerSymmetry act B →
      (∀ p, thin U B p) →
      (∃ β ∈ representedStableMapHomologyClasses Y.over d,
        markedMapDescendedDegreeOpen Y.structureMap (k+1) U B β = ⊤) →
      ∃ a : A k d, Lift U k d a B ∧ ∀ p : Over.mk (𝟙 S) ⟶ U, ∃ x, tag k d a x ∧
        Nonempty ((markedMapPull Y.over.hom (k+1) p).obj B ≅ x)) →
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let W := Fin.cons (α := fun _ : Fin (n+1) => Over S) F.over (fun _ => Y.over)
    let inc := Fin.cons (α := fun j => W j ⟶ Y.over) i (fun _ => 𝟙 Y.over)
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (s+1) (fun j => k j + 1)
    let data := fun (U : Over S) (G : MarkedMapObject Y.over.hom U.hom (m+1))
        (P : ∀ j, MarkedMapObject (W j).hom U.hom (N j)) (v : Over.mk (𝟙 S) ⟶ U) =>
      ∃ (b : ∀ j, (P j).of.obj.curve.total ⟶ G.of.obj.curve.total)
        (part : Fin (m+1) → Fin (n+1)) (lab : ∀ a, Fin (N (part a))),
      let c := fun a => (⟨part a,lab a⟩ : Σ j, Fin (N j))
      c (Fin.last m) = ⟨0,Fin.last s⟩ ∧
      (∀ a : Fin m, σ a ∉ Set.range u → c a.castSucc = ⟨0,(σ a).castSucc⟩) ∧
      (∀ j (a : Fin (k j)), c ((L (u j)).orderEmbOfFin rfl a).castSucc = ⟨j.succ,a.castSucc⟩) ∧
      (∀ j, (P j).of.obj.IsStableMap) ∧
      (∀ j, IsClosedImmersion (b j)) ∧
      (∀ j, b j ≫ G.of.obj.curve.toBase = (P j).of.obj.curve.toBase) ∧
      (∀ j, b j ≫ G.of.obj.map ≫ pullback.fst _ _ =
        (P j).of.obj.map ≫ pullback.fst _ _ ≫ (inc j).left) ∧
      (∀ j, (P 0).of.obj.curve.marking (u j).castSucc ≫ b 0 =
        (P j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ b j.succ) ∧
      (∀ a, (P (part a)).of.obj.curve.marking (lab a) ≫ b (part a) = G.of.obj.curve.marking a) ∧
      (∀ (Z : Scheme.{0}) (f : ∀ j, (P j).of.obj.curve.total ⟶ Z),
        (∀ j, (P 0).of.obj.curve.marking (u j).castSucc ≫ f 0 =
          (P j.succ).of.obj.curve.marking (Fin.last (k j)) ≫ f j.succ) →
        ∃! l : G.of.obj.curve.total ⟶ Z, ∀ j, b j ≫ l = f j) ∧
      ∀ j : Fin n, let Q := (markedMapPull Y.over.hom (k j+1) v).obj (P j.succ)
                   let z := Q.of.obj.curve.marking (Fin.last _) (closedPoint ℂ)
                   connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i.left) z = {z}
    let C := ↥(representedStableMapNumericalFiber F e)
    let Tuple := C × (∀ j, A (k j) (d (u j)))
    ∃ (V : Over S) (_ : ConnectedSpace V.left) (_ : IsAffine V.left) (v : V ⟶ Over.mk base), Smooth v.left ∧
      ∃ w : Over.mk (𝟙 S) ⟶ V, w ≫ v = r ∧
      let G := (markedMapPull Y.over.hom _ v).obj H
      ∃ (z : Tuple) (P : ∀ j, MarkedMapObject (W j).hom V.hom (N j)),
        (∀ p, data V G P p) ∧
        markedMapDescendedDegreeOpen F.structureMap (s+1) V (P 0) z.1.val.2 = ⊤ ∧
        (∀ j, Lift V _ _ (z.2 j) (P j.succ)) ∧
        ∀ p : Over.mk (𝟙 S) ⟶ V, ∀ j, ∃ x, tag _ _ (z.2 j) x ∧ Nonempty
          ((markedMapPull Y.over.hom (k j+1) p).obj (P j.succ) ≅ x) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F i hi hfix b
  have star := bigJFixed_local_star_power Y F i hfix b
  have iso := fun (U : Over S) [PreconnectedSpace U.left] [IsLocallyNoetherian U.left] {m : ℕ} =>
    bigJFixed_arm_singleton Y F i hfix b U (m := m)
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro A₀ periodic R _ _ _ base _ m H r m₁ ξ stable per hit germ pow n s u σ e d free sh
    thin A tag Lift label L k W inc N data C Tuple
  obtain ⟨V,conn,aff,v,sm,w,hw,D,_,moving,_⟩ :=
    star R base m H r stable per hit germ True (fun _ => pow)
  have : LocallyOfFiniteType V.hom := by
    rw [← Over.w v]
    exact inferInstanceAs (LocallyOfFiniteType (v.left ≫ base))
  have : QuasiCompact V.hom := (quasiCompact_iff_compactSpace V.hom).mpr inferInstance
  have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian V.hom
  let G := (markedMapPull Y.over.hom _ v).obj H
  have h := iso V G D w (fun j => ⟨(moving j).1,(moving j).2.1⟩)
  have hs : IsBigJFixedShape Y F i ((markedMapPull Y.over.hom _ w).obj G) ⟨s,e,σ,d⟩ := by
    apply bigJFixed_shape_iso Y F i ((markedMapPullComp Y.over.hom (m+1) v w).app H).hom
    rw [hw]
    exact sh
  exact ⟨V,conn,aff,v,sm,w,hw,bigJFixed_reference_tuple_lift Y F i u σ e d free A₀ V G D w hs
    (fun j => (moving j).2.2 trivial) h A tag Lift (label V)⟩
end HodgeAtoms
