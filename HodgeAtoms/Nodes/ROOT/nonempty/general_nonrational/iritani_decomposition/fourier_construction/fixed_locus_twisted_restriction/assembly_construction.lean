module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_orders
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_tuple
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_tuple.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_frame_of_shape
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open Stack
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

open scoped TensorProduct Classical
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ
set_option cleanup.letToHave false

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open IsLocalRing
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

open BigJAssembly
/-- A single ordered model for every tuple together with local comparisons
using the given maps into the ordered matching. -/
def BigJAssembly.MatchConstruction
    (r : Request) (D : r.T → StackOver S)
    (data : r.T → Tower r → Prop)
    (localData : ∀ t : r.T, ∀ a : Tower r,
      StackOver.Hom (OnBase a.X) (D t) → Prop) : Prop :=
    ∀ t : r.T, ∃ (a : Tower r) (e : StackOver.Hom (OnBase a.X) (D t)),
    e.left.IsFiberwiseEquiv ∧
    (a.V ≠ 0 → r.glue t ∈ representedStableMapHomologyClasses r.Y.over r.d) ∧
    data t a ∧ localData t a e

theorem BigJAssembly.matchConstruction_iff
    (r : Request) (D : r.T → StackOver S)
    (data : r.T → Tower r → Prop)
    (localData : ∀ t : r.T, ∀ a : Tower r,
      StackOver.Hom (OnBase a.X) (D t) → Prop) : MatchConstruction r D data localData ↔
    ∀ t : r.T, ∃ (a : Tower r) (e : StackOver.Hom (OnBase a.X) (D t)),
    e.left.IsFiberwiseEquiv ∧
    (a.V ≠ 0 → r.glue t ∈ representedStableMapHomologyClasses r.Y.over r.d) ∧
    data t a ∧ localData t a e := Iff.rfl

/-- From ordered gluing data and local comparisons obtain the partition
with its chart counts for all ambient classes. -/
theorem BigJAssembly.compareConstruction :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
    IsTorusFixedComponent Y F i →
    i ∈ (fixedPointFunctor (T').X Y.over).obj (op F.over) →
    let Param := {p : ℕ × ↥(effectiveNumericalCurveClasses Y.over.hom) // p.2 ≠ 0 ∨ 3 ≤ p.1 + 1}
    let m₁ := fun l : Param => l.val.1
    let J := fun l : Param => ↥(representedStableMapNumericalFiber Y l.val.2)
    let hT : IsSplitTorusOver T' := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ ρ : ∀ l, J l → {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    let Z := fun l (j : J l) =>
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
      stableMapEquivariantChowStack Y T' hT (m₁ l+1) j.val.2 (𝟙 T')
    ∀ R : ∀ l j, ReparametrizedHomotopyFixedData (Z l j).stack (Z l j).action,
    let K := fun l j => ConnectedComponents (StackPoints (R l j).stackOver.X)
    ∀ (_fK : ∀ l j, Fintype (K l j))
      (inc : ∀ l j c, FixedComponentLocalizationInclusion (Z l j) (R l j).toOriginalOver c)
      (nil : ∀ l j, K l j → Prop),
    let X := fun l j c => StackOver.ofSlice (inc l j c).stack.val
      (inc l j c).stack.property.1 (inc l j c).stack.property.2
    let f := fun l (j : J l) (c : K l j) (a : Fin (m₁ l+1)) =>
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
      cmp (inc l j c).component (cmp (R l j).toOriginalOver
        (stableMapMarkedEvaluationOver Y T' hT (m₁ l+1) j.val.2 (𝟙 T') a))
    let hit := fun l j c => ∃ (x : (X l j c).X.toSchPseudofunctor.obj ⟨op S⟩) (p : S ⟶ F.scheme),
      p ≫ i.left = (((f l j c (Fin.last (m₁ l))).left.app ⟨op S⟩).toFunctor.obj x).down.as
    let num := fun l j => (Fintype.equivFin (K l j)).symm
    let U := fun l => Σ j, {a : Fin (Fintype.card (K l j)) //
      ¬ nil l j (num l j a) ∧ hit l j (num l j a)}
    let idx := fun l (x : U l) => num l x.1 x.2.val
    let I := fun l (x : U l) => inc l x.1 (idx l x)
    (∀ l j, letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l j).val.hom.hom Y.over
          let X := Z l j
          ∃ L : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X,
            IsStableMapQuotientMarkedLine Y T' hT (m₁ l+1) j.val.2 (𝟙 T') (Fin.last (m₁ l)) L ∧
            ∀ c, let Q := trivialEquivariantDMStack (inc l j c).stack (inc l j c).isDM 1
                 nil l j c ↔ IsNilpotent (localizedEquivariantChernCap Q
                   (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' Q.stack X.stack
                     Q.action X.action (inc l j c).equivariant).left L) 1)) →
    (∀ l (x : U l),
      letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (ρ l x.1).val.hom.hom Y.over
      let H := Z l x.1
      let Q := trivialEquivariantDMStack (I l x).stack (I l x).isDM 1
      ∃ M : StackFiniteLocallyFreeModule (stackActionQuotient T' H.stack H.action).X,
      IsStableMapQuotientMarkedLine Y T' hT (m₁ l+1) x.1.val.2 (𝟙 T') (Fin.last _) M ∧
      ¬ IsNilpotent (localizedEquivariantChernCap Q
        (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' Q.stack H.stack
          Q.action H.action (I l x).equivariant).left M) 1)) →
    let lift := fun (V : Over S) l (x : U l) (B : MarkedMapObject Y.over.hom V.hom (m₁ l+1)) =>
      ∃ y : (I l x).stack.val.obj ⟨op V⟩, Nonempty
        ((((sliceMapOfStackOverHom (F := (I l x).stack) (H := (Z l x.1).stack)
          (cmp (I l x).component (R l x.1).toOriginalOver)).app ⟨op V⟩).toFunctor.obj y).obj ≅ B)
    (∀ V l (x : U l) B, lift V l x B →
      markedMapDescendedDegreeOpen Y.structureMap (m₁ l+1) V B x.1.val.2 = ⊤) →
    let map := StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map i)
    ∀ endpt : ∀ l j c, hit l j c → StackOver.Hom (X l j c) Rep(F.over),
    (∀ l j c hh V z, pt(map,V).obj (pt(endpt l j c hh,V).obj z) =
      pt(f l j c (Fin.last (m₁ l)),V).obj z) →
    ∀ {h₀ m n : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h₀ → Fin m)
      (d₀ : effectiveNumericalCurveClasses F.over.hom)
      (d₁ : Fin m → effectiveNumericalCurveClasses Y.over.hom),
    let marks := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (marks (u j)).card
    (∀ w, w ∉ Set.range u ↔ (marks w).card = 1 ∧ d₁ w = 0) →
    ∀ stable : ∀ j, d₁ (u j) ≠ 0 ∨ 3 ≤ k j + 1,
    let pack := fun j => (⟨(k j,d₁ (u j)),stable j⟩ : Param)
    let Tuple := ↥(representedStableMapNumericalFiber F d₀) × (∀ j, U (pack j))
    let glue := fun t : Tuple => (show IntegralSingularHomology 2 (ComplexPoint Y.over) from
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map i) t.1.val.2) +
        ∑ j, (t.2 j).1.val.2
    let ok := fun (z t : Tuple) (π : Equiv.Perm (Fin n)) =>
      (∀ a j, σ a = u j → π j = j) ∧ (∀ j, d₁ (u (π j)) = d₁ (u j)) ∧
      t.1 = z.1 ∧ ∀ j, HEq (t.2 j) (z.2 (π j))
    let C : Tuple → FppfSliceStack S := fun t =>
      letI := degreeStableMapProperty_isClosed F (m+1) t.1.val.2
      ⟨(degreeStableMapProperty F (m+1) t.1.val.2).fullsubcategory,
        HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (m+1) t.1.val.2,
        HilbertGraph.homologicalDegreeComponent_isStack.{0} F (m+1) t.1.val.2⟩
    let a := fun t j => (sliceStackMapToScheme (X := C t) (V := F.over)
      (stableMapSliceMarkedEvaluation F (m+1) t.1.val.2 (u j).castSucc)).val
    let arm := fun (t : Tuple) j => I (pack j) (t.2 j)
    let b := fun (t : Tuple) j => endpt (pack j) (t.2 j).1 (idx (pack j) (t.2 j)) (t.2 j).2.2.2
    let D := fun t => bigJFixedOrderedMatching (C := OnBase (C t)) (F := Rep(F.over))
      (fun j => OnBase (arm t j).stack) (a t) (b t)
    ∀ (δ : effectiveNumericalCurveClasses Y.over.hom),
    let Index := ↥(representedStableMapNumericalFiber Y δ)
    ∀ (A : Index → Type) (selected : ∀ i, A i → Prop) (values : ∀ i, A i → Laur)
      (k₀ : Fin m → ℕ) (j₀ : ℕ) (ev : Tuple → (Fin m → ℕ) → Laur),
    let r : Request := ⟨Y,δ,A,selected,values,n,m,(Finset.univ.map u)ᶜ,k₀,j₀,Tuple,ev,glue,ok⟩
    ∀ (refineBy : Index → {δ : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny δ})
      (frames : ∀ g₀ : Index,
        letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction (refineBy g₀).val.hom.hom Y.over
        DegreeFrame Y hT F i h₀ g₀.val.2 d₀ σ d₁ (A g₀) (selected g₀) (values g₀)),
    MatchConstruction r (fun t => (D t).1) TupleData (fun s tower e =>
    let X := tower.X
    ∀ g₀ : Index,
    let total := g₀.val.2
    let δ₀ := refineBy g₀
    let h := h₀ + 1
    let P := degreeStableMapProperty Y h total
    letI := degreeStableMapProperty_isClosed Y h total
    letI := CategoryTheory.Mod.scalarRestriction δ₀.val.hom.hom Y.over
    let ambient := stableMapEquivariantChowStack Y T' hT h total (𝟙 T')
    let fr := frames g₀
    let R₀ := fr.R
    let J₀ := fr.I
    let point := Over.mk (𝟙 S)
    let q₀ := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op point)
    let geom := fun c => ∃ w : (J₀ c).stack.val.obj ⟨op point⟩,
      IsBigJFixedShape Y F i (((J₀ c).equivariant.app ⟨q₀⟩).toFunctor.obj w).obj ⟨m,d₀,σ,d₁⟩
    let num₀ := fr.num
    let fixedData := fr.f
    ∀ (tags : ∀ l, U l → MarkedMapObject Y.over.hom (𝟙 S) (m₁ l+1) → Prop)
      (ψ : StackOver.Hom (OnBase X) R₀.stackOver), glue s = total →
    (let X := tower.X
    let d := s.1.val.2
    let β := fun j => (s.2 j).1.val.2
    let p := sliceMapOfStackOverHom (F := X) (H := C s) (cmp e (D s).2.1)
    let q := fun j => sliceMapOfStackOverHom (F := X)
      (H := (Z (pack j) (s.2 j).1).stack)
      (cmp (cmp (cmp e ((D s).2.2 j)) (arm s j).component) (R (pack j) (s.2 j).1).toOriginalOver)
    ∃ α : X.val ⟶ P.fullsubcategory,
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (ψ.left.vcomp R₀.toOriginalOver.left)
      (StackOver.ofSliceMap X.property.1 ambient.stack.property.1 X.property.2 ambient.stack.property.2 α).left) ∧
    bigJFixed_isOrderedGluing i u σ d β total X p q α (fun j => tags _ (s.2 j))
      (fun V j => lift V _ (s.2 j))) →
    ∀ c (g : geom (num₀ c))
      (p : Part tower (fixedData c g) ψ) (b : Split p),
      b.ClassInput ∧ b.CapData) →
    Nonempty (Matching r) := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F i hi hfix fixed Param m₁ J hT
  let := (torusReparametrizations_isFiltered hT).1
  intro ρ Z R K ft inc nil X f hit num U idx I criterion moving lift degree map endpt fac
    h₀ m n u σ d₀ d₁ marks k free stable pack Tuple glue ok C a arm b D δ Index A selected values k₀ j₀ ev r
    refineBy frames source
  let restrict := fun g₀ => CategoryTheory.Mod.scalarRestriction (refineBy g₀).val.hom.hom Y.over
  with_reducible_and_instances
    have endData := (matchConstruction_iff _ _ _ _).mp source
    let towers := fun t => (endData t).choose
    let map₀ := fun t => (endData t).choose_spec.choose
    have data := fun t => (endData t).choose_spec.choose_spec
    suffices rows : ∀ i, ∃ d : InDegree towers i, DegreeComparison d by
      exact ⟨⟨towers, fun t => (data t).2.1, fun t => tupleValue t _ (data t).2.2.1,
        fun i => (rows i).choose, fun i => (rows i).choose_spec⟩⟩
    have finish := degreeFromGluings Y F i hfix fixed
    extract_lets -descend at finish
    specialize finish ρ
    extract_lets -descend at finish
    specialize finish R ft inc nil
    extract_lets -descend at finish
    specialize finish criterion moving degree endpt fac u σ d₀ d₁ free stable
    extract_lets -descend at finish
    specialize finish δ A selected values k₀ j₀ ev
    extract_lets -descend at finish
    specialize finish towers map₀ (fun t => (data t).1)
    intro totalIdx
    let : ModObj (T').X Y.over := restrict totalIdx
    let fr := frames totalIdx
    refine finish totalIdx (refineBy totalIdx) fr.R fr.I (fr.L (Fin.last h₀)) (fr.hL _)
      fr.hR fr.num fr.incl fr.zero fr.f fr.hf fr.inc ?_
    intro tags ψ gl c₀ g t ht p₀ b₀
    have degData := (data t).2.2.2 totalIdx
    extract_lets -descend at degData
    have loc := degData tags (ψ t ht) ht (gl t ht) c₀ g p₀ b₀
    exact ⟨b₀.classOfInput loc.1,b₀.capOfInput loc.2⟩

end HodgeAtoms
