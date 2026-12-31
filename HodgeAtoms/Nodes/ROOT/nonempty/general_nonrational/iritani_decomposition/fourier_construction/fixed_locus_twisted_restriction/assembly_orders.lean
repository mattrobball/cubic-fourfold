module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_rows
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_orders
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
private theorem changeInclusion {R Z Z' : StackOver S} {M : FppfSliceStack S}
    {n : ℕ} {I : Type} {ρ : I ↪ Equiv.Perm (Fin n)}
    {ψ : StackOver.Hom (OnBase M) R} {D : ClosedSubstack (OnBase M).X}
    {f : StackOver.Hom Z R} {g : StackOver.Hom Z' R}
    (h : Z = Z') (e : HEq f g) :
    bigJFixed_hasOrderingCharts ρ ψ g D → bigJFixed_hasOrderingCharts ρ ψ f D := by
  subst Z'
  cases eq_of_heq e
  exact id

/-- On each ambient class the ordered data imply all chart requirements.
Only the virtual and insertion comparisons on the actual gluings remain. -/
theorem BigJAssembly.degreeFromGluings :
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
    ∀ towers : r.T → Tower r,
    let M := fun t => (towers t).X
    ∀ (e : ∀ t, StackOver.Hom (OnBase (M t)) (D t).1),
    (∀ t, (e t).left.IsFiberwiseEquiv) →
    ∀ g₀ : Index,
    let total := g₀.val.2
    ∀ δ₀ : {δ : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny δ},
    let h := h₀ + 1
    let P := degreeStableMapProperty Y h total
    letI := degreeStableMapProperty_isClosed Y h total
    letI := CategoryTheory.Mod.scalarRestriction δ₀.val.hom.hom Y.over
    let ambient := stableMapEquivariantChowStack Y T' hT h total (𝟙 T')
    ∀ (R₀ : ReparametrizedHomotopyFixedData ambient.stack ambient.action)
      (J₀ : ∀ c, FixedComponentLocalizationInclusion ambient R₀.toOriginalOver c)
      (line : StackFiniteLocallyFreeModule (stackActionQuotient T' ambient.stack ambient.action).X),
    IsStableMapQuotientMarkedLine Y T' hT h total (𝟙 T') (Fin.last h₀) line →
    let point := Over.mk (𝟙 S)
    let q₀ := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op point)
    let geom := fun c => ∃ w : (J₀ c).stack.val.obj ⟨op point⟩,
      IsBigJFixedShape Y F i (((J₀ c).equivariant.app ⟨q₀⟩).toFunctor.obj w).obj ⟨m,d₀,σ,d₁⟩
    IsSeparatedDMFiniteType R₀.stackOver →
    ∀ num₀ : A g₀ ≃ ConnectedComponents (StackPoints R₀.stackOver.X),
    (∀ c, selected g₀ c → geom (num₀ c)) →
    (∀ c, geom (num₀ c) → ¬ selected g₀ c → values g₀ c = 0) →
    ∀ fixedData : ∀ c, geom (num₀ c) → Fixed R₀.stackOver (num₀ c),
    (∀ c g, values g₀ c = (fixedData c g).v (fixedData c g).V) →
    (∀ c g, (fixedData c g).Z = OnBase (J₀ (num₀ c)).stack ∧
      HEq (fixedData c g).ι (J₀ (num₀ c)).component) →
    (∀ (tags : ∀ l, U l → MarkedMapObject Y.over.hom (𝟙 S) (m₁ l+1) → Prop)
      (ψ : ∀ t, glue t = total → StackOver.Hom (OnBase (M t)) R₀.stackOver),
    (∀ (s : Tuple) (hs : glue s = total),
    let X := M s
    let d := s.1.val.2
    let β := fun j => (s.2 j).1.val.2
    let p := sliceMapOfStackOverHom (F := X) (H := C s) (cmp (e s) (D s).2.1)
    let q := fun j => sliceMapOfStackOverHom (F := X)
      (H := (Z (pack j) (s.2 j).1).stack)
      (cmp (cmp (cmp (e s) ((D s).2.2 j)) (arm s j).component) (R (pack j) (s.2 j).1).toOriginalOver)
    ∃ α : X.val ⟶ P.fullsubcategory,
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((ψ s hs).left.vcomp R₀.toOriginalOver.left)
      (StackOver.ofSliceMap X.property.1 ambient.stack.property.1 X.property.2 ambient.stack.property.2 α).left) ∧
    bigJFixed_isOrderedGluing i u σ d β total X p q α (fun j => tags _ (s.2 j))
      (fun V j => lift V _ (s.2 j))) →
    ∀ c (g : geom (num₀ c)) t (ht : glue t = total)
      (p : Part (towers t) (fixedData c g) (ψ t ht)) (b : Split p),
      b.ClassEq ∧ CapInputs (towers t) _ _ p.hB (p.D.inclusionOver (OnBase (M t))) b.q _
        (fixedData c g).v) →
    ∃ d : InDegree towers g₀, DegreeComparison d := by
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
    towers M e he g₀ total δ₀ h P
  let := degreeStableMapProperty_isClosed Y h total
  let := CategoryTheory.Mod.scalarRestriction δ₀.val.hom.hom Y.over
  intro ambient R₀ J₀ line hline point q₀ geom hR num₀ incl zero fixedData hf hi₀ localData
  with_reducible_and_instances
    have ord := bigJFixed_matching_orders Y F i hfix fixed
    extract_lets -descend at ord
    specialize ord ρ
    extract_lets -descend at ord
    specialize ord R ft inc nil
    extract_lets -descend at ord
    specialize ord criterion moving degree endpt fac u σ d₀ d₁ free stable
    extract_lets -descend at ord
    specialize ord M e he total δ₀
    extract_lets -descend at ord
    have res := ord R₀ J₀ line hline
    extract_lets -descend at res
    refine res.elim fun tags tr => tr.elim fun ψ data => ?_
    let d : InDegree towers g₀ := ⟨R₀.stackOver,hR,num₀,fun c => geom (num₀ c),incl,zero,
      fixedData,hf,ψ,fun t ht c => data.1 t ht (num₀ c)⟩
    refine ⟨d,?_,localData tags ψ data.2.1⟩
    intro c g
    refine (data.2.2 (num₀ c) g).imp fun z hz => ⟨hz.1,?_⟩
    intro t ht p
    exact changeInclusion (M := M t) (hi₀ c g).1 (hi₀ c g).2
      (hz.2 t ht p.D p.hD hR p.ho)

end HodgeAtoms
