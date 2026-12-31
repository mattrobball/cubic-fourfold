module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_diagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_class.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
public noncomputable section
open CategoryTheory
open scoped MonObj
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology
open HodgeAtoms.Stack Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct
namespace HodgeAtoms
open QRR
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)

local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "Wts(" A ")" => Idx → StackFiniteLocallyFreeModule (Base(A)).X
local notation "PB(" π "," B ")" => stackFiniteLocallyFree_pullback π B

set_option cleanup.letToHave false

local notation "θ(" X ")" => (ordinaryCohomologyParity X).toRingEquiv.toRingHom
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

local notation "P(" X ")" => Polynomial (OrdinaryCohomologyRing (ComplexPoint X) ℂ)
local notation "pb(" p ")" => ((fun {X X' : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ X') =>
  show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
    ordinaryCohomologyPullback ℂ (complexAnalytification.map f).hom) p)
local notation "pm(" f ")" => Polynomial.mapRingHom (pb(f)).toRingHom
local notation "Hom" => StackOver.Hom
local notation "cmp(" f "," g ")" => @CategoryStruct.comp (Over (schemeStack S₀)) inferInstance _ _ _ f g

attribute [local instance] smallEtaleHasDerivedCategory

local notation "pt₀" => (⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩ : StackOver S₀)
local notation "out(" F ")" => (StackOver.Hom.mk' (Base(F)).toBase (fun _ _ => rfl) :
  StackOver.Hom (Base(F)) pt₀)

open BigJAssembly AlgebraicTopology.Singular
open scoped Classical
attribute [local instance] degreeStableMapProperty_isClosed

local notation "Open(" A "," X ";" j ")" => representableOpenImmersion
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X)) (StackInGroupoids.toSchPseudofunctor (StackOver.X A)) j

local notation "comp₂" => @CategoryStruct.comp (Over (schemeStack S₀)) inferInstance _ _ _
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

/-- Relative comparison over the diagonal and its compatibility
with the pulled fixed theory on the ordered open part. -/
structure BigJAssembly.DiagonalNormalization
    {P B D : StackOver S₀} (hP : IsSeparatedDMFiniteType P) (hB : IsSeparatedDMFiniteType B)
    {t : ℤ} (hD : SmoothAlgebraicStackOfDimension D t)
    (k : StackOver.Hom P D) (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
    {Z : Over S₀} (δ : ℕ) (hS : IsAlgebraicStack (schemeStack S₀))
    (g : StackInGroupoids.Hom B.X P.X) (u : StackInGroupoids.Hom B.X (schemeStack Z.left))
    (z : StackInGroupoids.Hom (schemeStack Z.left) (schemeStack S₀))
    (t₁ t₂ : StackInGroupoids.Hom P.X (schemeStack Z.left))
    (hpt : SmoothAlgebraicStackOfDimension pt₀ 0) (m₁ m₀ : ℕ)
    {Z₀ : StackOver S₀} (hZ₀ : IsSeparatedDMFiniteType Z₀)
    (p₀ : StackOver.Hom Z₀ pt₀) (f₀ : StackOver.Hom B Z₀)
    (F₀ : RelativePerfectObstructionTheory p₀.left hZ₀.1 hpt.1) : Prop where
  out :
        ∃ (q : StackOver.Hom B D) (_ : q.left = g.vcomp k.left)
          (M : DerivedCategory (DifferentialStackModules B.X))
          (P₀ : RelativeDmCotangentPresentation q.left)
          (ψ₀ : M ⟶ P₀.cotangentObject hB.1 hD.1)
          (_ : IsIso ((homologyFunctor _ 0).map ψ₀))
          (_ : Epi ((homologyFunctor _ (-1)).map ψ₀))
          (ε₁ : Cell(B.X, schemeStack Z.left; g.vcomp t₁, u))
          (ε₂ : Cell(B.X, schemeStack Z.left; g.vcomp t₂, u))
          (d₁ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₁.vcomp z, k.left.vcomp D.toBase))
          (d₂ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₂.vcomp z, k.left.vcomp D.toBase))
          (pres : RelativeDmCotangentPresentation z) (Ω : Mod[schemeStack Z.left])
          (_ : SheafOfModules.isFiniteLocallyFree
            (ringCatSheaf (structureSheafCommRing (schemeStack Z.left).toSchPseudofunctor)) Ω)
          (_ : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
            (structureSheafComparison B.X).inv).obj (dmModulePullbackObj (SDM Z.left) hB.1 u Ω)) δ)
          (φ : (deg(schemeStack Z.left,0)).obj Ω ≅ pres.cotangentObject (SDM Z.left) hS)
          (tri : CoincidenceTriangle hB.1 hS G M t₁ t₂ z D.toBase g u ε₁ ε₂ d₁ d₂ pres φ)
          (_ : ∀ dQ : Cell(B.X, schemeStack (Spec (CommRingCat.of ℂ)); u.vcomp z, q.left.vcomp D.toBase),
            single(u,(SDM Z.left),hB.1,0,Ω) ≫ (tri.ω₂ ≫ tri.j) ≫ ψ₀ =
              (dmStackDerivedPullback u (SDM Z.left) hB.1).map φ.hom ≫
                (RelativeDmCotangentDescent (SDM Z.left) hB.1 hS hD.1 z q.left u D.toBase dQ pres
                  P₀).val)
          (p : StackOver.Hom B pt₀) (hf : p.left = q.left.vcomp D.toBase)
          (F : RelativePerfectObstructionTheory (X := B.X) (Y := schemeStack S₀) p.left hB.1 hpt.1)
          (_ : BehrendFantechiConeWitness hB hpt p F m₁ m₀)
          (Tr : StackCotangentTransitivityForComposite (X := B.X) (B := D.X) (S := schemeStack S₀)
            q.left D.toBase hB.1 hD.1 hpt.1 P₀ (hf ▸ F.presentation))
          (α₀ : DerivedCategory.Q.obj F.resolution ⟶ M)
          (δ₀ : Tr.pullback⟦(1 : ℤ)⟧ ⟶ (DerivedCategory.Q.obj F.resolution)⟦(1 : ℤ)⟧)
          (_ : Triangle.mk α₀ (ψ₀ ≫ Tr.transitivity) δ₀ ∈
            distTriang (DerivedCategory (DifferentialStackModules B.X)))
          (e₀ : (f₀.left ≫ p₀.left : B.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
            p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀))),
          F₀.IsBaseChangeCompatible F f₀.left (𝟙 (schemeStack S₀)) e₀

/-- The class comparison for every split ordering follows from the
relative normalization for the product with the prestable centre. -/
theorem BigJAssembly.positiveClassOfNormalization (req : Request) {m h : ℕ}
    (incl : Fin (m+1) ↪ Fin req.s) (σ : Fin h → Fin req.s) (powers : Fin h → ℕ)
    (F₀ : SmoothProjectiveComplexVariety) {weights : Finset ℤ}
    (norm : weights → FiniteLocallyFreeSheaf F₀.scheme)
    (β₀ : IntegralSingularHomology 2 (ComplexPoint F₀.over))
    (ζ : ULift.{0} (Fin 1) →₀ ℤ)
    (J : Fin (m+1) → FppfSliceStack S₀)
    (hJ : ∀ i, IsSeparatedDMFiniteType (Base(J i)))
    (coeff : Λ →+* Laur)
    (parts : ∀ i, Arm (J i) (hJ i) (Finset.univ.filter fun j => σ j = incl i).card)
    (L₀ : Fin (m+1) → SmoothProjectiveComplexVariety)
    (g : ∀ i, Hom (Base(J i)) (schemeOverStack (L₀ i).over))
    (ar : ∀ i, (L₀ i).over ⟶ F₀.over) (A : ∀ i, P((L₀ i).over))
    (ends : ∀ j, Hom (Base(J j)) (schemeOverStack F₀.over))
    (src₀ : Fin (req.s+1) → Polynomial (CohomologyRing F₀)) (inv : ℕ)
    (result : Tower req) (arrow : Hom (Base(result.X))
      (let s := req.s;
        let D' : FppfSliceStack S₀ := ⟨(degreeStableMapProperty F₀ (s+1) β₀).fullsubcategory,
          HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F₀ (s+1) β₀,
          HilbertGraph.homologicalDegreeComponent_isStack.{0} F₀ (s+1) β₀⟩
        let mark := fun l => (sliceStackMapToScheme (X := D') (V := F₀.over)
          (stableMapSliceMarkedEvaluation F₀ (s+1) β₀ (incl l).castSucc)).val
        let BB := fun l => Base(J l)
        let M := bigJFixedOrderedMatching BB mark ends
        M.1))
    (geom : PositiveGeometry req incl σ powers F₀ norm β₀ ζ J hJ coeff parts L₀ g ar A ends src₀ inv result arrow)
    (equiv : arrow.left.IsFiberwiseEquiv)
    {R : StackOver S₀} {comp : ConnectedComponents (StackPoints R.X)} {fixed : Fixed R comp}
    {ψ : Hom (Base(result.X)) R} {part : Part result fixed ψ} (endpoint : Split part)
    (compat :
      let F := F₀.over
      let s := req.s
      let nmark := s+1
      let embed : Fin (m+1) ↪ Fin nmark := incl.trans Fin.castSuccEmb
      let B := fun i => Base(J i)
      let cenSlice : FppfSliceStack S₀ := ⟨(degreeStableMapProperty F₀ (s+1) β₀).fullsubcategory,
        HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F₀ (s+1) β₀,
        HilbertGraph.homologicalDegreeComponent_isStack.{0} F₀ (s+1) β₀⟩
      let mark := fun j => (sliceStackMapToScheme (X := cenSlice) (V := F₀.over)
        (stableMapSliceMarkedEvaluation F₀ (s+1) β₀ j)).val
      let C := Base(cenSlice)
      let X := bigJFixedOrderedMatching (C := B (Fin.last m)) (F := baseStackL S₀)
        (fun j : Fin m => B j.castSucc) (fun _ => toBaseHomL (B (Fin.last m)))
        (fun j => toBaseHomL (B j.castSucc))
      let centre := fun i => mark (embed i)
      let branch := ends
      let proj : ∀ j, Hom X.1 (B j) :=
          Fin.lastCases (motive := fun j => Hom X.1 (B j)) X.2.1 X.2.2
      let r := toBaseHomL X.1
      let v := toBaseHomL C
      let P := StackOver.twoFibreProduct r v
      let x := StackOver.twoFibreProductFst r v
      let y := StackOver.twoFibreProductSnd r v
      let M := bigJFixedOrderedMatching B centre branch
      let Y := schemePower F (m+1)
      letI : AlgebraicGeometry.IsIntegral Y.left := (schemePower_projective_integral F₀ (m+1)).1
      let B₀ := Over.mk (pullback.fst Y.hom Y.hom ≫ Y.hom)
      let l := Fin.last m
      ∀ (hX : IsSeparatedDMFiniteType X.1)
          (cyc : Σ k, rationalChowGroup X.1.X k)
          (hC : IsSeparatedDMFiniteType C) (D : PrestableTheory F₀ nmark β₀)
          (hD : SmoothAlgebraicStackOfDimension D.base ((nmark : ℤ) - 3))
          (k : Hom C D.base) (G : RelativePerfectObstructionTheory k.left hC.1 hD.1)
          (r₁ r₀ : ℕ) (cone : BehrendFantechiConeWitness (E := G) hC hD k r₁ r₀),
          ArmCycles B (fun i => ⟨_, behrendFantechiVirtualClass (hJ i) (parts i).hA
            out(J i) (parts i).O (parts i).H⟩) cyc →
          HEq k.left D.p → HEq G D.theory.pot →
          gwVirtualDimension F₀ nmark β₀ = (nmark : ℤ) - 3 + r₀ - r₁ →
        ∀ xy : IsTwoCartesian x.left y.left X.1.toBase C.toBase,
        SmoothAlgebraicStackOfDimension (schemeOverStack Y) (TopologicalSpace.dim Y.left) →
        ∀ (hP : IsSeparatedDMFiniteType P) (hY : IsSeparatedDMFiniteType (schemeOverStack Y))
          (hB₀ : IsSeparatedDMFiniteType (schemeOverStack B₀))
          (j : Hom (schemeOverStack Y) (schemeOverStack B₀)),
          j.left = schemeStackMap (pullback.diagonal Y.hom) →
          ∀ reg : IsStackRegularClosedImmersionOfCodimension (TopologicalSpace.dim Y.left) j.left,
        ∀ (c : Hom C (schemeOverStack Y)) (β : Hom X.1 (schemeOverStack Y))
          (t : Hom P (schemeOverStack B₀)),
          (∀ V z k, (pt(c,V).obj z).down.as ≫ WidePullback.π (fun _ : Fin (m+1) => F.hom) k =
            (pt(centre k,V).obj z).down.as) →
          (∀ V z k, (pt(β,V).obj z).down.as ≫ WidePullback.π (fun _ : Fin (m+1) => F.hom) k =
            (pt(branch k,V).obj (pt(proj k,V).obj z)).down.as) →
          (∀ V z, (pt(t,V).obj z).down.as ≫ pullback.fst Y.hom Y.hom =
            (pt(β,V).obj (pt(x,V).obj z)).down.as) →
          (∀ V z, (pt(t,V).obj z).down.as ≫ pullback.snd Y.hom Y.hom =
            (pt(c,V).obj (pt(y,V).obj z)).down.as) →
          let Z := StackOver.twoFibreProduct t j
          let π' := StackOver.twoFibreProductFst t j
          ∀ link : Hom Z M.1, link.left.IsFiberwiseEquiv →
            (∀ V : LocallyDiscrete Scheme.{0}ᵒᵖ,
              pt(link,V) ⋙ pt(M.2.1,V) = pt(π',V) ⋙ pt(y,V) ∧
              ∀ j, pt(link,V) ⋙ pt(M.2.2 j,V) = pt(π',V) ⋙ pt(x,V) ⋙ pt(proj j,V)) →
            Nonempty (@Iso (Z.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
              Pseudofunctor.StrongTrans.homCategory (link.left.vcomp M.2.1.left)
              (π'.left.vcomp y.left)) →
            (∀ k, Nonempty (@Iso (Z.X.toSchPseudofunctor ⟶ (B k).X.toSchPseudofunctor)
              Pseudofunctor.StrongTrans.homCategory (link.left.vcomp (M.2.2 k).left)
              (π'.left.vcomp (x.left.vcomp (proj k).left)))) →
          let U := part.D.toStackOver (Base(result.X))
          let inc := part.D.inclusionOver (Base(result.X))
          ∀ w : Hom U Z, Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
            (w.left.vcomp link.left) (inc.left.vcomp arrow.left)) → Open(U,Z; w.left) →
          ∃ (bases : Fin (m+1) → StackOver S₀) (dims : Fin (m+1) → ℤ)
            (smooth : ∀ i, SmoothAlgebraicStackOfDimension (bases i) (dims i))
            (maps : ∀ i, Hom (B i) (bases i))
            (O : ∀ i, RelativePerfectObstructionTheory (maps i).left (hJ i).1 (smooth i).1)
            (s₁ s₀ : Fin (m+1) → ℕ)
            (th : BigJProductTheory (hJ l) (fun i : Fin m => hJ i.castSucc)
              (i₀ := maps l) (smooth l) (O l)
              (i := fun i => maps i.castSucc) (fun i => smooth i.castSucc)
              (fun i => O i.castSucc) (s₁ l) (s₀ l)
              (fun i => s₁ i.castSucc) (fun i => s₀ i.castSucc)
              hX X.2.1 X.2.2 cyc),
          ∀ (D' : StackOver S₀) (d' : ℤ) (hD' : SmoothAlgebraicStackOfDimension D' d')
            (k' : Hom P D') (G' : RelativePerfectObstructionTheory k'.left hP.1 hD'.1)
            (L : TheorySummand th.G G' x.left) (Rc : TheorySummand G G' y.left),
            L.IsSum Rc → L.IsProduct Rc → d' = th.t + ((nmark : ℤ) - 3) →
            DiagonalNormalization (Z := Y) hP part.hB hD' k' G' (TopologicalSpace.dim Y.left) fixed.hA.1
              (w.left.vcomp π'.left) (w.left.vcomp (StackOver.twoFibreProductSnd t j).left)
              (schemeStackMap Y.hom)
              (t.left.vcomp (schemeStackMap (pullback.fst Y.hom Y.hom)))
              (t.left.vcomp (schemeStackMap (pullback.snd Y.hom Y.hom)))
              fixed.hA fixed.r₁ fixed.r₀ fixed.hZ
              (StackOver.Hom.mk' fixed.Z.toBase (fun _ _ => rfl)) endpoint.q fixed.H) :
    endpoint.ClassInput := by
  have z := positiveDiagonal req incl σ powers F₀ norm β₀ ζ J hJ coeff parts L₀ g ar A ends src₀ inv result arrow geom
  refine z.elim fun hX z => ?_
  refine z.elim fun cyc z => ?_
  refine z.elim fun th z => ?_
  refine z.elim fun hC z => ?_
  refine z.elim fun D z => ?_
  refine z.elim fun hD z => ?_
  refine z.elim fun k z => ?_
  refine z.elim fun G z => ?_
  refine z.elim fun r₁ z => ?_
  refine z.elim fun r₀ z => ?_
  refine z.elim fun cone z => ?_
  have cycles := z.1
  have z := z.2
  have hk := z.1
  have z := z.2
  have hG := z.1
  have z := z.2
  have hdeg := z.1
  have z := z.2
  refine z.elim fun hM z => ?_
  refine z.elim fun hp z => ?_
  refine z.elim fun xy z => ?_
  have sm := z.1
  have z := z.2
  refine z.elim fun hP z => ?_
  refine z.elim fun hY z => ?_
  refine z.elim fun hB z => ?_
  refine z.elim fun j z => ?_
  have hj := z.1
  have z := z.2
  refine z.elim fun reg z => ?_
  refine z.elim fun c z => ?_
  refine z.elim fun β z => ?_
  refine z.elim fun t z => ?_
  have hc₀ := z.1
  have z := z.2
  have hβ := z.1
  have z := z.2
  have ht₁ := z.1
  have z := z.2
  have ht₂ := z.1
  have z := z.2
  have prZ := z.1
  have z := z.2
  refine z.elim fun link z => ?_
  refine z.elim fun hlink z => ?_
  have elink := z.1
  have z := z.2
  have hpoints := z.1
  have z := z.2
  have left := z.1
  have z := z.2
  have right := z.1
  have z := z.2 (U := part.D.toStackOver (Base(result.X))) part.hB (part.D.inclusionOver (Base(result.X))) part.ho
  obtain ⟨hedeg, model, w, cell, hw⟩ := z
  have src := compat hX cyc hC D hD k G r₁ r₀ cone cycles hk hG hdeg xy sm hP hY hB
    j hj reg c β t hc₀ hβ ht₁ ht₂ link elink hpoints left right w cell hw
  refine src.elim fun bases src => ?_
  refine src.elim fun dims src => ?_
  refine src.elim fun smooth src => ?_
  refine src.elim fun maps src => ?_
  refine src.elim fun O src => ?_
  refine src.elim fun s₁ src => ?_
  refine src.elim fun s₀ src => ?_
  refine src.elim fun th₁ src => ?_
  have ne : Nonempty (StackPoints fixed.Z.X) := by
    obtain ⟨a,ha⟩ := ConnectedComponents.surjective_coe comp
    have h : a ∈ Set.range (stackPointsMap fixed.ι.left) := by
      rw [isStackConnectedComponentInclusion_range_eq fixed.hi]
      exact ha
    exact ⟨h.choose⟩
  letI := endpoint.fin
  letI := endpoint.ne
  refine (Split.classInput_iff endpoint).mpr (Or.inl ⟨?_⟩)
  intro goal run
  let l := Fin.last m
  refine run (hJ l) (fun i : Fin m => hJ i.castSucc) (i₀ := maps l)
    (smooth l) (O l) (i := fun i => maps i.castSucc)
    (fun i => smooth i.castSucc) (fun i => O i.castSucc)
    (s₁ l) (s₀ l) (fun i => s₁ i.castSucc) (fun i => s₀ i.castSucc)
    hC hD k G cone hX hP _ _ cyc th₁ _ _ xy hM arrow equiv hp
    (Z := schemePower F₀.over (m+1)) hY hB sm fixed.hA.1 t j hj reg link elink hlink
    hedeg model w cell hw ?_
  intro D' d' hD' k' G' a b L Rc sum prod dim _ _
  exact (src D' d' hD' k' G' L Rc sum prod dim).out

end HodgeAtoms
