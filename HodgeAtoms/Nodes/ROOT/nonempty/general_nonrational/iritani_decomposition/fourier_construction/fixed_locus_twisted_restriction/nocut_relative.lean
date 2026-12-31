module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_relative.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_path
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_nodal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.geometric_fibres
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pr[" T "," M "]" => groupSchemeActionProjectionPseudofunctor T M
attribute [local instance_reducible] schemeStack
attribute [local irreducible] instCategoryDerivedCategory
attribute [local irreducible] TauCeti.Stack.twoFiberProduct.fst TauCeti.Stack.twoFiberProduct.snd
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- On the entire central moduli stack the marked comparison determines
a separating relative retract before a fixed component is chosen. -/
theorem bigJFixed_nocut_relative (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    (G : Grp (Over S)) (ρ : G ⟶ T₀) (t : 𝟙_ (Over S) ⟶ G.X)
    (ht : ∀ j : Wt, (ClosedPointAction.pointsEquiv (t ≫ ρ.hom.hom)).val ^ (j : ℤ) ≠ 1)

    [AlgebraicGeometry.Flat G.X.hom]
    (hG : IsSplitTorusOver G)
    {n m : ℕ} {β : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {β₂ : IntegralSingularHomology 2 (ComplexPoint F.over)}
    (A : PrestableTheory Y n β) (A₂ : PrestableTheory F m β₂) :
    let M := stableMapDMRealization Y n β
    let W := stableMapDMRealization F m β₂
    let g := A.p
    let q := A.q
    let p₂ := A₂.p
    let q₂ := A₂.q
    let D₁ := A.theory
    let D₂ := A₂.theory
    let X := twoFibreProductStack g q
    let Z := twoFibreProductStack p₂ q₂
    let π : StackInGroupoids.Hom X M.X := TauCeti.Stack.twoFiberProduct.fst g q
    let r : StackInGroupoids.Hom X A.C := TauCeti.Stack.twoFiberProduct.snd g q
    let π₂ : StackInGroupoids.Hom Z W.X := TauCeti.Stack.twoFiberProduct.fst p₂ q₂
    let ρ₂ : StackInGroupoids.Hom Z A₂.C := TauCeti.Stack.twoFiberProduct.snd p₂ q₂
    let e₂ := twoFibreProductComm p₂ q₂
    let U : StackOver S := ⟨X, π.vcomp M.toBase⟩
    letI : ModObj G.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    let act := (schemeTargetAction G Y.over).choose
    ∀ (_fix : ∀ {V : Over S} (l : V ⟶ G.X) (x : V ⟶ F.over), l • (x ≫ i) = x ≫ i)
    (actual : TorusStableMapPostcompositionAction Y G hG n β)
    {a : DmStackGroupAction (G := G.X) M.X M.toBase}
    (_ha : a.smul = actual.descendedAction.smul)
    {p : StackInGroupoids.Hom M.X A.B}
    {ψ : Cell(M.X,A.B;g,p)}
    {hi : a.smul.vcomp p = (pr[G.X,M]).vcomp p}
    (K : TwoFiberProductActionPackage (M := M) (B := A.B) (C := A.C) g p q ψ a hi)
    (τ : StackInGroupoids.Hom W.X M.X)
    (θ : StackInGroupoids.Hom Z X)
    (baseMap : StackInGroupoids.Hom A₂.B A.B)
    (iC : StackInGroupoids.Hom A₂.C A.C)
    (sq : TwoCartesianSquareAt (Y := St Z) π τ θ π₂)
    (c : Cell(W.X, A.B; τ ≫ g, p₂ ≫ baseMap)) (eC : Cell(A₂.C, A.B; iC ≫ q, q₂ ≫ baseMap))
    (eρ : Cell(Z, A.C; θ ≫ r, ρ₂ ≫ iC))
    (_hpt : ∀ T x,
      (g.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (baseMap.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        ((twoFibreProductComm g q).hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (_hZcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology Z))
    (_hMcompact : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology W.X))
    (_hZdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal Z)
    (_hMdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal W.X)
    (hGM : IsDeligneMumford (groupSchemeActionProduct G.X M).X)
    (hW : IsDeligneMumford (tripDom (G := G.X) M.toBase))
    (mF : EquivariantDmStackMorphism X (schemeStack Y.scheme) U.toBase
      (schemeStackMap Y.structureMap) D₁.F K.action act)
    (dE : EquivariantActionGroupoidDescent S G.X D₁.hM a (DerivedCategory.Q.obj D₁.pot.resolution)
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (_src : IsMarkedPostcompositionSource G hGM hW D₁ K.projection mF dE)
    {N : D[M.X]} (dN : EquivariantActionGroupoidDescent S G.X D₁.hM a N
      hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
    (y : N ⟶ DerivedCategory.Q.obj D₁.pot.resolution)
    (_hy : IsEquivariantDerivedHom D₁.hM a dN dE y)
    (_factor : ∀ z, let f := ((stableMapFamily Y n β).obj ((Pseudofunctor.CoGrothendieck.map τ).obj z)).fiber.of.obj
                    ∃ x : f.curve.total ⟶ F.scheme, x ≫ i.left = f.map ≫ pullback.fst _ _),
    let b := Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
    let iT := schemeStackMap i.left
    ∀ (_cT : Cell(schemeStack F.scheme,schemeStack S;iT.vcomp (schemeStackMap Y.structureMap),(schemeStackMap F.structureMap).vcomp b))
      (_hh : Cell(A₂.C,schemeStack S;iC.vcomp D₁.h,D₂.h.vcomp b))
      (_cell : Cell(Z,schemeStack Y.scheme;θ.vcomp D₁.F,D₂.F.vcomp iT)),
    ∃ (j : StackInGroupoids.Hom W.X (groupSchemeActionProduct G.X M).X)
    (ep : Cell(W.X,M.X;j.vcomp pr[G.X,M],τ)) (ea : Cell(W.X,M.X;j.vcomp a.smul,τ)),
    j.vcomp (actFst (G := G.X) M.toBase) = (τ.vcomp M.toBase).vcomp (schemeStackMap t.left) ∧
    let path : Cell((groupSchemeActionProduct G.X M).X,A.B;(pr[G.X,M]).vcomp g,a.smul.vcomp g) :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (pr[G.X,M]) ψ ≪≫
        eqToIso hi.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a.smul ψ.symm
    (Pseudofunctor.StrongTrans.associator j (pr[G.X,M]) g).inv ≫ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ep g).hom =
        j ◁ path.hom ≫ (Pseudofunctor.StrongTrans.associator j a.smul g).inv ≫ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ea g).hom ∧
    let H := dmStackDerivedPullback τ D₁.hM D₂.hM
    let l := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G.X M).X)
      («S» := M.X) (T := W.X) (pr[G.X,M]) j τ ep hGM D₁.hM D₂.hM
    let l' := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct G.X M).X)
      («S» := M.X) (T := W.X) a.smul j τ ea hGM D₁.hM D₂.hM
    let op := (l.inv.app N ≫ (dmStackDerivedPullback j hGM D₂.hM).map dN.descentIso.hom ≫ l'.hom.app N) - 𝟙 (H.obj N)
    let V₁ := H.obj (DerivedCategory.Q.obj D₁.pot.resolution)
    ∃ (Q : Retract (DerivedCategory.Q.obj D₂.pot.resolution) V₁) (d' : V₁ ⟶ V₁),
      H.map D₁.pot.morphism ≫
        (RelativeDmCotangentDescent D₁.hM D₂.hM D₁.hB D₂.hB g p₂ τ baseMap c D₁.pot.presentation D₂.pot.presentation).val =
        Q.r ≫ D₂.pot.morphism ∧
      Q.i ≫ d' = 0 ∧ d' ≫ Q.r = 0 ∧ IsIso (d' + Q.r ≫ Q.i) ∧ op ≫ H.map y = H.map y ≫ d' := by
  intro M W g q p₂ q₂ D₁ D₂ X Z π r π₂ ρ₂ e₂ U act fix actual a ha p ψ hi K τ θ baseMap iC
    sq c eC eρ hpt hUc hMc hUd hMd hGM hW mF dE src N dN y hy factor b iT cT hh cell
  let : ModObj G.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  obtain ⟨s,hs,hs₁⟩ := bigJFixed_point_section M G.X t
  let j := τ.vcomp s
  have hp : j.vcomp (pr[G.X,M]) = τ := by
    exact (Category.assoc (obj := StackInGroupoids.{0}) τ s (pr[G.X,M])).trans
      ((congrArg (Pseudofunctor.StrongTrans.vcomp τ) hs).trans
        (Category.comp_id (obj := StackInGroupoids.{0}) τ))
  have hj : j.vcomp (actFst (G := G.X) M.toBase) =
      (τ.vcomp M.toBase).vcomp (schemeStackMap t.left) := by
    exact (Category.assoc (obj := StackInGroupoids.{0}) τ s (actFst (G := G.X) M.toBase)).trans
      ((congrArg (Pseudofunctor.StrongTrans.vcomp τ) hs₁).trans
        (Category.assoc (obj := StackInGroupoids.{0}) τ M.toBase (schemeStackMap t.left)).symm)
  have he : j.vcomp a.smul = τ := by
    rw [ha]
    exact bigJFixed_fixed_section Y G hG F.over i fix n β actual τ factor j hp
  let ep : Cell(W.X,M.X;j.vcomp (pr[G.X,M]),τ) := eqToIso hp
  let ea : Cell(W.X,M.X;j.vcomp a.smul,τ) := eqToIso he
  have hc := bigJFixed_fixed_path (M := M.X) (T := (groupSchemeActionProduct G.X M).X)
    (W := W.X) (B := A.B) ψ a.smul (pr[G.X,M]) hi j τ hp he
  refine ⟨j,ep,ea,hj,hc,?_⟩
  have hsch : ∀ T (t : StackInGroupoids.Hom (schemeStack T) W.X),
      ∃ (R : SpaceRep π₂ t) (C : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj C) := by
    intro T t
    obtain ⟨R,C,_,_,_,e,_⟩ := A₂.prestableModels T t
    exact ⟨R,C,⟨e⟩⟩
  exact bigJFixed_marked_relative Y F i hWt V hV G ρ t ht ((n : ℤ) - 3) ((m : ℤ) - 3) M W
    (B := A.B) (C := A.C) (B₂ := A₂.B) (C₂ := A₂.C) (Z := Z)
    (g := g) (p := p) (q := q) (ψ := ψ) (a := a) (hi := hi) K
    p₂ q₂ π₂ ρ₂ e₂ D₁ D₂ τ θ baseMap iC sq c eC eρ hpt hUc hMc hUd hMd hsch
    (hasPrestableGeometricFibres_of_affineNodalCharts π₂ D₂.hc)
    hGM hW mF dE src dN y hy j ep ea hj hc cT hh cell
end HodgeAtoms.Stack
