module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_relative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relabel_pot
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relabel_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prestable_compact
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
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
/-- Transport the central virtual class and the retract arrow simultaneously
along the relabelling furnished by the universal curves. -/
theorem bigJFixed_nocut_relabel (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V)
    (G : Grp (Over S)) (ρ : G ⟶ T₀) (t : 𝟙_ (Over S) ⟶ G.X)
    (ht : ∀ j : Wt, (ClosedPointAction.pointsEquiv (t ≫ ρ.hom.hom)).val ^ (j : ℤ) ≠ 1)

    [AlgebraicGeometry.Flat G.X.hom]
    (hG : IsSplitTorusOver G)
    {n : ℕ} {β : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {β₂ : IntegralSingularHomology 2 (ComplexPoint F.over)}
    (A : PrestableTheory Y n β) (A₂ : PrestableTheory F n β₂) :
    let M := stableMapDMRealization Y n β
    let W := stableMapDMRealization F n β₂
    let g := A.p
    let q := A.q
    let p₂ := A₂.p
    let D₁ := A.theory
    let D₂ := A₂.theory
    let X := twoFibreProductStack g q
    let π : StackInGroupoids.Hom X M.X := TauCeti.Stack.twoFiberProduct.fst g q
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
    (_geom : BigJFixedNocutGeometry i A A₂ τ)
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
    (hQ : IsSeparatedDMFiniteType W)
    (ho : ∀ (T : Scheme.{0}) (x : W.X.toSchPseudofunctor.obj (.mk (op T))),
      A₂.base.str ((p₂.app (.mk (op T))).toFunctor.obj x) = W.str x)
    {s₁ s₀ : ℕ}
    (J : BehrendFantechiConeWitness (E := D₂.pot) hQ D₂.hB_dim
      (StackOver.Hom.mk' (𝒳 := W) (𝒴 := A₂.base) p₂ ho) s₁ s₀),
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
    ∃ (Q : Retract (DerivedCategory.Q.obj D₂.pot.resolution) V₁) (d' : V₁ ⟶ V₁)
      (p' : StackOver.Hom W A.base)
      (E' : RelativePerfectObstructionTheory (X := W.X) (Y := A.B) p'.left hQ.1 D₁.hB)
      (J' : BehrendFantechiConeWitness (E := E') hQ D₁.hB_dim p' s₁ s₀)
      (e : DerivedCategory.Q.obj E'.resolution ≅ DerivedCategory.Q.obj D₂.pot.resolution)
      (c' : Cell(W.X,A.B;τ.vcomp g,p'.left.vcomp (𝟙 A.B.toSchPseudofunctor))),
      behrendFantechiVirtualClass hQ D₂.hB_dim
        (StackOver.Hom.mk' (𝒳 := W) (𝒴 := A₂.base) p₂ ho) D₂.pot J =
        behrendFantechiVirtualClass hQ D₁.hB_dim p' E' J' ∧
      H.map D₁.pot.morphism ≫
        (RelativeDmCotangentDescent D₁.hM D₂.hM D₁.hB D₁.hB g p'.left τ (𝟙 _) c'
          D₁.pot.presentation E'.presentation).val = Q.r ≫ e.inv ≫ E'.morphism ∧
      Q.i ≫ d' = 0 ∧ d' ≫ Q.r = 0 ∧ IsIso (d' + Q.r ≫ Q.i) ∧ op ≫ H.map y = H.map y ≫ d' := by
  intro M W g q p₂ D₁ D₂ X π U act fix actual a ha p ψ hi K τ geom
    hGM hW mF dE src N dN y hy hQ ho s₁ s₀ J
  let : ModObj G.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  obtain ⟨_,factor,θ,w,iC,sq,c,eC,eρ,hw,_,⟨hov⟩,hpt,⟨cT⟩,⟨hh⟩,⟨cell⟩⟩ :=
    (bigJFixedNocutGeometry_iff i A A₂ τ).mp geom
  obtain ⟨hUc,hMc,hUd,hMd⟩ := bigJFixed_prestable_compact A₂
  obtain ⟨j,ep,ea,hj,hc,Q,d,hr,rest⟩ := bigJFixed_nocut_relative Y F i hWt V hV G ρ t ht hG A A₂
    fix actual ha K τ θ w iC sq c eC eρ hpt hUc hMc hUd hMd hGM hW mF dE src dN y hy factor cT hh cell
  let l : StackOver.Hom A₂.base A.base := Over.homMk w (hom_schemeStack_eq_of_iso hov)
  let k : StackOver.Hom W A₂.base := StackOver.Hom.mk' p₂ ho
  let p' : StackOver.Hom W A.base := Over.homMk (p₂.vcomp w)
    ((Category.assoc (obj := StackInGroupoids.{0}) p₂ w D₁.b).trans
      ((congrArg (Pseudofunctor.StrongTrans.vcomp p₂) (Over.w l)).trans (Over.w k)))
  let cl := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p'.left
  have hD : SmoothAlgebraicStackOfDimension A.base ((n : ℤ) - 3) := by
    exact D₁.hB_dim
  obtain ⟨E',J',e,hv,he⟩ := bigJFixed_relabel_pot hQ D₂.hB_dim hD k p' l hw cl D₂.pot J
  obtain ⟨c',hc'⟩ := bigJFixed_relabel_arrow (M := M.X) (X := W.X) (B := A₂.B) (C := A.B)
    D₁.hM hQ.1 D₂.hB D₁.hB g p₂ p'.left τ w hw c cl D₁.pot D₂.pot E' e he Q.r hr
  exact ⟨j,ep,ea,hj,hc,Q,d,p',E',J',e,c',hv,hc',rest⟩
end HodgeAtoms.Stack
