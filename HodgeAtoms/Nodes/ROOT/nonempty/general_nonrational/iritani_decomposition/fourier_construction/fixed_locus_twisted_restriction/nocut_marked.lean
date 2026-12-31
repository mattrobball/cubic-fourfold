module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_relabel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_prestable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_difference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.pot_perfect_amplitude_of_has_ranks
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

set_option quotPrecheck false
local notation "base₀" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
local notation "h₀" => (schemeStack_isDeligneMumford S).isAlgebraicStack

open CategoryTheory.Limits Opposite AlgebraicTopology.Singular
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "pt" => base₀
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "G₁" => GTor(1)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pr[" T "," M "]" => groupSchemeActionProjectionPseudofunctor T M
attribute [local irreducible] TauCeti.Stack.twoFiberProduct.fst TauCeti.Stack.twoFiberProduct.snd
attribute [local irreducible] instCategoryDerivedCategory
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- On a central family, assemble the marked relative source and the action on
the fixed ordering chart into the input for the binary comparison. -/
theorem bigJFixed_nocut_marked
    {X U : StackOver S₀}
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType U)
    (j : StackOver.Hom U X)
    (hj : representableOpenImmersion X.X.toSchPseudofunctor U.X.toSchPseudofunctor j.left)
    {κ : ℤ} (A : rationalChowGroup X.X κ)
    (hB : SmoothAlgebraicStackOfDimension pt 0) {r₁ r₀ : ℕ}
    {Y : StackOver S₀} (hY : IsSeparatedDMFiniteType Y)
    (z : StackOver.Hom Y pt) (l : StackOver.Hom U Y)
    (I : Type) [Fintype I] {V : Scheme.{0}} (v : StackInGroupoids.Hom (schemeStack V) Y.X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v)
    (rep : SpaceRep l.left v)
    (split : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 V)) ≅ Over.mk rep.toBase))
    (F : RelativePerfectObstructionTheory (X := Y.X) (Y := schemeStack S₀) z.left hY.1 hB.1)
    (HG : BehrendFantechiConeWitness hY hB z F r₁ r₀)
    (flat : IsFlatMorphismDMStacks l.left) (pure : IsPureRelativeDimensionDMStacks l.left 0)
    (_x : GeometricPoint U.X)
    (p : StackOver.Hom U pt)
    (_e₀ : (l.left ≫ z.left : U.X.toSchPseudofunctor ⟶ (schemeStack S₀).toSchPseudofunctor) ≅
      p.left ≫ (𝟙 (schemeStack S₀) : StackInGroupoids.Hom (schemeStack S₀) (schemeStack S₀)))

    (Y₀ F₀ : SmoothProjectiveComplexVariety) [ModObj (T₀).X Y₀.over]
    (i : F₀.over ⟶ Y₀.over) [AlgebraicGeometry.IsClosedImmersion i.left]
    {Wt : Finset ℤ} (hWt : 0 ∉ Wt) (Vn : Wt → FiniteLocallyFreeSheaf F₀.scheme)
    (hV : IsNormalWeightDecomposition Y₀ F₀ i Wt Vn)
    (ρ : G₁ ⟶ T₀) (t : 𝟙_ (Over S) ⟶ (G₁).X)
    (ht : ∀ j : Wt, (ClosedPointAction.pointsEquiv (t ≫ ρ.hom.hom)).val ^ (j : ℤ) ≠ 1)
    (hT : IsSplitTorusOver G₁) {n : ℕ} {β : IntegralSingularHomology 2 (ComplexPoint Y₀.over)}
    {β₂ : IntegralSingularHomology 2 (ComplexPoint F₀.over)}
    (A₂ : PrestableTheory F₀ n β₂) :
    let M := stableMapDMRealization Y₀ n β
    let W := stableMapDMRealization F₀ n β₂
    let p₂ := A₂.p
    let D₂ := A₂.theory
    letI : ModObj (G₁).X Y₀.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y₀.over
    ∀ (_fix : ∀ {V : Over S} (l : V ⟶ (G₁).X) (x : V ⟶ F₀.over), l • (x ≫ i) = x ≫ i)
    (actual : TorusStableMapPostcompositionAction Y₀ G₁ hT n β)
    {act : DmStackGroupAction (G := (G₁).X) (M).X
      (M).toBase}
    {actS : DmStackGroupAction (G := (G₁).X) (base₀).X (base₀).toBase}
    {m : EquivariantDmStackMorphism (M).X (base₀).X
      (M).toBase (base₀).toBase (M).toBase act actS}
    (E : EquivariantPerfectObstructionTheory (X := M) (Y := base₀)
      m (stableMapDMRealization_properties.{0} Y₀ n β).2.2.2.1 h₀
      (groupSchemeActionProduct_isDeligneMumford (G₁) (M)
        (stableMapDMRealization_properties.{0} Y₀ n β).2.2.2.1)
      (groupSchemeActionProduct_isDeligneMumford (G₁) base₀ (schemeStack_isDeligneMumford S)).isAlgebraicStack
      (inferInstance : Flat (G₁).X.hom))
    (_h : IsMarkedNaturalStableMapObstructionTheory Y₀ (G₁) hT (𝟙 _) n β E)
    (_ha : act.smul = actual.descendedAction.smul)
    (_R : RelativeDmCotangentPresentation m.onProduct)
    {u₁ u₀ : ℕ} (_ranks : E.underlying.HasRanks u₁ u₀)
    (hQ : IsSeparatedDMFiniteType W)
    (ho : ∀ (T : Scheme.{0}) (x : W.X.toSchPseudofunctor.obj (.mk (op T))),
      A₂.base.str ((p₂.app (.mk (op T))).toFunctor.obj x) = W.str x)
    {s₁ s₀ : ℕ}
    (J : BehrendFantechiConeWitness (E := D₂.pot) hQ D₂.hB_dim
      (StackOver.Hom.mk' (𝒳 := W) (𝒴 := A₂.base) p₂ ho) s₁ s₀)
    (e : StackOver.Hom X W) (_ee : e.left.IsFiberwiseEquiv)
    (hp : IsProperMorphismDMStacks hX hQ e)
    (hk : κ = ((n : ℤ) - 3) + s₀ - s₁)
    (_model : chowProperPushforward ℂ _ hX hQ e hp (rationalChowReindex hk A) =
      behrendFantechiVirtualClass hQ D₂.hB_dim
        (StackOver.Hom.mk' (𝒳 := W) (𝒴 := A₂.base) p₂ ho) D₂.pot J)
    (τ : StackInGroupoids.Hom W.X M.X)
    (_geom : ∀ B : PrestableTheory Y₀ n β, BigJFixedNocutGeometry i B A₂ τ)
    (r : StackInGroupoids.Hom U.X M.X)
    (_ct : Cell(U.X,M.X;(j.left.vcomp e.left).vcomp τ,r)),
    let hM := (stableMapDMRealization_properties.{0} Y₀ n β).2.2.2.1
    let hG := groupSchemeActionProduct_isDeligneMumford G₁ M hM
    let T := (groupSchemeActionProduct (G₁).X M).X
    let pr := groupSchemeActionProjectionPseudofunctor (G₁).X M
    (∀ {B : StackInGroupoids.{0}} {g p' : StackInGroupoids.Hom M.X B}
        (ψ : Cell(M.X,B;g,p')) (hi : act.smul.vcomp p' = pr.vcomp p'),
      let path : Cell(T,B;pr.vcomp g,act.smul.vcomp g) :=
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) pr ψ ≪≫
        eqToIso hi.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) act.smul ψ.symm
      ∃ (k : StackInGroupoids.Hom U.X T) (jp : Cell(U.X,M.X;k.vcomp pr,r))
        (ja : Cell(U.X,M.X;k.vcomp act.smul,r)),
        k.vcomp (actFst (G := (G₁).X) M.toBase) = (r.vcomp M.toBase).vcomp (schemeStackMap t.left) ∧
        (Pseudofunctor.StrongTrans.associator k pr g).inv ≫
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) jp g).hom =
          k ◁ path.hom ≫ (Pseudofunctor.StrongTrans.associator k act.smul g).inv ≫
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ja g).hom ∧
        let d := ((dmEtaleDerivedTriangleComparison (X := T) («S» := M.X) (T := U.X) pr k r jp hG hM hU.1).inv.app E.E ≫
          (dmStackDerivedPullback k hG hU.1).map E.sourceDescent.descentIso.hom ≫
          (dmEtaleDerivedTriangleComparison (X := T) («S» := M.X) (T := U.X) act.smul k r ja hG hM hU.1).hom.app E.E) - 𝟙 ((dmStackDerivedPullback r hM hU.1).obj E.E)
        ∃ P : Retract ((dmStackDerivedPullback l.left hY.1 hU.1).obj (DerivedCategory.Q.obj F.resolution))
          ((dmStackDerivedPullback r hM hU.1).obj E.E), P.i ≫ d = 0 ∧ d ≫ P.r = 0 ∧ IsIso (d + P.r ≫ P.i)) →
      BigJFixedNocutInput hX hU j hj A hB hY z l I v hv hs rep split F HG flat pure := by
  intro M W p₂ D₂ fix actual act actS m E h ha R u₁ u₀ ranks hQ ho s₁ s₀ J e ee hp hk model τ geom r ct hM hG T pr chart
  let : ModObj (G₁).X Y₀.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y₀.over
  obtain ⟨B,hf,pF,tr,abs,marked,iso,dE,_,⟨p',ψ,hi,K,mF,src⟩,_,hbase,hr,hy⟩ :=
    bigJFixed_marked_prestable Y₀ hT n β E h
  obtain ⟨j₀,ep,ea,hj₁,hc,Q,d,q,A',J',a,c',hvfc,hrel,hdi,hdr,hd,hy'⟩ :=
    bigJFixed_nocut_relabel Y₀ F₀ i hWt Vn hV G₁ ρ t ht hT B A₂ fix actual (a := act)
      ha K τ (geom B) hG E.linearization.hTriple mF dE src E.sourceDescent
      (iso.hom ≫ abs.homotopyFiber.inclusion) hy hQ ho J
  obtain ⟨k,jp,ja,hk₁,hkc,P,hpi,hpr,hpis⟩ := chart ψ hi
  let path : Cell(T,B.B;pr.vcomp B.p,act.smul.vcomp B.p) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) pr ψ ≪≫
      eqToIso hi.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) act.smul ψ.symm
  have hg : ∀ V, (B.p.app V).toFunctor.Faithful := fun V =>
    PrestableTheory.p_faithful (Classical.choice B.exists_curveModel) V.as.unop
  have transport {f f' : StackInGroupoids.Hom M.X (schemeStack S)}
      (eqn : f = f') (P : RelativeDmCotangentPresentation f) :
      (eqn ▸ P : RelativeDmCotangentPresentation f').cotangentObject hM hB.1 =
        P.cotangentObject hM hB.1 := by cases eqn; rfl
  have he := transport hf pF
  obtain ⟨m',hm',hm₀⟩ := bigJFixed_domain_difference (X := M) hM m hB.1 hG _ R inferInstance
    (Q := U.X) hU.1 r k jp ja E B.theory.hB B.p B.theory.b hf B.theory.pot pF tr abs marked iso path hkc he hr
  have hm := pot_perfectAmplitudeComplex_of_hasRanks (X := M) ⟨hM,B.theory.hSep,B.theory.hFT⟩ hB
    (StackOver.Hom.mk' (𝒳 := M) (𝒴 := pt) M.toBase (fun _ _ => rfl)) E.underlying ranks
  have comp {C : Type _} [Category C] {X Y Z : C} (e : Y = Z) (v : X ⟶ Y) :
      HEq (v ≫ eqToHom e) v := by cases e; simp
  refine bigJFixed_nocut_model (X := X) (U := U) (Y := Y) (Q := W) (C := B.base) hX hU j hj A hB hY z l I v hv hs rep split F HG flat pure hQ e ee hp
    B.theory.hB_dim q A' J' hk (model.trans hvfc) _x p _e₀ (Z := M.X) hM B.p M.toBase hf
    B.theory.pot pF tr abs hbase hm iso ((iso.hom ≫ abs.morphism) ≫ eqToHom he) (comp he _) r (T := T) hG pr act.smul j₀ τ ep ea k jp ja ct ?_
    c' E.sourceDescent.descentIso Q d a hrel hdi hdr hd hy' P hpi hpr hpis m' hm' hm₀
  · intro w c
    exact bigJFixed_nocut_chart (G₁).X M (U := U.X) (W := W.X) t.left act.smul j₀ τ ep ea w k r c jp ja
      B.p hg path hc hkc hj₁ hk₁
end HodgeAtoms.Stack
