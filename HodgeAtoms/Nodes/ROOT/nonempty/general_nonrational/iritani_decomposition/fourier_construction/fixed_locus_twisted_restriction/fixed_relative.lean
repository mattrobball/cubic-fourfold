module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_marked
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_projectors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relative_at

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

attribute [-instance] HodgeAtoms.Stack.smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
attribute [local irreducible] RelativeDmCotangentPresentation.cotangentObject
attribute [local irreducible] RelativeDmCotangentPresentation.ofSmoothAtlas inducedEtaleRingedToposMorphism
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
local notation "Base(" S ")" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "Us(" p "," q ")" => twoFibreProductStack p q
open CategoryTheory.Limits
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite MarkedCurveSections
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)

local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Tor" => splitTorusOver base (ULift.{0} (Fin 1))
local notation "MX(" Y "," k "," Δ ")" =>
    (show FppfSliceStack base from
      letI := degreeStableMapProperty_isClosed Y k Δ
      ⟨(degreeStableMapProperty Y k Δ).fullsubcategory,
        HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y k Δ,
        HilbertGraph.homologicalDegreeComponent_isStack.{0} Y k Δ⟩)

/-- The fixed comparison, marked values and spectral projection for the same relative action. -/
theorem bigJFixed_fixed_relative
    {Y : SmoothProjectiveComplexVariety} {k : ℕ} {Δ : H₂(Y)}
    (P : PrestableTheory Y k Δ) (μ : P.CurveModel)
    (T : Grp (Over base)) [Flat T.X.hom]
    {p' : St M(Y,k,Δ).X ⟶ St P.B} {ψ : (show St M(Y,k,Δ).X ⟶ St P.B from P.p) ≅ p'}
    {actM : DmStackGroupAction (G := T.X) M(Y,k,Δ).X M(Y,k,Δ).toBase}
    {actY : DmStackGroupAction (G := T.X) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    {hi : actM.smul.vcomp p' = (pr[T.X,M(Y,k,Δ)]).vcomp p'}
    (pack : TwoFiberProductActionPackage (M := M(Y,k,Δ)) (B := P.B) (C := P.C) P.p p' P.q ψ actM hi)
    {actB : DmStackGroupAction (G := T.X) P.B P.theory.b}
    (t : DmStackGroupAction (G := T.X) P.C P.theory.h)
    (ht : t.smul = pr[T.X,⟨P.C,P.theory.h⟩])
    (hGM : IsDeligneMumford (groupSchemeActionProduct T.X M(Y,k,Δ)).X)
    (mF : EquivariantDmStackMorphism Us(P.p,P.q) (schemeStack Y.scheme) (fst(P.p,P.q).vcomp M(Y,k,Δ).toBase)
      (schemeStackMap Y.structureMap) P.theory.F pack.action actY)
    (hb : actB.smul = pr[T.X,⟨P.B,P.theory.b⟩])
    (hf : M(Y,k,Δ).toBase = P.p.vcomp P.theory.b)
    {actS : DmStackGroupAction (G := T.X) (Base(base)).X (Base(base)).toBase}
    {m : EquivariantDmStackMorphism M(Y,k,Δ).X (Base(base)).X M(Y,k,Δ).toBase (Base(base)).toBase M(Y,k,Δ).toBase actM actS}
    (hs : actS.smul = pr[T.X,Base(base)])
    (hS : IsAlgebraicStack (schemeStack base))
    (hV : IsAlgebraicStack (groupSchemeActionProduct T.X (Base(base))).X)
    (E : EquivariantPerfectObstructionTheory (X := M(Y,k,Δ)) (Y := Base(base)) m P.theory.hM hS hGM hV inferInstance)
    (presM : RelativeDmCotangentPresentation m.onProduct)
    (U : StackCotangentTransitivityForComposite P.p P.theory.b P.theory.hM P.theory.hB hS P.theory.pot.presentation
      (hf ▸ E.underlying.presentation))
    (A : StableMapAbsoluteObstructionTheory P.p P.theory.b M(Y,k,Δ).toBase hf P.theory.hM P.theory.hB hS P.theory.pot E.underlying.presentation U)
    (ha' : E.underlying.presentation.base = schemeStackSmoothAtlas base)
    (e₀ : E.E ≅ A.homotopyFiber.fiber)
    (hr₀ : HEq E.underlying.morphism (e₀.hom ≫ A.morphism))
    (dE : EquivariantActionGroupoidDescent base T.X P.theory.hM actM (DerivedCategory.Q.obj P.theory.pot.resolution)
      hGM (smallEtaleHasDerivedCategory _) E.linearization.hTriple (smallEtaleHasDerivedCategory _))
    (src : IsMarkedPostcompositionSource T hGM E.linearization.hTriple P.theory pack.projection mF dE)
    (hi₀ : IsEquivariantDerivedHom P.theory.hM actM E.sourceDescent dE (e₀.hom ≫ A.homotopyFiber.inclusion))
  (ρ : (Tor).X ⟶ T.X) (F : FppfSliceStack base)
    (i : StackOver.Hom (OnBase F) M(Y,k,Δ))
  {aX : StackInGroupoids.Hom (groupSchemeActionProduct T.X M(Y,k,Δ)).X M(Y,k,Δ).X}
  (fix : Cell((groupSchemeActionProduct T.X (OnBase F)).X, M(Y,k,Δ).X;
    (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left,
    (groupSchemeActionProductMap T.X i).left.vcomp aX))
  (θ : Cell((groupSchemeActionProduct T.X M(Y,k,Δ)).X, M(Y,k,Δ).X; aX, actM.smul))
    (hF : IsDeligneMumford (OnBase F).X)
    (hc : HasChangeGroupCells (X := MX(Y,k,Δ)) ρ i actM fix θ)
    (A₀ : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    (s₀ : DmStackGroupAction (G := T.X) Base(base).X Base(base).toBase)
    (hs₀ : s₀.smul = pr[T.X,Base(base)])
    (p₀ : EquivariantDmStackMorphism (schemeStack Y.scheme) Base(base).X (schemeStackMap Y.structureMap) Base(base).toBase
      (schemeStackMap Y.structureMap) actY s₀)
    (P₀ : RelativeDmCotangentPresentation p₀.onProduct)
    {K : D[schemeStack Y.scheme]} (hK : IsBundleComplex K)
    (φ₀ : K ≅ A₀.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    (hGY : IsDeligneMumford (groupSchemeActionProduct T.X ⟨schemeStack Y.scheme,schemeStackMap Y.structureMap⟩).X)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct T.X Base(base)).X)

    {G₀ : Over base} (pt : Over.mk (𝟙 base) ⟶ G₀)
      (hT : IsDeligneMumford (groupSchemeActionProduct G₀ YS(Y)).X)
      (act : StackInGroupoids.Hom (groupSchemeActionProduct G₀ YS(Y)).X (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hT).obj (complexDual K) ⟶
        (dmStackDerivedPullback pr[G₀,YS(Y)] (SDM Y.scheme) hT).obj (complexDual K))
      (a : StackInGroupoids.Hom (schemeStack Y.scheme) (schemeStack Y.scheme))
      (b : (dmStackDerivedPullback a (SDM Y.scheme) (SDM Y.scheme)).obj (complexDual K) ⟶
        (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St (schemeStack Y.scheme)))
          (SDM Y.scheme) (SDM Y.scheme)).obj (complexDual K)) :
    let Z : StackOver base := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
    let pZ : St (groupSchemeActionProduct T.X Z).X ⟶ St (schemeStack Y.scheme) := pr[T.X,Z]
    let PY := dmStackDerivedPullback pZ (SDM Y.scheme) hGY
    let AY := dmStackDerivedPullback actY.smul (SDM Y.scheme) hGY
    let lin : PY.obj K ≅ AY.obj K := PY.mapIso φ₀ ≪≫ dmCotangentTorusLinearization
      (X := Z) (Y := Base(base)) (G := T.X) (f := schemeStackMap Y.structureMap) (actX := actY) (actY := s₀)
      p₀ (SDM Y.scheme) (SDM base).isAlgebraicStack hGY hGS A₀ P₀ inferInstance ≪≫ AY.mapIso φ₀.symm
    ∀ β : AY.obj (complexDual K) ⟶ PY.obj (complexDual K),
      β ≫ dualPullback (SDM Y.scheme) hGY pZ K = dualPullback (SDM Y.scheme) hGY actY.smul K ≫ complexDualMap lin.hom →
    let G := Tor
    let p₁ : StackInGroupoids.Hom (groupSchemeActionProduct T.X M(Y,k,Δ)).X M(Y,k,Δ).X := groupSchemeActionProjectionPseudofunctor T.X M(Y,k,Δ)
    let a₁ : StackInGroupoids.Hom (groupSchemeActionProduct T.X M(Y,k,Δ)).X M(Y,k,Δ).X := actM.smul
    let i₀ : StackInGroupoids.Hom (OnBase F).X M(Y,k,Δ).X := i.left
    let H := dmStackDerivedPullback i₀ P.theory.hM hF
    let hTF := groupSchemeActionProduct_isDeligneMumford G (OnBase F) hF
    let hGG := groupSchemeActionTriple_isDeligneMumford G (OnBase F) hF
    let r := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    let h := (groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp (groupSchemeActionProductMap T.X i).left
    let b₁ := changeGroupProjectionCell (G := G) (T := T) ρ F MX(Y,k,Δ) i
    let y₁ := changeGroupActionCell (G := G) (T := T) ρ F MX(Y,k,Δ) i fix θ
    let V := DerivedCategory.Q.obj P.theory.pot.resolution
    let C₀ := E.underlying.presentation.cotangentObject P.theory.hM hS
    let dK := (dmCotangentActionDescent (X := M(Y,k,Δ)) (Y := Base(base)) (actX := actM) (actY := actS)
      (f := M(Y,k,Δ).toBase) m P.theory.hM hS hGM hV E.underlying.presentation presM inferInstance E.linearization.hTriple)
    let Res := fun N : DerivedCategory (DifferentialStackModules M(Y,k,Δ).X) =>
      EquivariantActionGroupoidDescent base G.X hF (trivialDmStackGroupAction G F)
        (H.obj N) hTF (smallEtaleHasDerivedCategory _) hGG (smallEtaleHasDerivedCategory _)
    ∀ (e₁ : Res E.E),
      IsChangeGroupDescent ρ F MX(Y,k,Δ) i actM fix θ P.theory.hM hF hGM hTF E.E E.sourceDescent.descentIso e₁.descentIso →
    ∃ (e₂ : Res V) (e₃ : Res C₀),
      IsChangeGroupDescent ρ F MX(Y,k,Δ) i actM fix θ P.theory.hM hF hGM hTF V dE.descentIso e₂.descentIso ∧
      IsChangeGroupDescent ρ F MX(Y,k,Δ) i actM fix θ P.theory.hM hF hGM hTF C₀ dK.descentIso e₃.descentIso ∧
    ∀ (z₁ : Over.mk (𝟙 base) ⟶ G.X) (s : StackInGroupoids.Hom (OnBase F).X (groupSchemeActionProduct G.X (OnBase F)).X)
      (u : Cell((OnBase F).X,(OnBase F).X;s.vcomp r,𝟙 (OnBase F).X.toSchPseudofunctor)),
    s.vcomp (actFst (G := G.X) (OnBase F).toBase) = (OnBase F).toBase.vcomp (schemeStackMap z₁.left) →
    (∀ χ : TauCeti.SplitTorus.characterGroup (Fin 1), χ ≠ 1 →
      IsUnit ((Scheme.Γ.map z₁.left.op) (splitTorusMonomial base χ) - 1)) →
    let z := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor)
      (G := M(Y,k,Δ).X.toSchPseudofunctor)) _ _
      (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k i₀)
        (trivialDmStackGroupAction_smul_eq_proj G F).symm) ≪≫ y₁
    let v := (Bicategory.associator (B := SchPseudofunctor.{0}) s r i₀).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) u i₀ ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i₀
    let l := s.vcomp h
    let ep := Bicategory.associator (B := SchPseudofunctor.{0}) s h p₁ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s b₁.symm ≪≫ v
    let ea := Bicategory.associator (B := SchPseudofunctor.{0}) s h a₁ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s z.symm ≪≫ v
    ∀ {W : StackOver base} (hQ : IsSeparatedDMFiniteType W)
      (w₁ : StackInGroupoids.Hom W.X (OnBase F).X) (x : StackOver.Hom W M(Y,k,Δ))
      (c₁ : Cell(W.X,M(Y,k,Δ).X;w₁.vcomp i₀,x.left)),
    let j : StackInGroupoids.Hom W.X (groupSchemeActionProduct T.X M(Y,k,Δ)).X := w₁.vcomp l
    let α₀ : Cell(W.X,(groupSchemeActionProduct T.X M(Y,k,Δ)).X;j,w₁.vcomp l) := Iso.refl _
    let jp := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α₀ p₁ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w₁ l p₁ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w₁ ep ≪≫ c₁
    let ja := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α₀ a₁ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) w₁ l a₁ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w₁ ea ≪≫ c₁
    let g₁ := w₁.vcomp ((OnBase F).toBase.vcomp (schemeStackMap z₁.left))
    j.vcomp (actFst (G := T.X) M(Y,k,Δ).toBase) =
      x.left.vcomp (M(Y,k,Δ).toBase.vcomp (schemeStackMap (z₁.left ≫ ρ.left))) ∧
    let pM : St (groupSchemeActionProduct T.X M(Y,k,Δ)).X ⟶ St M(Y,k,Δ).X := pr[T.X,M(Y,k,Δ)]
    let u₀ := whiskerLeftIso pM ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso actM.smul ψ.symm

    ∀ (v : Cell(W.X,P.B;x.left.vcomp P.p,x.left.vcomp P.p)),
      bigJFixed_domain_loop P.p pM actM.smul u₀ j x.left jp ja (x.left.vcomp P.p)
        (𝟙 (St P.B)) (ρ_ _).symm v →
      bigJFixed_target_point (SDM Y.scheme) hGY pZ actY.smul
        (actFst (G := T.X) Z.toBase) (Z.toBase.vcomp (schemeStackMap (z₁.left ≫ ρ.left))) (complexDual K) β a b →
      bigJFixed_target_point (SDM Y.scheme) hT pr[G₀,YS(Y)] act
        (actFst (G := G₀) YS(Y).toBase) (YS(Y).toBase.vcomp (schemeStackMap pt.left)) (complexDual K) α a b →
      let L := dmStackDerivedPullback j hGM hQ.1
      let δ := dK.descentIso
      let ep' := dmEtaleDerivedTriangleComparison pM j x.left jp hGM P.theory.hM hQ.1
      let ea' := dmEtaleDerivedTriangleComparison actM.smul j x.left ja hGM P.theory.hM hQ.1
      let d := ea'.inv.app C₀ ≫ L.map δ.inv ≫ ep'.hom.app C₀
      BigJFixedMarkedOutput P.theory.hM P.theory.hB hS hQ.1 P.theory.b P.p x.left v P.theory.pot.presentation
        E.underlying.morphism P.theory.pot.morphism (e₀.hom ≫ A.homotopyFiber.inclusion)
        U.transitivity (A.homotopyFiber.out ≫ e₀.inv⟦(1 : ℤ)⟧') d F hF i₀ w₁ c₁ g₁ e₁ e₂ e₃ ∧
      let Vx : D[W.X] := (dmStackDerivedPullback x.left P.theory.hM hQ.1).obj V
      ∃ d : Vx ⟶ Vx,
        bigJFixed_relative_orbit P μ hQ x A₀ φ₀ pt hT act α v d ∧
        ∀ (χ : TauCeti.SplitTorus.characterGroup (Fin 1)) (W₂ : SplitTorusWeightSummandsObjData 1 F hF (H.obj V) e₂),
        let cmp := (dmEtaleDerivedTriangleComparison i₀ w₁ x.left c₁ hF P.theory.hM hQ.1).app V
        bigJFixed_spectral_retract
          (d - derivedUnitAction (Z := W.X) (dmMonomialEndo g₁ χ) Vx)
          (((W₂.split χ).map (dmStackDerivedPullback w₁ hF hQ.1)).trans cmp.retract) := by
  intro Z pZ PY AY lin β hb₀ G p₁ a₁ i₀ H hTF hGG r h b₁ y₁ V C₀ dK Res e₁ he₁
  refine (bigJFixed_fixed_marked (X := MX(Y,k,Δ)) T pack P.theory t ht mF hGM hb hf hs hS hV E presM
    U A ha' e₀ hr₀ dE src hi₀ ρ F i fix θ hF hc e₁ he₁).elim fun e₂ he => ?_
  refine he.elim fun e₃ he' => ⟨e₂,e₃,he'.1,he'.2.1,?_⟩
  intro z₁ s u fst₁ hz z v₀ l ep ea W hQ w₁ x c₁ j α₀ jp ja g₁
  have marked := he'.2.2 z₁ s u fst₁ hz hQ.1 w₁ x.left c₁
  refine ⟨marked.1,?_⟩
  intro pM u₀ v hv hz₁ hp L δ ep' ea' d
  refine ⟨marked.2 v hv, ep'.inv.app V ≫ L.map dE.descentIso.hom ≫ ea'.hom.app V,?_,?_⟩
  · have hj : j.vcomp (actFst (G := T.X) M(Y,k,Δ).toBase) =
        W.toBase.vcomp (schemeStackMap (z₁.left ≫ ρ.left)) := by
      refine marked.1.trans ?_
      let a₀ := schemeStackMap (z₁.left ≫ ρ.left)
      exact (Category.assoc (obj := StackInGroupoids.{0}) x.left M(Y,k,Δ).toBase a₀).symm.trans
        (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k a₀) (Over.w x))
    exact bigJFixed_relative_at P μ T hQ x pack hGM E.linearization.hTriple mF dE src A₀ s₀ hs₀ p₀ P₀ hK φ₀ hGY hGS
      pt hT act α a b β hb₀ j jp ja (z₁ ≫ ρ) hj v hv hz₁ hp
  · intro χ W₂
    exact (bigJFixed_fixed_projectors ρ F MX(Y,k,Δ) i actM fix θ P.theory.hM hF hGM E.linearization.hTriple
      z₁ s u fst₁ hz hQ.1 w₁ x.left c₁).2 V dE e₂ he'.1 χ W₂

end HodgeAtoms.Stack
